import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s26637 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 204069) (lf 8601373730987116) (lf 3589)) (node (lf 7661178405) (lf 6063277284020248) (lf 7661178405) (lf 7661178405)) (node (lf 5840188786643076100) (lf 7895482965728332) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118467) (lf 8319473013542920) (lf 118467) (lf 118467))) (node (node (lf 27022144137) (lf 221531) (lf 27022144137) (lf 27022144137)) (node (lf 5408123594653059084) (lf 8878989950086174) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 14649955853) (lf 31193878540) (lf 14649955853) (lf 14649955853)) (node (lf 121453) (lf 16798721298444) (lf 121453) (lf 121453))) (node (node (lf 14317315498638) (lf 13426109218846) (lf 14317315498638) (lf 14317315498638)) (node (lf 64317077) (lf 8880640559717416) (lf 64317077) (lf 64317077)) (node (lf 30253879953) (lf 16246162642992) (lf 30253879953) (lf 30253879953)) (node (lf 66448115) (lf 8174203796737060) (lf 66448115) (lf 66448115))) (node (node (lf 42284693) (lf 8876926486720528) (lf 42284693) (lf 42284693)) (node (lf 21732013667372) (lf 15417621921846) (lf 21732013667372) (lf 21732013667372)) (node (lf 48733) (lf 9776435043336) (lf 48733) (lf 48733)) (node (lf 33356409) (lf 14317294483504) (lf 33356409) (lf 33356409)))) (node (node (node (lf 68101) (lf 199987) (lf 68101) (lf 68101)) (node (lf 14107828777) (lf 6768201681630232) (lf 14107828777) (lf 14107828777)) (node (lf 27041351) (lf 17482429034574) (lf 27041351) (lf 27041351)) (node (lf 64344805) (lf 41973772) (lf 64344805) (lf 64344805))) (node (node (lf 10346570253) (lf 209261) (lf 10346570253) (lf 10346570253)) (node (lf 97959) (lf 7262020650440734) (lf 97959) (lf 97959)) (node (lf 8318658068976836) (lf 15349983509524) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17349179185324) (lf 7330463102296078) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 55913107) (lf 23116929059) (lf 55913107) (lf 55913107)) (node (lf 5588619561984085014) (lf 8949635451745324) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128983214411523092) (lf 16797531170872) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17487962426550) (lf 7331015810904100) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 7824008820896910) (lf 7048713514014736) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 25954186911) (lf 14043769247802) (lf 25954186911) (lf 25954186911)) (node (lf 128715) (lf 6485212726839304) (lf 128715) (lf 128715)) (node (lf 62049) (lf 8319478382252080) (lf 62049) (lf 62049)))) (node (node (node (lf 51726981) (lf 200005) (lf 51726981) (lf 51726981)) (node (lf 23800924809) (lf 8950869717981208) (lf 23800924809) (lf 23800924809)) (node (lf 14114132489) (lf 15348101308424) (lf 14114132489) (lf 14114132489)) (node (lf 61197991) (lf 23638073356) (lf 61197991) (lf 61197991))) (node (node (lf 41755279) (lf 201607) (lf 41755279) (lf 41755279)) (node (lf 8737018385) (lf 7048716735240232) (lf 8737018385) (lf 8737018385)) (node (lf 7825252091006094) (lf 14525353983012) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 56937) (lf 15962810120212) (lf 56937) (lf 56937))) (node (node (lf 41758343) (lf 17480968371258) (lf 41758343) (lf 41758343)) (node (lf 16257413687) (lf 14179329154092) (lf 16257413687) (lf 16257413687)) (node (lf 111315) (lf 16385215880254) (lf 111315) (lf 111315)) (node (lf 66451131) (lf 8388196248887332) (lf 66451131) (lf 66451131))) (node (node (lf 30249665169) (lf 7472300371771408) (lf 30249665169) (lf 30249665169)) (node (lf 66944671) (lf 7473131447949376) (lf 66944671) (lf 66944671)) (node (lf 66435797) (lf 6697143594672136) (lf 66435797) (lf 66435797)) (node (lf 198921) (lf 8319479455993912) (lf 198921) (lf 198921)))) (node (node (node (lf 3359904261) (lf 215375) (lf 3359904261) (lf 3359904261)) (node (lf 120493) (lf 6766965536346142) (lf 120493) (lf 120493)) (node (lf 31327621769) (lf 29973563404) (lf 31327621769) (lf 31327621769)) (node (lf 31333140648) (lf 27938289676) (lf 31333140648) (lf 31333140648))) (node (node (lf 10884489741) (lf 13770105589776) (lf 10884489741) (lf 10884489741)) (node (lf 15450533427) (lf 7050091124785192) (lf 15450533427) (lf 15450533427)) (node (lf 25469517) (lf 16246160021542) (lf 25469517) (lf 25469517)) (node (lf 12955422593949744) (lf 16792290388024) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 24872563337) (lf 14596229081166) (lf 24872563337) (lf 24872563337)) (node (lf 13219017609368) (lf 8879268049220662) (lf 13219017609368) (lf 13219017609368)) (node (lf 25473621) (lf 16799286225004) (lf 25473621) (lf 25473621)) (node (lf 34022746348) (lf 16240104994854) (lf 34022746348) (lf 34022746348))) (node (node (lf 60119717) (lf 7895474912664592) (lf 60119717) (lf 60119717)) (node (lf 25954181793) (lf 17343110508608) (lf 25954181793) (lf 25954181793)) (node (lf 30257029793) (lf 13487288907784) (lf 30257029793) (lf 30257029793)) (node (lf 205077) (lf 16386939738172) (lf 205077) (lf 205077))))) (node (node (node (node (lf 4650039322884967428) (lf 200999) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6587436553) (lf 8878027072098328) (lf 6587436553) (lf 6587436553)) (node (lf 30789702341) (lf 8881057708419148) (lf 30789702341) (lf 30789702341)) (node (lf 16661580728514) (lf 11289062546444) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 7048439726935172) (lf 215393) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31856089765) (lf 12803060560926) (lf 31856089765) (lf 31856089765)) (node (lf 12502469133) (lf 32002333708) (lf 12502469133) (lf 12502469133)) (node (lf 16805829165) (lf 12665895809038) (lf 16805829165) (lf 16805829165))) (node (node (lf 39660179) (lf 26213937182) (lf 39660179) (lf 39660179)) (node (lf 64309909) (lf 15415742873640) (lf 64309909) (lf 64309909)) (node (lf 15421268398224) (lf 16797529073712) (lf 15421268398224) (lf 15421268398224)) (node (lf 66448085) (lf 6486041118662692) (lf 66448085) (lf 66448085))) (node (node (lf 29569922196) (lf 10877036149776) (lf 29569922196) (lf 29569922196)) (node (lf 8740697631) (lf 17479207809078) (lf 8740697631) (lf 8740697631)) (node (lf 6237280849675981850) (lf 8594763239398408) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 65145) (lf 16791205083184) (lf 65145) (lf 65145)))) (node (node (node (lf 18092549) (lf 201017) (lf 18092549) (lf 18092549)) (node (lf 5335924988247820296) (lf 7261195211407384) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 52792967) (lf 17345794863188) (lf 52792967) (lf 52792967)) (node (lf 62245573) (lf 12116652214284) (lf 62245573) (lf 62245573))) (node (node (lf 9434640309031940) (lf 199029) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 122559) (lf 8951007962242078) (lf 122559) (lf 122559)) (node (lf 16247378252996) (lf 29978869816) (lf 16247378252996) (lf 16247378252996)) (node (lf 33349199) (lf 14312731080718) (lf 33349199) (lf 33349199))) (node (node (lf 55913093) (lf 13426115510326) (lf 55913093) (lf 55913093)) (node (lf 33200369331) (lf 7472304129867820) (lf 33200369331) (lf 33200369331)) (node (lf 32939281045) (lf 28374507580) (lf 32939281045) (lf 32939281045)) (node (lf 16271069753) (lf 13491047004196) (lf 16271069753) (lf 16271069753))) (node (node (lf 59064991) (lf 8948669620967440) (lf 59064991) (lf 59064991)) (node (lf 34276212407) (lf 15418158792762) (lf 34276212407) (lf 34276212407)) (node (lf 113245) (lf 8174062599686152) (lf 113245) (lf 113245)) (node (lf 197891) (lf 16241715607602) (lf 197891) (lf 197891)))) (node (node (node (lf 10231303) (lf 209221) (lf 10231303) (lf 10231303)) (node (lf 31317117577) (lf 7895888303269912) (lf 31317117577) (lf 31317117577)) (node (lf 5912387943877871624) (lf 28355622920) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 60657319) (lf 15966568210444) (lf 60657319) (lf 60657319))) (node (node (lf 41754247) (lf 221567) (lf 41754247) (lf 41754247)) (node (lf 46488233) (lf 8878304097490984) (lf 46488233) (lf 46488233)) (node (lf 107089) (lf 15352403632164) (lf 107089) (lf 107089)) (node (lf 56881) (lf 16239850215460) (lf 56881) (lf 56881))) (node (node (lf 78361) (lf 14594751899712) (lf 78361) (lf 78361)) (node (lf 8739115545) (lf 14591646017580) (lf 8739115545) (lf 8739115545)) (node (lf 111255) (lf 16246167885892) (lf 111255) (lf 111255)) (node (lf 65922747) (lf 8390120394250276) (lf 65922747) (lf 65922747))) (node (node (lf 26147) (lf 8950044010512400) (lf 26147) (lf 26147)) (node (lf 8740698673) (lf 8950875086690368) (lf 8740698673) (lf 8740698673)) (node (lf 129757) (lf 8315624722817032) (lf 129757) (lf 129757)) (node (lf 203021) (lf 15968447265852) (lf 203021) (lf 203021)))) (node (node (node (lf 9808650761) (lf 212309) (lf 9808650761) (lf 9808650761)) (node (lf 31455795338) (lf 11566109970462) (lf 31455795338) (lf 31455795338)) (node (lf 8177644761352328) (lf 29976715276) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31332602024) (lf 32779565068) (lf 31332602024) (lf 31332602024))) (node (node (lf 9575653213214728) (lf 17336668030480) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 10774259677545490) (lf 7894516061208616) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 13040390673) (lf 14523746509872) (lf 13040390673) (lf 13040390673)) (node (lf 64349875) (lf 15969267273796) (lf 64349875) (lf 64349875))) (node (node (lf 7612489329617032) (lf 17482447125582) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 16524801587) (lf 13218598649910) (lf 16524801587) (lf 16524801587)) (node (lf 25473609) (lf 12112894105608) (lf 25473609) (lf 25473609)) (node (lf 34021169372) (lf 8177090283216934) (lf 34021169372) (lf 34021169372))) (node (node (lf 10351220159693830) (lf 8951418400057360) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 25953923232) (lf 7895344989902920) (lf 25953923232) (lf 25953923232)) (node (lf 15491736383648) (lf 16373517940744) (lf 15491736383648) (lf 15491736383648)) (node (lf 214297) (lf 8177093504442430) (lf 214297) (lf 214297))))) (node (node (node (node (lf 99973) (lf 208167) (lf 99973) (lf 99973)) (node (lf 14103629321) (lf 7893139524179992) (lf 14103629321) (lf 14103629321)) (node (lf 8036632798268098) (lf 17482160599116) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27576869) (lf 14312731057164) (lf 27576869) (lf 27576869))) (node (node (lf 3938827) (lf 197987) (lf 3938827) (lf 3938827)) (node (lf 90767) (lf 7261196016713758) (lf 90767) (lf 90767)) (node (lf 5984585725245949964) (lf 15346760698894) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 31871310509) (lf 11289068849166) (lf 31871310509) (lf 31871310509))) (node (node (lf 47003283) (lf 14182428744744) (lf 47003283) (lf 47003283)) (node (lf 32795871380) (lf 17477328760872) (lf 32795871380) (lf 32795871380)) (node (lf 109267) (lf 29978818616) (lf 109267) (lf 109267)) (node (lf 33354359) (lf 7330466055086116) (lf 33354359) (lf 33354359))) (node (node (lf 81439) (lf 6555857423192080) (lf 81439) (lf 81439)) (node (lf 17062723103) (lf 7261199774810170) (lf 17062723103) (lf 17062723103)) (node (lf 128733) (lf 12665894236168) (lf 128733) (lf 128733)) (node (lf 65089) (lf 8316592164207664) (lf 65089) (lf 65089)))) (node (node (node (lf 9710085) (lf 203069) (lf 9710085) (lf 9710085)) (node (lf 31317118629) (lf 8950045084254232) (lf 31317118629) (lf 31317118629)) (node (lf 8106588688450694) (lf 17484844953696) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 60132005) (lf 13491046991884) (lf 60132005) (lf 60132005))) (node (node (lf 4165213703) (lf 207221) (lf 4165213703) (lf 4165213703)) (node (lf 62750351) (lf 15414400696350) (lf 62750351) (lf 62750351)) (node (lf 14919441935) (lf 32002359406) (lf 14919441935) (lf 14919441935)) (node (lf 66969319) (lf 7331425174977550) (lf 66969319) (lf 66969319))) (node (node (lf 8139287) (lf 13426116558906) (lf 8139287) (lf 8139287)) (node (lf 8668436978558118) (lf 8950047768608812) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 8600133718083732) (lf 31730751548) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 128635) (lf 16377276037156) (lf 128635) (lf 128635))) (node (node (lf 50676377) (lf 12526303603728) (lf 50676377) (lf 50676377)) (node (lf 50165431) (lf 17479744679994) (lf 50165431) (lf 50165431)) (node (lf 24422989) (lf 6485350165793800) (lf 24422989) (lf 24422989)) (node (lf 201987) (lf 16242520913976) (lf 201987) (lf 201987)))) (node (node (node (lf 52236935) (lf 216393) (lf 52236935) (lf 52236935)) (node (lf 31321313929) (lf 15413595389976) (lf 31321313929) (lf 31321313929)) (node (lf 31325523593) (lf 14527762571272) (lf 31325523593) (lf 31325523593)) (node (lf 31773257) (lf 15966836646924) (lf 31773257) (lf 31773257))) (node (node (lf 2285640201) (lf 10877022256144) (lf 2285640201) (lf 2285640201)) (node (lf 46486161) (lf 12529524829224) (lf 46486161) (lf 46486161)) (node (lf 10892384785) (lf 16797525927972) (lf 10892384785) (lf 10892384785)) (node (lf 28627505) (lf 13080364874800) (lf 28627505) (lf 28627505))) (node (node (lf 9857679021583380) (lf 17480969944128) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 10985779033828392) (lf 8881878047178796) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 114375) (lf 16385220598864) (lf 114375) (lf 114375)) (node (lf 32828013) (lf 8174891259944998) (lf 32828013) (lf 32828013))) (node (node (lf 10280714513697314) (lf 13763254194192) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 17071665) (lf 8951012525644864) (lf 17071665) (lf 17071665)) (node (lf 65119) (lf 12662653087752) (lf 65119) (lf 65119)) (node (lf 206095) (lf 16244131530812) (lf 206095) (lf 206095)))) (node (node (node (lf 22720877191) (lf 221525) (lf 22720877191) (lf 22720877191)) (node (lf 14642600485) (lf 11840987879454) (lf 14642600485) (lf 14642600485)) (node (lf 20748875) (lf 55343116) (lf 20748875) (lf 20748875)) (node (lf 65919723) (lf 16380765699084) (lf 65919723) (lf 65919723))) (node (node (lf 28097979023) (lf 13423423281176) (lf 28097979023) (lf 28097979023)) (node (lf 63796915) (lf 13766475419688) (lf 63796915) (lf 63796915)) (node (lf 30253883085) (lf 28366108720) (lf 30253883085) (lf 30253883085)) (node (lf 8813030826419378) (lf 16383194750032) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 15482395) (lf 17484863044704) (lf 15482395) (lf 15482395)) (node (lf 65896123) (lf 13768354467894) (lf 65896123) (lf 65896123)) (node (lf 23368217) (lf 13487288883208) (lf 23368217) (lf 23368217)) (node (lf 6885977045520137278) (lf 8389845784776742) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 44387975) (lf 17336668057616) (lf 44387975) (lf 44387975)) (node (lf 35395) (lf 14183087250504) (lf 35395) (lf 35395)) (node (lf 58981) (lf 8386955540200456) (lf 58981) (lf 58981)) (node (lf 213279) (lf 8317831799152708) (lf 213279) (lf 213279))))) (node (node (node (node (lf 75403) (lf 198961) (lf 75403) (lf 75403)) (node (lf 7661177353) (lf 6767926803721240) (lf 7661177353) (lf 7661177353)) (node (lf 8036632797480068) (lf 8951426721556558) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30722629) (lf 16237689055244) (lf 30722629) (lf 30722629))) (node (node (lf 79499) (lf 204137) (lf 79499) (lf 79499)) (node (lf 62743207) (lf 8879677144858654) (lf 62743207) (lf 62743207)) (node (lf 31863445189) (lf 29967808526) (lf 31863445189) (lf 31863445189)) (node (lf 34019318445) (lf 7329775907523598) (lf 34019318445) (lf 34019318445))) (node (node (lf 11415071237) (lf 13217241782307) (lf 11415071237) (lf 11415071237)) (node (lf 7664854567) (lf 8878991829134380) (lf 7664854567) (lf 7664854567)) (node (lf 109141) (lf 16246164740152) (lf 109141) (lf 109141)) (node (lf 64874167) (lf 8597103459721252) (lf 64874167) (lf 64874167))) (node (node (lf 10069198377856014) (lf 8878025998356496) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17062194719) (lf 8879680902955066) (lf 17062194719) (lf 17062194719)) (node (lf 114331) (lf 15964429144072) (lf 114331) (lf 114331)) (node (lf 32830017) (lf 8177091625394224) (lf 32830017) (lf 32830017)))) (node (node (node (lf 43324037) (lf 211265) (lf 43324037) (lf 43324037)) (node (lf 24874667657) (lf 8950594840072216) (lf 24874667657) (lf 24874667657)) (node (lf 14112034313) (lf 28355598344) (lf 14112034313) (lf 14112034313)) (node (lf 27037223) (lf 16789594458124) (lf 27037223) (lf 27037223))) (node (node (lf 38084235) (lf 214393) (lf 38084235) (lf 38084235)) (node (lf 6588486161) (lf 17475986583582) (lf 6588486161) (lf 6588486161)) (node (lf 6020685853485730830) (lf 15348108648484) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 29153897) (lf 8317824551395342) (lf 29153897) (lf 29153897))) (node (node (lf 41759383) (lf 14594750326842) (lf 41759383) (lf 41759383)) (node (lf 8668436843023510) (lf 7473128763594796) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 42567) (lf 32807643196) (lf 42567) (lf 42567)) (node (lf 32298555) (lf 7331840444631076) (lf 32298555) (lf 32298555))) (node (node (lf 59081377) (lf 12801181512720) (lf 59081377) (lf 59081377)) (node (lf 34275686047) (lf 13769696645184) (lf 34275686047) (lf 34275686047)) (node (lf 59095757) (lf 8314937528044552) (lf 59095757) (lf 59095757)) (node (lf 207763) (lf 8175855748545592) (lf 207763) (lf 207763)))) (node (node (node (lf 43855495) (lf 216397) (lf 43855495) (lf 43855495)) (node (lf 8175442375036040) (lf 17475181277208) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 31329718981) (lf 29967784972) (lf 31329718981) (lf 31329718981)) (node (lf 6489412817325690920) (lf 16242520911884) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10876100105) (lf 13425300239376) (lf 10876100105) (lf 10876100105)) (node (lf 25950507665) (lf 7190416297325608) (lf 25950507665) (lf 25950507665)) (node (lf 13040393745) (lf 28363487270) (lf 13040393745) (lf 13040393745)) (node (lf 53841) (lf 13081438616632) (lf 53841) (lf 53841))) (node (node (lf 24872563351) (lf 17344202864712) (lf 24872563351) (lf 24872563351)) (node (lf 25952612009) (lf 8954170937243692) (lf 25952612009) (lf 25952612009)) (node (lf 102039) (lf 16798749354088) (lf 102039) (lf 102039)) (node (lf 6849877879488034876) (lf 8316178505166886) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 45437605) (lf 7895337473710096) (lf 45437605) (lf 45437605)) (node (lf 17068593) (lf 8951424842508352) (lf 17068593) (lf 17068593)) (node (lf 130783) (lf 8175436989231112) (lf 130783) (lf 130783)) (node (lf 216337) (lf 16383181627452) (lf 216337) (lf 216337)))) (node (node (node (lf 27015844485) (lf 221527) (lf 27015844485) (lf 27015844485)) (node (lf 8199096845) (lf 6767927609027614) (lf 8199096845) (lf 8199096845)) (node (lf 54367883) (lf 28371355660) (lf 54367883) (lf 54367883)) (node (lf 62772939) (lf 16245742149644) (lf 62772939) (lf 62772939))) (node (node (lf 28097987217) (lf 26212364312) (lf 28097987217) (lf 28097987217)) (node (lf 48588437) (lf 8880503120762920) (lf 48588437) (lf 48588437)) (node (lf 30253883025) (lf 14526162438192) (lf 30253883025) (lf 30253883025)) (node (lf 13097123769017444) (lf 6203878945082404) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 95899) (lf 34142485624) (lf 95899) (lf 95899)) (node (lf 16794286651) (lf 8950873744513078) (lf 16794286651) (lf 16794286651)) (node (lf 56994457) (lf 16785836349448) (lf 56994457) (lf 56994457)) (node (lf 17557085600958) (lf 6908804953305136) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 60640903) (lf 6766277536267288) (lf 60640903) (lf 60640903)) (node (lf 104131) (lf 15420037840968) (lf 104131) (lf 104131)) (node (lf 124645) (lf 8177086256685064) (lf 124645) (lf 124645)) (node (lf 220447) (lf 8390126299830352) (lf 220447) (lf 220447)))))) (node (node (node (node (node (lf 5637) (lf 207141) (lf 5637) (lf 5637)) (node (lf 5513169417) (lf 6415121007530008) (lf 5513169417) (lf 5513169417)) (node (lf 5840189336398889988) (lf 14183624121420) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124651) (lf 8389841758244872) (lf 124651) (lf 124651))) (node (node (lf 5921439234722948) (lf 207763) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 46488229) (lf 8949358694788126) (lf 46488229) (lf 46488229)) (node (lf 14651005509) (lf 31197024268) (lf 14651005509) (lf 14651005509)) (node (lf 32823885) (lf 16386939738124) (lf 32823885) (lf 32823885))) (node (node (lf 14317315498632) (lf 13770109259806) (lf 14317315498632) (lf 14317315498632)) (node (lf 48581269) (lf 8951009304419368) (lf 48581269) (lf 48581269)) (node (lf 15421268400328) (lf 16247773255728) (lf 15421268400328) (lf 15421268400328)) (node (lf 64349909) (lf 8314941286140964) (lf 64349909) (lf 64349909))) (node (node (lf 58016405) (lf 8947295231422480) (lf 58016405) (lf 58016405)) (node (lf 21732014455340) (lf 8881879389356086) (lf 21732014455340) (lf 21732014455340)) (node (lf 47691) (lf 6694807132445704) (lf 47691) (lf 47691)) (node (lf 65149) (lf 15966568216624) (lf 65149) (lf 65149)))) (node (node (node (lf 3412485) (lf 202035) (lf 3412485) (lf 3412485)) (node (lf 14105727497) (lf 7894101596861464) (lf 14105727497) (lf 14105727497)) (node (lf 20745735) (lf 8954175500646478) (lf 20745735) (lf 20745735)) (node (lf 61196997) (lf 25543343116) (lf 61196997) (lf 61196997))) (node (node (lf 9432437527680004) (lf 205711) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 85647) (lf 14040011151390) (lf 85647) (lf 85647)) (node (lf 15146256012484) (lf 29973626916) (lf 15146256012484) (lf 15146256012484)) (node (lf 8882779749193900) (lf 12663458394126) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 78485) (lf 23116940844) (lf 78485) (lf 78485)) (node (lf 25684176563) (lf 7050091661656108) (lf 25684176563) (lf 25684176563)) (node (lf 6128982939130169364) (lf 28369779772) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 31780457) (lf 8175440747327524) (lf 31780457) (lf 31780457))) (node (node (lf 7824008685366414) (lf 7189451003418640) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34276212411) (lf 7895480549809210) (lf 34276212411) (lf 34276212411)) (node (lf 104091) (lf 11288263542792) (lf 104091) (lf 104091)) (node (lf 62017) (lf 8389847126954032) (lf 62017) (lf 62017)))) (node (node (node (lf 69127) (lf 202053) (lf 69127) (lf 69127)) (node (lf 31319216805) (lf 14176644799512) (lf 31319216805) (lf 31319216805)) (node (lf 5912387943877872708) (lf 12662659117064) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64872167) (lf 13080339177484) (lf 64872167) (lf 64872167))) (node (node (lf 54338191) (lf 212349) (lf 54338191) (lf 54338191)) (node (lf 12866065) (lf 7189454224644136) (lf 12866065) (lf 12866065)) (node (lf 8389164252632206) (lf 15349987703844) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 29151825) (lf 16237689075732) (lf 29151825) (lf 29151825))) (node (node (lf 48053911) (lf 13770118172736) (lf 48053911) (lf 48053911)) (node (lf 7664849433) (lf 8880641096588332) (lf 7664849433) (lf 7664849433)) (node (lf 114393) (lf 16797532743742) (lf 114393) (lf 114393)) (node (lf 66975475) (lf 8319476771639332) (lf 66975475) (lf 66975475))) (node (node (lf 7894515137982608) (lf 7894512839983120) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 8950050334534814) (lf 7895343916161088) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 113365) (lf 6908249828777992) (lf 113365) (lf 113365)) (node (lf 206089) (lf 8389848200695864) (lf 206089) (lf 206089)))) (node (node (node (lf 9804452357) (lf 216399) (lf 9804452357) (lf 9804452357)) (node (lf 95883) (lf 7048440515153950) (lf 95883) (lf 95883)) (node (lf 8177645701663940) (lf 28363475980) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16042568028328) (lf 31165806604) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 10884489737) (lf 15412515341840) (lf 10884489737) (lf 10884489737)) (node (lf 10770410849977362) (lf 7190828614189096) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 13040392721) (lf 16247770634278) (lf 13040392721) (lf 13040392721)) (node (lf 124531) (lf 26348652604) (lf 124531) (lf 124531))) (node (node (lf 29173826201) (lf 15420862808142) (lf 29173826201) (lf 29173826201)) (node (lf 95803) (lf 8949636793922614) (lf 95803) (lf 95803)) (node (lf 23374409) (lf 9776422983688) (lf 23374409) (lf 23374409)) (node (lf 34022746332) (lf 16377544472614) (lf 34022746332) (lf 34022746332))) (node (node (lf 15691170269828) (lf 14175571057680) (lf 15691170269828) (lf 15691170269828)) (node (lf 25952608929) (lf 17480549986368) (lf 25952608929) (lf 25952608929)) (node (lf 30255981217) (lf 14311925774344) (lf 30255981217) (lf 30255981217)) (node (lf 206101) (lf 16799258171452) (lf 206101) (lf 206101))))) (node (node (node (node (lf 69253) (lf 202023) (lf 69253) (lf 69253)) (node (lf 14105727527) (lf 8948395816800280) (lf 14105727527) (lf 14105727527)) (node (lf 27567426181) (lf 8951426453121100) (lf 27567426181) (lf 27567426181)) (node (lf 117349) (lf 12113699413004) (lf 117349) (lf 117349))) (node (node (lf 7048439728771718) (lf 217441) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31721609892) (lf 8879264827995166) (lf 31721609892) (lf 31721609892)) (node (lf 14649952781) (lf 32804497420) (lf 14649952781) (lf 14649952781)) (node (lf 6561611424266754092) (lf 13078212672526) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 40708755) (lf 17343522076702) (lf 40708755) (lf 40708755)) (node (lf 24742807700) (lf 8881877510307880) (lf 24742807700) (lf 24742807700)) (node (lf 15421267873936) (lf 28366633010) (lf 15421267873936) (lf 15421267873936)) (node (lf 64342741) (lf 12116655366180) (lf 64342741) (lf 64342741))) (node (node (lf 57753754) (lf 8877338803584016) (lf 57753754) (lf 57753754)) (node (lf 17062723131) (lf 8954172279420982) (lf 17062723131) (lf 17062723131)) (node (lf 114397) (lf 10188751906824) (lf 114397) (lf 114397)) (node (lf 33354337) (lf 6909217270168624) (lf 33354337) (lf 33354337)))) (node (node (node (lf 5511685) (lf 205113) (lf 5511685) (lf 5511685)) (node (lf 23800925861) (lf 7894513913724952) (lf 23800925861) (lf 23800925861)) (node (lf 60661447) (lf 17483234340948) (lf 60661447) (lf 60661447)) (node (lf 62245541) (lf 12666410125324) (lf 62245541) (lf 62245541))) (node (node (lf 9434640309819908) (lf 200053) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 122511) (lf 14589766969374) (lf 122511) (lf 122511)) (node (lf 16247379040964) (lf 58540092) (lf 16247379040964) (lf 16247379040964)) (node (lf 34288293583) (lf 15962004813838) (lf 34288293583) (lf 34288293583))) (node (node (lf 109205) (lf 14182432414774) (lf 109205) (lf 109205)) (node (lf 25684176551) (lf 7894516598079532) (lf 25684176551) (lf 25684176551)) (node (lf 8600134121530564) (lf 29985120316) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 31773273) (lf 14315683870756) (lf 31773273) (lf 31773273))) (node (node (lf 30241275545) (lf 6767925729979408) (lf 30241275545) (lf 30241275545)) (node (lf 50691743) (lf 8881879926227002) (lf 50691743) (lf 50691743)) (node (lf 25475669) (lf 8314800089090056) (lf 25475669) (lf 25475669)) (node (lf 199555) (lf 8177091893829682) (lf 199555) (lf 199555)))) (node (node (node (lf 37556871) (lf 211273) (lf 37556871) (lf 37556871)) (node (lf 24876765833) (lf 14588961663000) (lf 24876765833) (lf 24876765833)) (node (lf 28104298181) (lf 29966235656) (lf 28104298181) (lf 28104298181)) (node (lf 8671741968485542) (lf 16241447165964) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 54337159) (lf 51179555) (lf 54337159) (lf 54337159)) (node (lf 50684589) (lf 8948672842192936) (lf 50684589) (lf 50684589)) (node (lf 10892384841) (lf 15972892200996) (lf 10892384841) (lf 10892384841)) (node (lf 29139505) (lf 22322116646) (lf 29139505) (lf 29139505))) (node (node (lf 7656974857) (lf 15419385626688) (lf 7656974857) (lf 7656974857)) (node (lf 16257413673) (lf 8881053413451820) (lf 16257413673) (lf 16257413673)) (node (lf 108231) (lf 16795923703876) (lf 108231) (lf 108231)) (node (lf 65918651) (lf 6486041387098150) (lf 65918651) (lf 65918651))) (node (node (lf 84517) (lf 7191375148781584) (lf 84517) (lf 84517)) (node (lf 17071677) (lf 7895481355115584) (lf 17071677) (lf 17071677)) (node (lf 114271) (lf 8597099701624840) (lf 114271) (lf 114271)) (node (lf 206093) (lf 16243326221372) (lf 206093) (lf 206093)))) (node (node (node (lf 9808654857) (lf 214357) (lf 9808654857) (lf 9808654857)) (node (lf 88621) (lf 8878027877404702) (lf 88621) (lf 88621)) (node (lf 8177645701663880) (lf 28366627852) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 120427) (lf 14319173532684) (lf 120427) (lf 120427))) (node (node (lf 21647138441) (lf 17343518406672) (lf 21647138441) (lf 21647138441)) (node (lf 49114803) (lf 13216719601704) (lf 49114803) (lf 49114803)) (node (lf 21271057) (lf 15348380230704) (lf 21271057) (lf 21271057)) (node (lf 65924851) (lf 16244145182788) (lf 65924851) (lf 65924851))) (node (node (lf 7612490269928584) (lf 28505337940) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 11056284949046298) (lf 8879680366084150) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 31769177) (lf 12662652016648) (lf 31769177) (lf 31769177)) (node (lf 130687) (lf 8317827772620838) (lf 130687) (lf 130687))) (node (node (lf 5299825683971458054) (lf 15412521648144) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25953919136) (lf 14045648296008) (lf 25953919136) (lf 25953919136)) (node (lf 15491736379552) (lf 16785836374024) (lf 15491736379552) (lf 15491736379552)) (node (lf 217369) (lf 8317830993846334) (lf 217369) (lf 217369))))) (node (node (node (node (lf 71303) (lf 214313) (lf 71303) (lf 71303)) (node (lf 7663276581) (lf 11840182573080) (lf 7663276581) (lf 7663276581)) (node (lf 7473132551373956) (lf 8954175232211020) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30726757) (lf 16236883745804) (lf 30726757) (lf 30726757))) (node (node (lf 9364131710244875) (lf 200035) (lf 9364131710244875) (lf 9364131710244875)) (node (lf 122545) (lf 7472302250819614) (lf 122545) (lf 122545)) (node (lf 5984586550283113484) (lf 15348102881294) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 34019330765) (lf 7329638468569102) (lf 34019330765) (lf 34019330765))) (node (node (lf 7400970914441363) (lf 26216558632) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32797444244) (lf 8954170400372776) (lf 32797444244) (lf 32797444244)) (node (lf 108227) (lf 15349992946744) (lf 108227) (lf 108227)) (node (lf 31780407) (lf 8174890991509540) (lf 31780407) (lf 31780407))) (node (node (lf 10069194215795726) (lf 7048438636105744) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8471211551) (lf 7472306008916026) (lf 8471211551) (lf 8471211551)) (node (lf 113307) (lf 21510518792) (lf 113307) (lf 113307)) (node (lf 33342017) (lf 7331842055243824) (lf 33342017) (lf 33342017)))) (node (node (node (lf 18098693) (lf 205117) (lf 18098693) (lf 18098693)) (node (lf 24876765863) (lf 7472851201331224) (lf 24876765863) (lf 24876765863)) (node (lf 102985) (lf 8954177916565600) (lf 102985) (lf 102985)) (node (lf 118375) (lf 14315683858444) (lf 118375) (lf 118375))) (node (node (lf 10611335695) (lf 203659) (lf 10611335695) (lf 10611335695)) (node (lf 16380783053966) (lf 8881876168130590) (lf 16380783053966) (lf 16380783053966)) (node (lf 6020685853485732934) (lf 32807665780) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62770895) (lf 8175850111400974) (lf 62770895) (lf 62770895))) (node (node (lf 14430743) (lf 13770116599866) (lf 14430743) (lf 14430743)) (node (lf 8668436978558102) (lf 13767012290604) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 48729) (lf 31733897276) (lf 48729) (lf 48729)) (node (lf 32831035) (lf 16789594470436) (lf 32831035) (lf 32831035))) (node (node (lf 59064985) (lf 8949356815739920) (lf 59064985) (lf 59064985)) (node (lf 34275686071) (lf 8954172816291898) (lf 34275686071) (lf 34275686071)) (node (lf 32815701) (lf 11425702497288) (lf 32815701) (lf 32815701)) (node (lf 203659) (lf 16379960391736) (lf 203659) (lf 203659)))) (node (node (node (lf 39657095) (lf 221513) (lf 39657095) (lf 39657095)) (node (lf 6486041818646664) (lf 8881875362824216) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 29180138181) (lf 15352396292104) (lf 29180138181) (lf 29180138181)) (node (lf 31773225) (lf 24711819276) (lf 31773225) (lf 31773225))) (node (node (lf 6581132813) (lf 11839094937616) (lf 6581132813) (lf 6581132813)) (node (lf 50684561) (lf 8878991292263464) (lf 50684561) (lf 50684561)) (node (lf 21274185) (lf 14523475451942) (lf 21274185) (lf 21274185)) (node (lf 55889) (lf 13492681738288) (lf 55889) (lf 55889))) (node (node (lf 5047131659050690568) (lf 14183106911304) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 50688695) (lf 8952246791880748) (lf 50688695) (lf 50688695)) (node (lf 126687) (lf 16248990390376) (lf 126687) (lf 126687)) (node (lf 32827965) (lf 7330603762476070) (lf 32827965) (lf 32827965))) (node (node (lf 5263725831013024772) (lf 8880225021628432) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740172337) (lf 7895893671979072) (lf 8740172337) (lf 8740172337)) (node (lf 48671) (lf 6697693350490120) (lf 48671) (lf 48671)) (node (lf 211217) (lf 16381571008572) (lf 211217) (lf 211217)))) (node (node (node (lf 27015844487) (lf 210263) (lf 27015844487) (lf 27015844487)) (node (lf 8200149517) (lf 8878302755313694) (lf 8200149517) (lf 8200149517)) (node (lf 54368971) (lf 58488844) (lf 54368971) (lf 54368971)) (node (lf 62248651) (lf 14319978842124) (lf 62248651) (lf 62248651))) (node (node (lf 23798817417) (lf 13425302336536) (lf 23798817417) (lf 23798817417)) (node (lf 32662972051) (lf 8880228242853928) (lf 32662972051) (lf 32662972051)) (node (lf 28105874065) (lf 29976721456) (lf 28105874065) (lf 28105874065)) (node (lf 125557) (lf 16248977021032) (lf 125557) (lf 125557))) (node (node (lf 81563) (lf 33874049144) (lf 81563) (lf 81563)) (node (lf 65894067) (lf 8880230121902134) (lf 65894067) (lf 65894067)) (node (lf 31765017) (lf 14311925749768) (lf 31765017) (lf 31765017)) (node (lf 34291445487) (lf 7330605104653360) (lf 34291445487) (lf 34291445487))) (node (node (lf 60641959) (lf 17474107535376) (lf 60641959) (lf 60641959)) (node (lf 36419) (lf 8951013599386696) (lf 36419) (lf 36419)) (node (lf 6381115388755739682) (lf 7331836686534664) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 215327) (lf 8319481066606660) (lf 215327) (lf 215327))))) (node (node (node (node (lf 99979) (lf 201009) (lf 99979) (lf 99979)) (node (lf 14107824677) (lf 7893826718952472) (lf 14107824677) (lf 14107824677)) (node (lf 101959) (lf 15420843147342) (lf 101959) (lf 101959)) (node (lf 30722597) (lf 22053668876) (lf 30722597) (lf 30722597))) (node (node (lf 104075) (lf 207209) (lf 104075) (lf 104075)) (node (lf 50160271) (lf 8950045889560606) (lf 50160271) (lf 50160271)) (node (lf 31864494789) (lf 15349981936654) (lf 31864494789) (lf 31864494789)) (node (lf 17349179197644) (lf 6274931931766798) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 18969802318852) (lf 13217242578988) (lf 18969802318852) (lf 18969802318852)) (node (lf 8470687271) (lf 8949360573836332) (lf 8470687271) (lf 8470687271)) (node (lf 15725791765) (lf 16247775352888) (lf 15725791765) (lf 15725791765)) (node (lf 66973415) (lf 7330603494040612) (lf 66973415) (lf 66973415))) (node (node (lf 5155429569463331854) (lf 8948394743058448) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 11197297584796726) (lf 8950049647657018) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 108235) (lf 16376746007560) (lf 108235) (lf 108235)) (node (lf 64097) (lf 8317829114798128) (lf 64097) (lf 64097)))) (node (node (node (lf 51712645) (lf 219457) (lf 51712645) (lf 51712645)) (node (lf 31321313959) (lf 7262019845134360) (lf 31321313959) (lf 31321313959)) (node (lf 14114132549) (lf 29966211080) (lf 14114132549) (lf 14114132549)) (node (lf 62771943) (lf 22295890956) (lf 62771943) (lf 62771943))) (node (node (lf 27821153931) (lf 215971) (lf 27821153931) (lf 27821153931)) (node (lf 8737020433) (lf 8954169058195486) (lf 8737020433) (lf 8737020433)) (node (lf 28105873039) (lf 15349182394404) (lf 28105873039) (lf 28105873039)) (node (lf 56941) (lf 8388193296097294) (lf 56941) (lf 56941))) (node (node (lf 48050839) (lf 15419384053818) (lf 48050839) (lf 48050839)) (node (lf 94777) (lf 14041890199596) (lf 94777) (lf 94777)) (node (lf 60999) (lf 15350799829054) (lf 60999) (lf 60999)) (node (lf 66976507) (lf 8176265381054500) (lf 66976507) (lf 66976507))) (node (node (lf 25946305169) (lf 8949631693648912) (lf 25946305169) (lf 25946305169)) (node (lf 50163359) (lf 8880231464079424) (lf 50163359) (lf 50163359)) (node (lf 66437853) (lf 8385306272746504) (lf 66437853) (lf 66437853)) (node (lf 208131) (lf 8316593237949496) (lf 208131) (lf 208131)))) (node (node (node (lf 6977933276680327) (lf 221517) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8175442375035016) (lf 8954168252889112) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 29178038921) (lf 29969360908) (lf 29178038921) (lf 29178038921)) (node (lf 31333388969) (lf 16792278822924) (lf 31333388969) (lf 31333388969))) (node (node (lf 10884489743) (lf 13213484482576) (lf 10884489743) (lf 10884489743)) (node (lf 13217941246096) (lf 7260785042027560) (lf 13217941246096) (lf 13217941246096)) (node (lf 21274129) (lf 29974100006) (lf 21274129) (lf 21274129)) (node (lf 53809) (lf 13493755480120) (lf 53809) (lf 53809))) (node (node (lf 24870465161) (lf 27431596108) (lf 24870465161) (lf 24870465161)) (node (lf 50688681) (lf 6768205708162102) (lf 50688681) (lf 50688681)) (node (lf 126615) (lf 16386966215788) (lf 126615) (lf 126615)) (node (lf 34023009005) (lf 13491315439654) (lf 34023009005) (lf 34023009005))) (node (node (lf 23264053893) (lf 14038132103184) (lf 23264053893) (lf 23264053893)) (node (lf 11263474171670576) (lf 15418964099136) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 114335) (lf 8316174478635016) (lf 114335) (lf 114335)) (node (lf 220433) (lf 16248963387452) (lf 220433) (lf 220433)))) (node (node (node (lf 27022135941) (lf 210267) (lf 27022135941) (lf 27022135941)) (node (lf 14645746213) (lf 7260508821941278) (lf 14645746213) (lf 14645746213)) (node (lf 8247326714725514) (lf 29981968396) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 122603) (lf 16383181627404) (lf 122603) (lf 122603))) (node (node (lf 12116140825736) (lf 17343520503832) (lf 12116140825736) (lf 12116140825736)) (node (lf 64320179) (lf 8950871865464872) (lf 64320179) (lf 64320179)) (node (lf 30253882057) (lf 14317295280176) (lf 30253882057) (lf 30253882057)) (node (lf 13097123365570644) (lf 6485353923890212) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 41760403) (lf 17488621141116) (lf 41760403) (lf 41760403)) (node (lf 16793237037) (lf 7895480012938294) (lf 16793237037) (lf 16793237037)) (node (lf 59093705) (lf 11014210853896) (lf 59093705) (lf 59093705)) (node (lf 17557083503806) (lf 8175442357940272) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 15829951401606) (lf 7047752515075096) (lf 15829951401606) (lf 15829951401606)) (node (lf 100933) (lf 17344184250440) (lf 100933) (lf 100933)) (node (lf 117443) (lf 8317823746088968) (lf 117443) (lf 117443)) (node (lf 198949) (lf 8390129521055848) (lf 198949) (lf 198949)))))) (node (node (node (node (node (lf 5639) (lf 208165) (lf 5639) (lf 5639)) (node (lf 14103629349) (lf 6766964731039768) (lf 14103629349) (lf 14103629349)) (node (lf 5840189336935760900) (lf 8951014136257612) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120515) (lf 8600947992350728) (lf 120515) (lf 120515))) (node (node (lf 7047339141565572) (lf 211297) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 62218925) (lf 6768202486936606) (lf 62218925) (lf 62218925)) (node (lf 10891856397) (lf 31730751500) (lf 10891856397) (lf 10891856397)) (node (lf 32823853) (lf 16799258171404) (lf 32823853) (lf 32823853))) (node (node (lf 75283) (lf 14182426123294) (lf 75283) (lf 75283)) (node (lf 64320165) (lf 14591109146664) (lf 64320165) (lf 64320165)) (node (lf 14390073069712) (lf 16385212210224) (lf 14390073069712) (lf 14390073069712)) (node (lf 34021427925) (lf 8385310030842916) (lf 34021427925) (lf 34021427925))) (node (node (lf 42022036) (lf 6555170228419600) (lf 42022036) (lf 42022036)) (node (lf 97855) (lf 8952248134058038) (lf 97855) (lf 97855)) (node (lf 47643) (lf 7328125834763272) (lf 47643) (lf 47643)) (node (lf 33356385) (lf 16241447172144) (lf 33356385) (lf 33356385)))) (node (node (node (lf 5509637) (lf 214327) (lf 5509637) (lf 5509637)) (node (lf 14107824649) (lf 12802255254552) (lf 14107824649) (lf 14107824649)) (node (lf 54366919) (lf 15421648453716) (lf 54366919) (lf 54366919)) (node (lf 61196965) (lf 31717382156) (lf 61196965) (lf 61196965))) (node (node (lf 9434636550935556) (lf 211313) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 122535) (lf 8950870523287582) (lf 122535) (lf 122535)) (node (lf 16245767640260) (lf 29974151206) (lf 16245767640260) (lf 16245767640260)) (node (lf 17349177612460) (lf 13075775780878) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 55915157) (lf 26217607212) (lf 55915157) (lf 55915157)) (node (lf 24878343847) (lf 7190829151060012) (lf 24878343847) (lf 24878343847)) (node (lf 32940337861) (lf 29980392508) (lf 32940337861) (lf 32940337861)) (node (lf 31779433) (lf 8316178236731428) (lf 31779433) (lf 31779433))) (node (node (lf 42286737) (lf 11839108831248) (lf 42286737) (lf 42286737)) (node (lf 50691767) (lf 8951011720338490) (lf 50691767) (lf 50691767)) (node (lf 128667) (lf 6907425195051016) (lf 128667) (lf 128667)) (node (lf 31769153) (lf 8390122004863024) (lf 31769153) (lf 31769153)))) (node (node (node (lf 3936775) (lf 204101) (lf 3936775) (lf 3936775)) (node (lf 24874666633) (lf 8880638412233752) (lf 24874666633) (lf 24874666633)) (node (lf 5911824443228325896) (lf 12662662262792) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62770855) (lf 13492657610764) (lf 62770855) (lf 62770855))) (node (node (lf 41754251) (lf 213919) (lf 41754251) (lf 41754251)) (node (lf 17064465) (lf 7893141671663656) (lf 17064465) (lf 17064465)) (node (lf 8389164252630158) (lf 15350793013284) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 29151793) (lf 12116681580580) (lf 29151793) (lf 29151793))) (node (node (lf 48049799) (lf 14044996081728) (lf 48049799) (lf 48049799)) (node (lf 16255315497) (lf 8951009841290284) (lf 16255315497) (lf 16255315497)) (node (lf 111303) (lf 14527778299972) (lf 111303) (lf 111303)) (node (lf 66975467) (lf 8389845516341284) (lf 66975467) (lf 66975467))) (node (node (lf 18979) (lf 13213498376208) (lf 18979) (lf 18979)) (node (lf 98881) (lf 14044574554176) (lf 98881) (lf 98881)) (node (lf 66435789) (lf 7330462296989704) (lf 66435789) (lf 66435789)) (node (lf 212235) (lf 13494536666172) (lf 212235) (lf 212235)))) (node (node (node (lf 5509489161) (lf 221519) (lf 5509489161) (lf 5509489161)) (node (lf 120507) (lf 7259546749259806) (lf 120507) (lf 120507)) (node (lf 7614145052117128) (lf 29974088716) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16042568028328) (lf 31703726092) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 9575653213215756) (lf 19358844432) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 10774259678340642) (lf 7261197358891048) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 21273105) (lf 16795915839526) (lf 21273105) (lf 21273105)) (node (lf 30729779) (lf 31180509244) (lf 30729779) (lf 30729779))) (node (node (lf 6484940155332744) (lf 27700031566) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 8471737907) (lf 7261199237939254) (lf 8471737907) (lf 8471737907)) (node (lf 31765077) (lf 21510494216) (lf 31765077) (lf 31765077)) (node (lf 34022742236) (lf 8175853332626470) (lf 34022742236) (lf 34022742236))) (node (node (lf 10347921624810502) (lf 14587887921168) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 13288408703136) (lf 8954173621598272) (lf 13288408703136) (lf 13288408703136)) (node (lf 15491736383696) (lf 15961199507464) (lf 15491736383696) (lf 15491736383696)) (node (lf 211225) (lf 7331843934292030) (lf 211225) (lf 211225))))) (node (node (node (node (lf 71301) (lf 204071) (lf 71301) (lf 71301)) (node (lf 7661178377) (lf 6767239608948760) (lf 7661178377) (lf 7661178377)) (node (lf 28641168005) (lf 15420574711884) (lf 28641168005) (lf 28641168005)) (node (lf 30724709) (lf 19074653196) (lf 30724709) (lf 30724709))) (node (node (lf 7048439728771716) (lf 220075) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 90791) (lf 8949633572697118) (lf 90791) (lf 90791)) (node (lf 14654151181) (lf 32807643148) (lf 14654151181) (lf 14654151181)) (node (lf 34019333837) (lf 15964430716942) (lf 34019333837) (lf 34019333837))) (node (node (lf 47000211) (lf 17480961031198) (lf 47000211) (lf 47000211)) (node (lf 32797451428) (lf 8952246255009832) (lf 32797451428) (lf 32797451428)) (node (lf 43603) (lf 16246163167282) (lf 43603) (lf 43603)) (node (lf 17350255036628) (lf 6697147352768548) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 57750676) (lf 8947707548285968) (lf 57750676) (lf 57750676)) (node (lf 8740695583) (lf 7050093540704314) (lf 8740695583) (lf 8740695583)) (node (lf 113363) (lf 7328538151626760) (lf 113363) (lf 113363)) (node (lf 33354305) (lf 7331429738380336) (lf 33354305) (lf 33354305)))) (node (node (node (lf 9705989) (lf 220475) (lf 9705989) (lf 9705989)) (node (lf 24874667685) (lf 13214572118040) (lf 24874667685) (lf 24874667685)) (node (lf 54365831) (lf 8954176305952852) (lf 54365831) (lf 54365831)) (node (lf 64342725) (lf 22027454476) (lf 64342725) (lf 64342725))) (node (node (lf 73231) (lf 202101) (lf 73231) (lf 73231)) (node (lf 62750375) (lf 8881051534403614) (lf 62750375) (lf 62750375)) (node (lf 106063) (lf 29980442686) (lf 106063) (lf 106063)) (node (lf 66969323) (lf 16236883769358) (lf 66969323) (lf 66969323))) (node (node (lf 55913093) (lf 15419383005238) (lf 55913093) (lf 55913093)) (node (lf 25683650215) (lf 13217256472620) (lf 25683650215) (lf 25683650215)) (node (lf 7755433910044820) (lf 31193878588) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 31773241) (lf 15964957603876) (lf 31773241) (lf 31773241))) (node (node (lf 30249665183) (lf 7260506942893072) (lf 30249665183) (lf 30249665183)) (node (lf 66945727) (lf 8952248670928954) (lf 66945727) (lf 66945727)) (node (lf 25475661) (lf 8385168833792008) (lf 25475661) (lf 25475661)) (node (lf 199939) (lf 14318368225336) (lf 199939) (lf 199939)))) (node (node (node (lf 39654023) (lf 213321) (lf 39654023) (lf 39654023)) (node (lf 31321318057) (lf 8881050729097240) (lf 31321318057) (lf 31321318057)) (node (lf 31325523653) (lf 15349980363784) (lf 31325523653) (lf 31325523653)) (node (lf 119401) (lf 16378886643724) (lf 119401) (lf 119401))) (node (node (lf 7258857692533894) (lf 10464705392656) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 46488209) (lf 6556822717099048) (lf 46488209) (lf 46488209)) (node (lf 13040393805) (lf 16247770109988) (lf 13040393805) (lf 13040393805)) (node (lf 55913) (lf 12668048011312) (lf 55913) (lf 55913))) (node (node (lf 9855475836790792) (lf 26222850112) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 16257413657) (lf 8951422158153772) (lf 16257413657) (lf 16257413657)) (node (lf 126675) (lf 16246171031632) (lf 126675) (lf 126675)) (node (lf 8954181570909370) (lf 12116923801638) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 13567808037) (lf 7261743893483536) (lf 13567808037) (lf 13567808037)) (node (lf 8740696625) (lf 14182013508672) (lf 8740696625) (lf 8740696625)) (node (lf 49759) (lf 7330599735944200) (lf 49759) (lf 49759)) (node (lf 208141) (lf 14319978842172) (lf 208141) (lf 208141)))) (node (node (node (lf 4758337232222555140) (lf 217429) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8200149541) (lf 8948396622106654) (lf 8200149541) (lf 8200149541)) (node (lf 8177645701662856) (lf 28368203788) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29153899) (lf 15968447265804) (lf 29153899) (lf 29153899))) (node (node (lf 28089589385) (lf 17474107508240) (lf 28089589385) (lf 28089589385)) (node (lf 48064147) (lf 8879678487035944) (lf 48064147) (lf 48064147)) (node (lf 25469457) (lf 14524551819312) (lf 25469457) (lf 25469457)) (node (lf 64874163) (lf 16381584137284) (lf 64874163) (lf 64874163))) (node (node (lf 7612490269927560) (lf 30115950688) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 50165427) (lf 8950049110786102) (lf 50165427) (lf 50165427)) (node (lf 25473561) (lf 18269345800) (lf 25473561) (lf 25473561)) (node (lf 33355327) (lf 8388196517322790) (lf 33355327) (lf 33355327))) (node (node (lf 10351222038742022) (lf 8881874289082384) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 25952346272) (lf 8950876160432200) (lf 25952346272) (lf 25952346272)) (node (lf 15491735330976) (lf 7331424369671176) (lf 15491735330976) (lf 15491735330976)) (node (lf 220441) (lf 8388199738548286) (lf 220441) (lf 220441))))) (node (node (node (node (lf 75399) (lf 216361) (lf 75399) (lf 75399)) (node (lf 6587435529) (lf 8878301950007320) (lf 6587435529) (lf 6587435529)) (node (lf 8036082504795268) (lf 14596209420366) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28625477) (lf 12114504722444) (lf 28625477) (lf 28625477))) (node (node (lf 40705675) (lf 209251) (lf 40705675) (lf 40705675)) (node (lf 50160295) (lf 7894514719031326) (lf 50160295) (lf 50160295)) (node (lf 5984586550283110412) (lf 15349176627214) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 34019330733) (lf 8314800894396430) (lf 34019330733) (lf 34019330733))) (node (node (lf 76309) (lf 17343524698152) (lf 76309) (lf 76309)) (node (lf 93751) (lf 6767929488075820) (lf 93751) (lf 93751)) (node (lf 124627) (lf 14526164535352) (lf 124627) (lf 124627)) (node (lf 33353271) (lf 8315628480913444) (lf 33353271) (lf 33353271))) (node (node (lf 10069198377858070) (lf 7259544870211600) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17062196791) (lf 7894518477127738) (lf 17062196791) (lf 17062196791)) (node (lf 114379) (lf 13078211099656) (lf 114379) (lf 114379)) (node (lf 64121) (lf 8176266991667248) (lf 64121) (lf 64121)))) (node (node (node (lf 18106885) (lf 203071) (lf 18106885) (lf 18106885)) (node (lf 23800925833) (lf 13764327936024) (lf 23800925833) (lf 23800925833)) (node (lf 14112034373) (lf 17488603052152) (lf 14112034373) (lf 14112034373)) (node (lf 27577895) (lf 15964957591564) (lf 27577895) (lf 27577895))) (node (node (lf 9501844199707654) (lf 211321) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 90673) (lf 8952244912832542) (lf 90673) (lf 90673)) (node (lf 6020121941324106766) (lf 15346766466084) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66969295) (lf 8386956345506830) (lf 66969295) (lf 66969295))) (node (node (lf 8138259) (lf 14044994508858) (lf 8138259) (lf 8138259)) (node (lf 8668024526163094) (lf 8880228779724844) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 45639) (lf 32002333756) (lf 45639) (lf 45639)) (node (lf 33355323) (lf 7331428127767588) (lf 33355323) (lf 33355323))) (node (node (lf 50676369) (lf 6768200607888400) (lf 50676369) (lf 50676369)) (node (lf 50165407) (lf 7191381591232576) (lf 50165407) (lf 50165407)) (node (lf 32815693) (lf 7329775102217224) (lf 32815693) (lf 32815693)) (node (lf 205711) (lf 16792278825016) (lf 205711) (lf 205711)))) (node (node (node (lf 43851399) (lf 211277) (lf 43851399) (lf 43851399)) (node (lf 8175442375036068) (lf 8952244107526168) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 31327621829) (lf 15972884860936) (lf 31327621829) (lf 31327621829)) (node (lf 27562537) (lf 14318368223244) (lf 27562537) (lf 27562537))) (node (node (lf 10876100109) (lf 12526289710096) (lf 10876100109) (lf 10876100109)) (node (lf 25950509737) (lf 8949360036965416) (lf 25950509737) (lf 25950509737)) (node (lf 10892382737) (lf 15348109172774) (lf 10892382737) (lf 10892382737)) (node (lf 55857) (lf 16241460828208) (lf 55857) (lf 55857))) (node (node (lf 9857679021583368) (lf 14595423774792) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 48590505) (lf 17340426154028) (lf 48590505) (lf 48590505)) (node (lf 114327) (lf 16248993536104) (lf 114327) (lf 114327)) (node (lf 32823869) (lf 12666679619622) (lf 32823869) (lf 32823869))) (node (node (lf 10280713976038404) (lf 8950593766330384) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17070649) (lf 14594330372160) (lf 17070649) (lf 17070649)) (node (lf 115423) (lf 6908799584595976) (lf 115423) (lf 115423)) (node (lf 213265) (lf 15970863194172) (lf 213265) (lf 213265)))) (node (node (node (lf 27022135943) (lf 214359) (lf 27022135943) (lf 27022135943)) (node (lf 14645748269) (lf 8948671500015646) (lf 14645748269) (lf 14645748269)) (node (lf 61709003) (lf 28369779724) (lf 61709003) (lf 61709003)) (node (lf 121579) (lf 16244131530764) (lf 121579) (lf 121579))) (node (node (lf 28093784713) (lf 13426107645976) (lf 28093784713) (lf 28093784713)) (node (lf 16655125669522) (lf 8950596987555880) (lf 16655125669522) (lf 16655125669522)) (node (lf 30253883081) (lf 14525357128752) (lf 30253883081) (lf 30253883081)) (node (lf 16271074901) (lf 16386415975528) (lf 16271074901) (lf 16271074901))) (node (node (lf 79507) (lf 34124394531) (lf 79507) (lf 79507)) (node (lf 17205419664538) (lf 14043232376886) (lf 17205419664538) (lf 17205419664538)) (node (lf 59093717) (lf 15961199482888) (lf 59093717) (lf 59093717)) (node (lf 34290392767) (lf 12668021796912) (lf 34290392767) (lf 34290392767))) (node (node (lf 48057991) (lf 8954167179147280) (lf 48057991) (lf 48057991)) (node (lf 101059) (lf 14595404113992) (lf 101059) (lf 101059)) (node (lf 118501) (lf 8176261622958088) (lf 118501) (lf 118501)) (node (lf 217375) (lf 8319482677219408) (lf 217375) (lf 217375))))) (node (node (node (node (lf 99987) (lf 203057) (lf 99987) (lf 99987)) (node (lf 14103628297) (lf 12527377345560) (lf 14103628297) (lf 14103628297)) (node (lf 20746823) (lf 8952251355283534) (lf 20746823) (lf 20746823)) (node (lf 26511909) (lf 23664287756) (lf 26511909) (lf 26511909))) (node (node (lf 10339228171) (lf 209257) (lf 10339228171) (lf 10339228171)) (node (lf 62750385) (lf 13765133242398) (lf 62750385) (lf 62750385)) (node (lf 31867642573) (lf 16246153730062) (lf 31867642573) (lf 31867642573)) (node (lf 17349179197612) (lf 12113702576142) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 18977855382532) (lf 14044990838828) (lf 18977855382532) (lf 18977855382532)) (node (lf 8470160935) (lf 6768204365984812) (lf 8470160935) (lf 8470160935)) (node (lf 6128983214411523140) (lf 16385214307384) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973367) (lf 12666411184164) (lf 66973367) (lf 66973367))) (node (node (lf 7821947101064334) (lf 6415394811697168) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 25954186935) (lf 13768891338810) (lf 25954186935) (lf 25954186935)) (node (lf 128723) (lf 5851894024521736) (lf 128723) (lf 128723)) (node (lf 64065) (lf 8388197859500080) (lf 64065) (lf 64065)))) (node (node (node (lf 43330181) (lf 222127) (lf 43330181) (lf 43330181)) (node (lf 31317118601) (lf 14039205845016) (lf 31317118601) (lf 31317118601)) (node (lf 10890807817) (lf 15346490689544) (lf 10890807817) (lf 10890807817)) (node (lf 64869095) (lf 14315952294924) (lf 64869095) (lf 64869095))) (node (node (lf 38084231) (lf 221561) (lf 38084231) (lf 38084231)) (node (lf 17064493) (lf 6556135522326568) (lf 17064493) (lf 17064493)) (node (lf 32132931215) (lf 28362962980) (lf 32132931215) (lf 32132931215)) (node (lf 29153873) (lf 12114507882516) (lf 29153873) (lf 29153873))) (node (node (lf 41758355) (lf 26221277242) (lf 41758355) (lf 41758355)) (node (lf 8739122729) (lf 8880503657633836) (lf 8739122729) (lf 8739122729)) (node (lf 36375) (lf 15972899016766) (lf 36375) (lf 36375)) (node (lf 66451187) (lf 8177090014781476) (lf 66451187) (lf 66451187))) (node (node (lf 30241272465) (lf 7050087903559696) (lf 30241272465) (lf 30241272465)) (node (lf 66944695) (lf 8950600208781376) (lf 66944695) (lf 66944695)) (node (lf 115421) (lf 6486037360566280) (lf 115421) (lf 115421)) (node (lf 209815) (lf 8386961982651448) (lf 209815) (lf 209815)))) (node (node (node (lf 70153) (lf 210255) (lf 70153) (lf 70153)) (node (lf 95917) (lf 6415121812836382) (lf 95917) (lf 95917)) (node (lf 31325522569) (lf 58540044) (lf 31325522569) (lf 31325522569)) (node (lf 31332864681) (lf 25517651980) (lf 31332864681) (lf 31332864681))) (node (node (lf 6581131785) (lf 13426105548816) (lf 6581131785) (lf 6581131785)) (node (lf 91699) (lf 7894103744345128) (lf 91699) (lf 91699)) (node (lf 21273161) (lf 15349988228134) (lf 21273161) (lf 21273161)) (node (lf 27566641) (lf 15967656661048) (lf 27566641) (lf 27566641))) (node (node (lf 21649238665) (lf 17344739735628) (lf 21649238665) (lf 21649238665)) (node (lf 50688665) (lf 7894105623393334) (lf 50688665) (lf 50688665)) (node (lf 8670640303869078) (lf 16386969361516) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34021432029) (lf 14315952306214) (lf 34021432029) (lf 34021432029))) (node (node (lf 44386949) (lf 8880499899537424) (lf 44386949) (lf 44386949)) (node (lf 25954185905) (lf 8881880731533376) (lf 25954185905) (lf 25954185905)) (node (lf 115297) (lf 8386543223336968) (lf 115297) (lf 115297)) (node (lf 198933) (lf 16386402865212) (lf 198933) (lf 198933)))) (node (node (node (lf 22722978441) (lf 212315) (lf 22722978441) (lf 22722978441)) (node (lf 14641547789) (lf 7893827524258846) (lf 14641547789) (lf 14641547789)) (node (lf 105037) (lf 28374507532) (lf 105037) (lf 105037)) (node (lf 128747) (lf 16795500060684) (lf 128747) (lf 128747))) (node (node (lf 14315164081288) (lf 13422887981086) (lf 14315164081288) (lf 14315164081288)) (node (lf 47008405) (lf 7895478133890088) (lf 47008405) (lf 47008405)) (node (lf 28105347729) (lf 15971284734000) (lf 28105347729) (lf 28105347729)) (node (lf 13097123769010260) (lf 11429460593700) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 41760395) (lf 6765864145661968) (lf 41760395) (lf 41760395)) (node (lf 21723960603692) (lf 8951011183467574) (lf 21723960603692) (lf 21723960603692)) (node (lf 59093657) (lf 6202225919532040) (lf 59093657) (lf 59093657)) (node (lf 17556546632894) (lf 8316179847344176) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 86569) (lf 10878109891608) (lf 86569) (lf 86569)) (node (lf 11428729413) (lf 17481623728200) (lf 11428729413) (lf 11428729413)) (node (lf 120551) (lf 8388192490790920) (lf 120551) (lf 120551)) (node (lf 199973) (lf 8601235755161704) (lf 199973) (lf 199973)))))) (node (node (node (node (node (lf 9735) (lf 197927) (lf 9735) (lf 9735)) (node (lf 7663276583) (lf 11565304664088) (lf 7663276583) (lf 7663276583)) (node (lf 28642218693) (lf 14595940984908) (lf 28642218693) (lf 28642218693)) (node (lf 124611) (lf 21512068108) (lf 124611) (lf 124611))) (node (node (lf 7048438653193348) (lf 213345) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 62216869) (lf 7894102402167838) (lf 62216869) (lf 62216869)) (node (lf 14651005453) (lf 31733897228) (lf 14651005453) (lf 14651005453)) (node (lf 28613165) (lf 12116139991054) (lf 28613165) (lf 28613165))) (node (node (lf 13380115) (lf 15419376713758) (lf 13380115) (lf 13380115)) (node (lf 64320149) (lf 8951421621282856) (lf 64320149) (lf 64320149)) (node (lf 15421268400272) (lf 16795918460976) (lf 15421268400272) (lf 15421268400272)) (node (lf 66448101) (lf 6274934884556836) (lf 66448101) (lf 66448101))) (node (node (lf 29569922196) (lf 6766276462525456) (lf 29569922196) (lf 29569922196)) (node (lf 8740697655) (lf 17341768331318) (lf 8740697655) (lf 8740697655)) (node (lf 38427) (lf 8172550771186696) (lf 38427) (lf 38427)) (node (lf 33356353) (lf 16378886649904) (lf 33356353) (lf 33356353)))) (node (node (node (lf 9703941) (lf 198969) (lf 9703941) (lf 9703941)) (node (lf 5335924437551695880) (lf 7050088977301528) (lf 5335924437551695880) (lf 5335924437551695880)) (node (lf 60658375) (lf 8881883415887956) (lf 60658375) (lf 60658375)) (node (lf 64346853) (lf 11429454825484) (lf 64346853) (lf 64346853))) (node (node (lf 9434640309819914) (lf 218023) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 97935) (lf 8880639217540126) (lf 97935) (lf 97935)) (node (lf 16247379040970) (lf 29976772656) (lf 16247379040970) (lf 16247379040970)) (node (lf 122479) (lf 13488094214158) (lf 122479) (lf 122479))) (node (node (lf 76421) (lf 17343525746732) (lf 76421) (lf 76421)) (node (lf 24878343831) (lf 7261197895761964) (lf 24878343831) (lf 24878343831)) (node (lf 29181184661) (lf 28371355708) (lf 29181184661) (lf 29181184661)) (node (lf 31779385) (lf 8597653215539236) (lf 31779385) (lf 31779385))) (node (node (lf 50676383) (lf 8878300876265488) (lf 50676383) (lf 50676383)) (node (lf 25954184863) (lf 14593525065786) (lf 25954184863) (lf 25954184863)) (node (lf 8811378329097370) (lf 7329637663262728) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 49729) (lf 8601228238968880) (lf 49729) (lf 49729)))) (node (node (node (lf 10228231) (lf 206149) (lf 10228231) (lf 10228231)) (node (lf 31321313957) (lf 8951007156935704) (lf 31321313957) (lf 31321313957)) (node (lf 5912387943877872648) (lf 15349175054344) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64868007) (lf 14317294477324) (lf 64868007) (lf 64868007))) (node (node (lf 54337163) (lf 211867) (lf 54337163) (lf 54337163)) (node (lf 10700453749739536) (lf 11842330056744) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 8389164117101710) (lf 14527769911332) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 56913) (lf 22053681188) (lf 56913) (lf 56913))) (node (node (lf 6414433838244998) (lf 14182435036224) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16255315481) (lf 7895890987624492) (lf 16255315481) (lf 16255315481)) (node (lf 126681) (lf 15971289976900) (lf 126681) (lf 126681)) (node (lf 66975419) (lf 8600951750447140) (lf 66975419) (lf 66975419))) (node (node (lf 20003) (lf 8879675265810448) (lf 20003) (lf 20003)) (node (lf 8740698681) (lf 8880506341988416) (lf 8740698681) (lf 8740698681)) (node (lf 113357) (lf 8174887233413128) (lf 113357) (lf 113357)) (node (lf 199949) (lf 14319173532732) (lf 199949) (lf 199949)))) (node (node (node (lf 9804456457) (lf 211285) (lf 9804456457) (lf 9804456457)) (node (lf 120459) (lf 7892865451577374) (lf 120459) (lf 120459)) (node (lf 8177095005538440) (lf 28366102540) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31333126312) (lf 31972685836) (lf 31333126312) (lf 31333126312))) (node (node (lf 9575653213215752) (lf 26210267152) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 10774259140674578) (lf 7472303592996904) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 25469513) (lf 16797526452262) (lf 25469513) (lf 25469513)) (node (lf 64875251) (lf 31717382204) (lf 64875251) (lf 64875251))) (node (node (lf 7612490269928596) (lf 17345008171086) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 16525326907) (lf 7894517940256822) (lf 16525326907) (lf 16525326907)) (node (lf 23374361) (lf 11288257239048) (lf 23374361) (lf 23374361)) (node (lf 17419646130396) (lf 8176265649489958) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 10351222039006754) (lf 8881049655355408) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 25953923248) (lf 7262026287585352) (lf 25953923248) (lf 25953923248)) (node (lf 7931769028452512) (lf 16236078462984) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 213273) (lf 8176268870715454) (lf 213273) (lf 213273))))) (node (node (node (node (lf 75397) (lf 207143) (lf 75397) (lf 75397)) (node (lf 14107824679) (lf 7470927055968280) (lf 14107824679) (lf 14107824679)) (node (lf 30791801541) (lf 17344721121356) (lf 30791801541) (lf 30791801541)) (node (lf 27576901) (lf 13075775757324) (lf 27576901) (lf 27576901))) (node (node (lf 71179) (lf 221537) (lf 71179) (lf 71179)) (node (lf 97969) (lf 7050089782607902) (lf 97969) (lf 97969)) (node (lf 5984586550283113540) (lf 29972569102) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34019333805) (lf 6203738553337870) (lf 34019333805) (lf 34019333805))) (node (node (lf 47001235) (lf 13770111881256) (lf 47001235) (lf 47001235)) (node (lf 32797451412) (lf 17339889283112) (lf 32797451412) (lf 32797451412)) (node (lf 42563) (lf 28368205880) (lf 42563) (lf 42563)) (node (lf 126583) (lf 6908253586874404) (lf 126583) (lf 126583))) (node (node (lf 57753748) (lf 6063276210278416) (lf 57753748) (lf 57753748)) (node (lf 17062723127) (lf 7190831030108218) (lf 17062723127) (lf 17062723127)) (node (lf 113355) (lf 12116138418184) (lf 113355) (lf 113355)) (node (lf 65121) (lf 8175854674803760) (lf 65121) (lf 65121)))) (node (node (node (lf 18094597) (lf 198973) (lf 18094597) (lf 18094597)) (node (lf 22726658697) (lf 8879676339552280) (lf 22726658697) (lf 22726658697)) (node (lf 60657287) (lf 17347405475936) (lf 60657287) (lf 60657287)) (node (lf 64342693) (lf 13078728558604) (lf 64342693) (lf 64342693))) (node (node (lf 4165213707) (lf 205173) (lf 4165213707) (lf 4165213707)) (node (lf 62738063) (lf 8951420279105566) (lf 62738063) (lf 62738063)) (node (lf 10892383815) (lf 31197053032) (lf 10892383815) (lf 10892383815)) (node (lf 34288291535) (lf 16374323247118) (lf 34288291535) (lf 34288291535))) (node (node (lf 77335) (lf 26220228662) (lf 77335) (lf 77335)) (node (lf 6697699689188502) (lf 8879679023906860) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 8600134121530516) (lf 31197024316) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6777679273082794040) (lf 16239836559396) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 42283665) (lf 7893825645210640) (lf 42283665) (lf 42283665)) (node (lf 34276212383) (lf 17342305202234) (lf 34276212383) (lf 34276212383)) (node (lf 32817757) (lf 6203875186985992) (lf 32817757) (lf 32817757)) (node (lf 201607) (lf 15967641958456) (lf 201607) (lf 201607)))) (node (node (node (lf 43848327) (lf 214345) (lf 43848327) (lf 43848327)) (node (lf 31319216777) (lf 8951419473799192) (lf 31319216777) (lf 31319216777)) (node (lf 27030030985) (lf 14526151952392) (lf 27030030985) (lf 27030030985)) (node (lf 27576905) (lf 16791205077004) (lf 27576905) (lf 27576905))) (node (node (lf 74257) (lf 13420736819216) (lf 74257) (lf 74257)) (node (lf 50684585) (lf 6767928951204904) (lf 50684585) (lf 50684585)) (node (lf 21274189) (lf 16385209064484) (lf 21274189) (lf 21274189)) (node (lf 28627537) (lf 23664293936) (lf 28627537) (lf 28627537))) (node (node (lf 9857674860046344) (lf 17343530989632) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16255308313) (lf 15416279744556) (lf 16255308313) (lf 16255308313)) (node (lf 108183) (lf 16247781644368) (lf 108183) (lf 108183)) (node (lf 129661) (lf 7330466323521574) (lf 129661) (lf 129661))) (node (node (lf 10276865685341188) (lf 7895062595801104) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 17071673) (lf 8880643780942912) (lf 17071673) (lf 17071673)) (node (lf 48719) (lf 8175024672367624) (lf 48719) (lf 48719)) (node (lf 200975) (lf 15969252575292) (lf 200975) (lf 200975)))) (node (node (node (lf 4758337233296296964) (lf 218453) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 6588484109) (lf 6767240414255134) (lf 6588484109) (lf 6588484109)) (node (lf 104011) (lf 29978816524) (lf 104011) (lf 104011)) (node (lf 62773995) (lf 16243326221324) (lf 62773995) (lf 62773995))) (node (node (lf 28093784719) (lf 13421544225816) (lf 28093784719) (lf 28093784719)) (node (lf 63794867) (lf 8950047231737896) (lf 63794867) (lf 63794867)) (node (lf 28105874121) (lf 15349185540144) (lf 28105874121) (lf 28105874121)) (node (lf 65922739) (lf 16245755795536) (lf 65922739) (lf 65922739))) (node (node (lf 79387) (lf 17347424090208) (lf 79387) (lf 79387)) (node (lf 50165403) (lf 7191380249055286) (lf 50165403) (lf 50165403)) (node (lf 31765065) (lf 13074970449928) (lf 31765065) (lf 31765065)) (node (lf 33349183) (lf 8319477040074790) (lf 33349183) (lf 33349183))) (node (node (lf 48059047) (lf 8952243033784336) (lf 48059047) (lf 48059047)) (node (lf 99907) (lf 7895482428857416) (lf 99907) (lf 99907)) (node (lf 52837) (lf 8175849306094600) (lf 52837) (lf 52837)) (node (lf 210207) (lf 8319480261300286) (lf 210207) (lf 210207))))) (node (node (node (node (lf 99975) (lf 219437) (lf 99975) (lf 99975)) (node (lf 14105727525) (lf 8948670694709272) (lf 14105727525) (lf 14105727525)) (node (lf 8036632260609156) (lf 8881057976854606) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28625445) (lf 19879962636) (lf 28625445) (lf 28625445))) (node (node (lf 73355) (lf 201065) (lf 73355) (lf 73355)) (node (lf 46485135) (lf 13215377424414) (lf 46485135) (lf 46485135)) (node (lf 31864494795) (lf 28357195790) (lf 31864494795) (lf 31864494795)) (node (lf 31869737645) (lf 11426507803662) (lf 31869737645) (lf 31869737645))) (node (node (lf 11415071251) (lf 17480963652648) (lf 11415071251) (lf 11415071251)) (node (lf 8470687283) (lf 12530061700140) (lf 8470687283) (lf 8470687283)) (node (lf 108179) (lf 15972897443896) (lf 108179) (lf 108179)) (node (lf 66973427) (lf 8385997225615396) (lf 66973427) (lf 66973427))) (node (node (lf 10069198377858062) (lf 11564230922256) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17062196767) (lf 13219135520826) (lf 17062196767) (lf 17062196767)) (node (lf 128735) (lf 13490527963144) (lf 128735) (lf 128735)) (node (lf 32830049) (lf 8317004481071152) (lf 32830049) (lf 32830049)))) (node (node (node (lf 39129733) (lf 209815) (lf 39129733) (lf 39129733)) (node (lf 31319216807) (lf 8880226095370264) (lf 31319216807) (lf 31319216807)) (node (lf 9816541705) (lf 29976733232) (lf 9816541705) (lf 9816541705)) (node (lf 29150759) (lf 16239836547084) (lf 29150759) (lf 29150759))) (node (node (lf 9505142734590982) (lf 213369) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 8737020457) (lf 17338547105822) (lf 8737020457) (lf 8737020457)) (node (lf 6020685853485732878) (lf 14523474927652) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17486886587598) (lf 8177087061991438) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 14433815) (lf 14182433463354) (lf 14433815) (lf 14433815)) (node (lf 8668436978551958) (lf 8950597524426796) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 45591) (lf 32804497468) (lf 45591) (lf 45591)) (node (lf 32302651) (lf 8175853064191012) (lf 32302651) (lf 32302651))) (node (node (lf 59064977) (lf 7894100523119632) (lf 59064977) (lf 59064977)) (node (lf 66944699) (lf 7261750335934528) (lf 66944699) (lf 66944699)) (node (lf 59095765) (lf 8174200038640648) (lf 59095765) (lf 59095765)) (node (lf 206083) (lf 7331430812122168) (lf 206083) (lf 206083)))) (node (node (node (lf 52240007) (lf 212301) (lf 52240007) (lf 52240007)) (node (lf 8174891678910600) (lf 17337741799448) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 28104297097) (lf 16247762769928) (lf 28104297097) (lf 28104297097)) (node (lf 16267907625) (lf 15967641956364) (lf 16267907625) (lf 16267907625))) (node (node (lf 6581132809) (lf 12801167619088) (lf 6581132809) (lf 6581132809)) (node (lf 25950509713) (lf 6768203829113896) (lf 25950509713) (lf 25950509713)) (node (lf 25469519) (lf 15349182918694) (lf 25469519) (lf 25469519)) (node (lf 28615217) (lf 24738035768) (lf 28615217) (lf 28615217))) (node (node (lf 9857679021582344) (lf 26894725192) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 48590489) (lf 17477865631788) (lf 48590489) (lf 48590489)) (node (lf 126663) (lf 16798746208360) (lf 126663) (lf 126663)) (node (lf 16807942717) (lf 8175441015762982) (lf 16807942717) (lf 16807942717))) (node (node (lf 10280714512909316) (lf 7262018771392528) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17070641) (lf 8881056097806400) (lf 17070641) (lf 17070641)) (node (lf 114383) (lf 7331012052807688) (lf 114383) (lf 114383)) (node (lf 215313) (lf 16245742149692) (lf 215313) (lf 215313)))) (node (node (node (lf 22720877189) (lf 217431) (lf 22720877189) (lf 22720877189)) (node (lf 14642600461) (lf 6556821374921758) (lf 14642600461) (lf 14642600461)) (node (lf 53843595) (lf 29980392460) (lf 53843595) (lf 53843595)) (node (lf 65920747) (lf 15970863194124) (lf 65920747) (lf 65920747))) (node (node (lf 28097979017) (lf 14182424550424) (lf 28097979017) (lf 28097979017)) (node (lf 48588453) (lf 14041353328680) (lf 48588453) (lf 48588453)) (node (lf 28105872017) (lf 15349990849584) (lf 28105872017) (lf 28105872017)) (node (lf 16808995413) (lf 16798732839016) (lf 16808995413) (lf 16808995413))) (node (node (lf 79499) (lf 34124394563) (lf 79499) (lf 79499)) (node (lf 8740173357) (lf 8880504999811126) (lf 8740173357) (lf 8740173357)) (node (lf 56994505) (lf 16236078438408) (lf 56994505) (lf 56994505)) (node (lf 17557085609182) (lf 6697698719199280) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 60649127) (lf 5921852599843864) (lf 60649127) (lf 60649127)) (node (lf 102083) (lf 8951425916250184) (lf 102083) (lf 102083)) (node (lf 120549) (lf 8316999112361992) (lf 120549) (lf 120549)) (node (lf 218399) (lf 8389851421921360) (lf 218399) (lf 218399))))) (node (node (node (node (lf 13351210519684) (lf 197939) (lf 13351210519684) (lf 13351210519684)) (node (lf 7663276553) (lf 8878989144779800) (lf 7663276553) (lf 7663276553)) (node (lf 27038279) (lf 17344989556814) (lf 27038279) (lf 27038279)) (node (lf 62247653) (lf 24738033676) (lf 62247653) (lf 62247653))) (node (node (lf 10339228165) (lf 203117) (lf 10339228165) (lf 10339228165)) (node (lf 62743183) (lf 8950595645378590) (lf 62743183) (lf 62743183)) (node (lf 31867640517) (lf 16385203297294) (lf 31867640517) (lf 31867640517)) (node (lf 16317982808236) (lf 6697144399978510) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 76435) (lf 15419380383788) (lf 76435) (lf 76435)) (node (lf 5588619561984091158) (lf 12804939609132) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6128138514200037396) (lf 16795920558136) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64868023) (lf 6908803342692388) (lf 64868023) (lf 64868023))) (node (node (lf 7824008820896918) (lf 6767238535206928) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 50691771) (lf 8950599403475002) (lf 50691771) (lf 50691771)) (node (lf 108187) (lf 6203737748031496) (lf 108187) (lf 108187)) (node (lf 32817729) (lf 8599304093605936) (lf 32817729) (lf 32817729)))) (node (node (node (lf 51718789) (lf 198981) (lf 51718789) (lf 51718789)) (node (lf 24876765861) (lf 8880500973279256) (lf 24876765861) (lf 24876765861)) (node (lf 14112033289) (lf 15346759126024) (lf 14112033289) (lf 14112033289)) (node (lf 61198023) (lf 12668020744204) (lf 61198023) (lf 61198023))) (node (node (lf 27821153927) (lf 199555) (lf 27821153927) (lf 27821153927)) (node (lf 12868113) (lf 6767241756432424) (lf 12868113) (lf 12868113)) (node (lf 8389164252632262) (lf 29973575716) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29153841) (lf 8315626333429780) (lf 29153841) (lf 29153841))) (node (node (lf 48049811) (lf 17343529416762) (lf 48049811) (lf 48049811)) (node (lf 8739122713) (lf 8950872402335788) (lf 8739122713) (lf 8739122713)) (node (lf 6165082517612825622) (lf 16246166313022) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66451179) (lf 8317827504185380) (lf 66451179) (lf 66451179))) (node (node (lf 30249665177) (lf 7190825392963600) (lf 30249665177) (lf 30249665177)) (node (lf 34275683999) (lf 7262025213843520) (lf 34275683999) (lf 34275683999)) (node (lf 58043085) (lf 12112897269768) (lf 58043085) (lf 58043085)) (node (lf 222127) (lf 8176268065409080) (lf 222127) (lf 222127)))) (node (node (node (lf 3359904263) (lf 213327) (lf 3359904263) (lf 3359904263)) (node (lf 88715) (lf 6555859302240286) (lf 88715) (lf 88715)) (node (lf 31329723081) (lf 28362950668) (lf 31329723081) (lf 31329723081)) (node (lf 31333140680) (lf 26324531212) (lf 31333140680) (lf 31333140680))) (node (node (lf 10876099081) (lf 13763241608720) (lf 10876099081) (lf 10876099081)) (node (lf 7933290003) (lf 8949634914874408) (lf 7933290003) (lf 7933290003)) (node (lf 10891858449) (lf 15972892725286) (lf 10891858449) (lf 10891858449)) (node (lf 41521) (lf 16242534570040) (lf 41521) (lf 41521))) (node (node (lf 24870464137) (lf 17482178690124) (lf 24870464137) (lf 24870464137)) (node (lf 48583321) (lf 12806281786422) (lf 48583321) (lf 48583321)) (node (lf 111193) (lf 16799283079276) (lf 111193) (lf 111193)) (node (lf 17419646130396) (lf 15965226039334) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 60117669) (lf 8950868644239376) (lf 60117669) (lf 60117669)) (node (lf 25954185889) (lf 8952249476235328) (lf 25954185889) (lf 25954185889)) (node (lf 12391577405141072) (lf 8597649457442824) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 202005) (lf 16798721298492) (lf 202005) (lf 202005)))) (node (node (node (lf 27022140041) (lf 215387) (lf 27022140041) (lf 27022140041)) (node (lf 14645746189) (lf 12528182651934) (lf 14645746189) (lf 14645746189)) (node (lf 10354461197) (lf 29985120268) (lf 10354461197) (lf 10354461197)) (node (lf 120523) (lf 16248963387404) (lf 120523) (lf 120523))) (node (node (lf 14317311564936) (lf 13425303909406) (lf 14317311564936) (lf 14317311564936)) (node (lf 64317093) (lf 14178792283176) (lf 64317093) (lf 64317093)) (node (lf 30253882001) (lf 15972895346736) (lf 30253882001) (lf 30253882001)) (node (lf 34021435093) (lf 7329778860313636) (lf 34021435093) (lf 34021435093))) (node (node (lf 49102491) (lf 10464719286288) (lf 49102491) (lf 49102491)) (node (lf 11126791401141292) (lf 14592988194870) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 56988313) (lf 6483700898339848) (lf 56988313) (lf 56988313)) (node (lf 8989227831901374) (lf 13492657616944) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 6587436581) (lf 8877339877325848) (lf 6587436581) (lf 6587436581)) (node (lf 13578312261) (lf 8954174695340104) (lf 13578312261) (lf 13578312261)) (node (lf 124647) (lf 8599298724896776) (lf 124647) (lf 124647)) (node (lf 202021) (lf 8601373194116200) (lf 202021) (lf 202021)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe386321724f5f55e80926f6a0a20f4445b3d78cf61164f5f18b848e6fc80666e285d33629bf9116dbc617485ee6e686ca6f686066c6820e18b83b21b1848e6fc845a6da8c6a0e3a0a60fe80666e284d282a854e04790126c281fe6b98f5e02481a646980563d6cf5a00445d31749161410cc5634e45d3410862e1169b6a0e3860a1819bfe6c68dca08385d1410c62e0fe845a6da848e6fc8c6a4108f5e404a0ab0e383ce0f4863a0249bda1539b09829c06637ecdfa6e260a331b85526fe557b0e386360f383ca31b80926fe85566c2515b1509b69455d156460912d3dcc93e24c8b4d18bc0666e2862e37edae61399bc518bdbc618b9bfe37e915a01080826f9807a6c68ea628d8c326eb957a3dc820e458557b372916317b9b993dfcf7e3f6515b0199b8a4568daa6fd4f7337d823a3dc9161456cc563b4c50e0f14ec33b08b223b44dfb18b9bfe55e8dfa30c9be6450c50e8234dfb6f1862e6ff8ea655e8dfa14391413d9c7ea20c4dfb0199b8a6f187a618b9bfe020807a6f99b1a28d87064188f664568e4e37e557b55e83c26fd80666e28da28019bf27ffcc76330508b4229673451915d55edbc618b9bfe82391426f9807a6c68a3659c53473d990621c151430199b8a0f18c4a3159bf23689bf518bdbc6019862e1439ffd1cdd18240d462f31780666e2a08e0f1861218285fe00680426c69bae6e687a618b9ae66f980666e286c61b284d26f68cea1539bf6252934518bc39208386fa41790623d58f6640f8fbe1cd823618b86866f6957a1cf957d3decf7a450609345f900d4d1c9164d15fff6fd8daa6e251330f480926c2512b3d9901541fcbe63de912941acce2414cce62d34fbb403917e40c406714680666f1473708385c5019c51e6f680666ff87361b285fe6e647371419b6a1479bda3ee9bae1e386360e385261489bfa6c28c6e02483da4058f6641a8ede1cd45cf0bc86e9019db6a17380653dac7ea0208c6220a480b1fa8082318882d173c5063ee9bae18da0910f5ccea13440676da83d66c685063ee9bae01983fa1219bf23068e5231a85ce28c8a366f987ea0208c6220b886632c91323da90567ff86a1173db6a01984866fc85063ee9bae3948c1a0fe9bc67ff86a24148f5e4558ea637e40670f59b1a1418fba6eba08e6f987e230c806628d85ce6fc8e528288dfa3a7a0a64038f5641f880a23e8d063509bf5829dbae1078c6a3f1c38e0f34f733dc8fc5828c41e31a838e4548f5640383cd173c3d66c685068239be628d80663ee8c4a1739ae559cdae66f998a26fd894a24584fe59c8b8629845cf6f18c321f89bae7ff8ea63938dfa456915e3d98f6a418908a1c1880a13f88fa6fd8cea34f43d7141807a1739bf631583c612185fa1849bf26f19b9a6ff8c1a3a983d5561d18241043d737283921418fba0f59bad173dae601e85063ee9bae17e86126f19b9a6ff84fe3ab83923728c26561a08e0f5c3fa11584866da9bf218c8e5237c91523d5900e40f83d600385cd561dbfe34085063ee9bae6f9894a24595860f184866fc8e5259d55871418fba6eb8c4a0ef9bf2561841e255c51a6da494b2558b1e252609f81183193e5d1063e5609b2bba0972e18a5d421cf9245990853eec47e8239be6826804201e9b1a17b860a6e69bfe6f183920838dca28d823a8258fb9826c47e8239be60f1860617b860a3058c566c69b9a6ff9bc66fd820e28d83923728eae37d9152825cf5640f85d21b2a0931479bd9823c08231883c5822d1663ff608733f813613453476b9856a6c281fe0699345352cb6e2ba8bcd350cd422fb8d49820cfa681fd18e3f7600329f8fe645d90e97e3cf2a5dd539b4e689d626ea07d4e6df8e81f899e4e65f8f27289b65f354071a586821a6940550cc68a1a794317dbdf8e7db87967d65f8f1e787aa7e35fff6f187aa6eb5ffb7ffa00235d9ff97e1ce4a3939f857ffe0027ff607f4eb89a64e5607b0238c6a0f460775638caa59960033668d82800607312c84a63128cbd81bc1362d3606b3748c4238660672ea8bc63bb8b4225f4cd333494c63299539428d14e42860632ea8af62808bcd334ccaa32894d1333ccd22fa8ccd817cbaa2888aea2ae605b10583fe6d460572ea89e223989810cec2e60ce60372eba035814c8b22268ab93a4d8ea63b8ab9236caba2d38dd63048e8a39042fb3a58e9230442f70bd83460be803d0f5cc6a0f548cf2368a8a233604f1fa8a523168831812cc1a3928cb133cccf233b8b4d811c2ea0bb803d810d18a434603f23c898d80ccaf62ea89ea80c8b1e2f2603b2eb884a23989de2606037212898980cc84a2ea89ea260602f3a38ef580acbaa27d8b722f260276d79b7a1079b8d808cb920c7601f0aa82db3f7918e3f242cb0b68a920b242f709e82f60d1601b3108cbd805cd1a3498c11804cd1e34a8c11803c2fe0cf4b033618d7a7ed4a672868a662c08a41802c2e60cf60076fe9bf635f9b896d2c38a0e95ae36d2805a0139ae16d2dc620119b49) (ReplayFast.packedGroup 6 0x40c400318e83fe163903a459823a00049570879b8a1749bda02c9b9a0199b4e0e289566da863a0ff80921638fba0f24bdf30f8cc1255c21e82b9b890ebc5d26f680b20eb9b99172cc3e34f421f1749bda02c9b9a0199b4e0e2821e3058bde30b9bf6148851a1428cea6c29b6a34e863a0248e9e0f69ae66f1900e13c86ca1e5917e41786fd08ecbe20e282390ebc6ca6f1421f0878dc631b895508ed046172421f46980666d39bc608e80b26e680666d385d26f6838a0eb8ff645f900e1469b6a148863a0879b09174c5d20199b4e14785426e283fe6da45d31749159000c38a3ff90160e980020f245d302c9b9a0199b4e14785526e29bfa31ba0aa403917e3fda0a66c640b30199b4e0e280b26eb85d26e2842637e91323fd917e4039be66da957a6f6854e3d79b0955edbe66da8dfa44c8ff645f900e02c9bae0199b4e1749b8a10995796f9dbe61509bd937ec5d237e5be702c9bae1749b8a1e685466c29ae602c9bae0199b4e1749b8a1099be56ffdb0a0699ae56f9c4de069913216387371cd8ff944fc63631b913d44cc0b26eb80666d385d26e284266c6504f04c8b4d174dbe641385d26f1504f6c68ff645f900e44c43cf0e2904e415917e451900e40083ce0f28bde00083a96f9c0666d380b26eb8402255513302c91326eb5b1b0199b4e0e291a60e753474d18ffd629c0a62ae58a32a28a8e81950674519065457cb6e297513f0e284020f351330199b4e146851e6da9bda10095793dccb923b148332e08ec5082cc7e23240b30199b4e02c9bf608284f66f1420b0199b4e20c80b26fd80666d385f66ff8c3608286c60e283ae3ff916641886da6f19bda3ab87961bf40b30828f720bc80b13dcc6e608240b302c80666d398a2629913223e8f726f99ae630e806a44f9b1a457508f441908d6c6c0666d384f26f1515f0199b4e0e2815282d8f9144fc1221489b0944cc0b21428cea02c80666d3838a14685261489b6a6fe9b0a31b809234f8c163148c3e6f99bf201a840a0ea83d23f0e0923fd483301885f26c646fb0e283ad193cffe45990621c0464b21388d5178c40a6da45d3019823a6d3420b0199b4e6f1820a08ec4f26b9421f02483d9082c5e20199b4e0e285f66ff8c3617c9b1a01883ae401910642390024518fc23ff916644f9bc662898a66b9864a44c9b6a1be840a6fc864e17a801e00e820a087823a28c8a366f985d2311882e814865331e8c11174cbee17488fa20c464f0199b4e17d9bfe30d85f26c6806262898a619386523338866814a00544cc51a02c46fb17c9b1a0199b4e0e285f66ff8c3601883ae3fd917e40380b21be8c6e371c5266fe46fb0199b4e0e2852244c45d333580666d38c3633a85d1192c5f26c685e20199b4e0e285f66ff8c3601883ae40091463f080b20fe849a11986aa6fc9b6a17a801e00e820a08e8a366f98a3231a80666d3838a30d80620eb8ffe4598f923fe918244b8ff645f900e371815223e8826219a049178c5f66ff85f26c69bc602c85e2192849a1be4dc70199b4e0e2a04d192c5f26c69bc617d9bfe178864a1bece4a6fc45e337180666d3838a30d80620eb9002451915e178464b2ff8bf233045e33a98df102cc0666d3838a62898a66e286fa0fe83fe10b9b6a6fc864a32083f6009802a02c85e217a85f217d8bf23018dda6c69bfe4ce806230d83ae4018cca4418866814908e801dbe61f88a3620145e36e280666d386fa0ff9b6a0fe864a10b9bf232083f600b838a17885f217d9b1a6f19bfe0188c3613683ae1328ffe304916630f90628019bf582dd1663ff83ad1bedb8a1bea0af15290333649bf91bedb8a1be917e3fd90326f160a71379ae540cc0666d384da40c85f66ff51a70199b4e0169ae540cc38a30d83a11bedb6a40385f26c69bc61be91a633d9031469c0666d3838a6e29bc613680620e78ffe45990623e49ae68289b0a04b84d214585566fe8c6e0f48d8a0029bf230f91a5828c12206981451bec0666d3838a6e284da6c680620e78ffe45990621be604f00283d11bec6c61b69bda1e486f9801c6c61b69bda6f187923ab86fd4cec4d613451a70199b4e018854e1349bda1359ae66f187921c181523a788fa34d4f8f01fa04d3d5ccde34e4f534608f8d18bcb8a3b145d36fd8eae345445b3d48011019c0666e2845a6eb85d21e99bc5174c5d26f6915a1749bda469845a6eb80663d586326e686da18b84d2154903333aa00518bc45a6eb838e829862e0fe80666e2812e6b99b0a069858e3ee8f5d3d5c5d26f691a682980666e28f5604b9ae607f9b0a069933e1d293393d5c38e1749bda1169bae18b83fa01985521539b0a3d7900e3d5905e828a005174c45a6eb862e0fe90323d5900e174957a6da45d318b84626fc80666e2854a174503340ca0ae829862e0fe80666e2812e6b99b0a82cc1a616360af4178066828a0ae33da00582bd05e469a0a613486c61be9bc5828c62e0ef91a633a84d234e8e9e82986c61bf9bc5469c3b218b5163)) (q (ReplayFast.packedGroup 6 0x2e6a0bd0e9cc3a0e951032ea91a51a5c69650c50ff104a05941ec42281e432f2e9832d0f2c38e0f243d30e383d10f6c38e0f648031f88801201c7e22014a472868a450e8c38a0e8496b2e78969290ca1a2904a3b2868a390cdcba60cd43272e983250cccba60cc4ee32e88ee125ccb9e25c49672e7896525bcb9e25b43ab0e283a90e7c38a0e7505b41e90593d8d1663d84fbf4598fbd43dd18243d4f5b4608f59420d1824204ffb4608ff942cd14e42c4fb34538fb140ad14e40a4f7745d8f75409d17640950fb45d917143ad18a43a4127462812542bd18a42b50ef46390ed41bd06e44e509341b90913e8d1063e84f874418f85415d1464154be745f8be5116d17e1164be74488be543dd1262f94b134408b1143cd0fe2c450ef43d8b1143ad0fa2c44a7f43b8a7d3e2d0f229f4f7743a8a7d049cf8a04940133dd80113d8cf62004603f09b832b2e983292efcada2dfcb9a2ef4a572bb8b7e2954c172ec8c15255cbb2255433b2ed833980bcbb280b602b2eba03d208c7ea208482f1fa882d378ca2a378422728b82252f5cbaa2f54bd32ea8bd12f3cbaa2f34bcb2ea8bc9298ca222984a5b2888a5923dc7f223d48271fa882520ac7ea20a49832eb89812f6cbaa2f648631fb8861261cbae261497f2eb897d262cbae262498f2eb898d3bfcbb23bf4eef2ec8eed3bdcbb23bd5b4f0199b4d802cbb6802600f2eda00d0cfcbb60cf43432ed83413bccbb23bc4efb2ec8ef96fdcaf684d474f0d3874d42ece2e6fd4fdf2bda0293b7e13a506965a2b9931e3ca8ca63c4965e5988e763f7933e16d80ca161a1522de8baa2bd8bd22f2835253782623b74fdf2de8baa0dba0624698bd65918a8e2ba899227c89fe0358eee594964e5928d4e1fe8b9e20e88e2259a11a2244edf2e989922eaa02a27a964a59388e205981ce3e9918e3f790ba0c9833225b82e21c28d4e3b7963a80b9661854c1163339b8d853c35285382a90d1cbb60d1614f09894dd852cd0676f61472c88b4a0c660a70c98b0e25a455f2b68b9a0aaa0a6157614307a811584ee13a595613f3108e1a2ff8cc1305ce36305400f39d800d297cb862888256297613b3d0965984dcbaa2dc89f62f34f5f3d790ad84ccc4a331612f3e08885250cb72278894184acba60988329849cfd20aa61233c88f465ab611f39f8e7a30460f32d28ecd427d176427503f2b882a93fbcfee40f87b54d0c0d64d060db83ca0da5a760f33d2a0f11dfcbaa255400f2ed877e003611b83e909528fca1a28f6117337a0ed844c83a223610f1fe8885840c61a840861d3dbc0124418f6d842c2620a8610703282a9840c07a0f1511b4288fd5437d11a43760ff0748fb741e8fb56ddcfd23eb5b5b7019b5a1029b7583ed18e42e42af3c693510a6c2ae29b82993f6cfda2e7896e41e90c9295ca22295423b288823983ccf1a5a960db3c996ad809dea2112a025834cb8a3b26067096a065198cca2221465f1978ab6198609b38e95972eca0d9297ce1229755832ea9581564cbb239d8e3a1d48ef1563ca22826558b28687fa28e55832be8bd1356cd5a83b557f2e482f2812940318383114c7d58e4c78f2a564531f55f958e2e4a0f25628baa0dc8bd62558a8e2bd8afa5609402834959639d8ec63b28eee3138cde3338d3e32889fe4c7811683dc0ce6cc50e746390e629f60f33d0958d83bce2e38d8c1183acec6839ceca3378c4e34f60e316e863d825ca2282560df2e48311431d14e431557f5638f4655f60db39d8ef1835c0ce0aa48333848831834cf1256360bb1d78bb63a3a0ba3bc474f0b9874d833ca2a2d360cb3208cc5831ce7a3b160c3033829d82dcbb682d60bf2b489d22ef60bb2a98ab682dc742803515f288915d3fcd07a3fc60af2d28ec582ac63e412d17641260a74448fd345d8fd1819c24200f60532e4a049813cb76812ce823b160072ec875e0cf8b4a3bc5bff09987266ff50474118fdd6ffcada2e682e245683296fece8a3a18c116fdca2a3a18de16f9cc3e3315b9b2888b7e2975b6b2888a5d295c80e2955b1b2e389e623989456c2cc3e34e557b2888a55469c36e2f4518733785c9456c2da0a8411b098900d045c116005811944cce76435cb763b150d314c866d41dcd5a3588c1141ccb923b2505f17586e9411d18e442474f2ed874e0a1833d371cace2868dc540fd11a41d503b17d86e940cc1062344fff2ea8ffd405d18a461500f2e987120b883293ffcb7a2f44fbb2248f834348f5f462909937ed1764354dc729082a2352d0d24628fcd305cc763bb4be305981cd255cb762f445d33f7918e41c45c72ea8d49157cada2ef43a701a83a508ecb7e2038a59087c0da403917e3e040b33248c8e2ae400f38e8ef1000c0666d3821e6e2a0a60879b8a0039b6a00085466ff40030879b8a1749bda1e88001003c21e6e280666d383fe02c9b9a1749bda18e83ae0e29b1a3fd917e403903e0f2800e17140030eb821e6e285d26f680b26e680666d389566c280026da855e) (ReplayFast.packedGroup 6 0x3be56530fa803d590c7260b8910a81fa03d507cf125a9523f3d0a139478c12687891e248f96a63c4969d48fd23e59051e33d08f1e47895925ab51e350791e250b96431d6a209507d41e88696525a6a1e687b96365908b5627682e21c98b7e411a129594d41e5a3969287c89da2d59652883621b5ab8746492a209885c3de12a62130bc8e824174cbb32d8cba304620f564924a58ba20a1c2874680f82e258f620b8818e762e48eca31395968458ef5881ce763dc620316787cd87ec01a87e61ff3a386e987ecb8e8275173059917225b61f70c982de0c661f30d394e187bc34e53a61eb059832586dc2e286d61e70da93515a3c36a4d2541f879941e2b6968d879cace2b09421878e1e23d08f2a5a861e35a7a13b3cd96a9049e13a0498afa3ff81260d9a139877cc5220a50b328e90b224a541b5068325864cc5a208618f3a38efd846c84a25f4ebf805a11e3af60f323890ed837cab60b3606b059832d50cc83a50c566305f803d597cb8e6c688e6064c82e314894d062c346062819200f565b2e4a0f2837565720ea1dd594d0462df42d703e82d5593cc623d9564b185a06a18951174319115537d4de290564728f94df810910e2df541b29e89694cfc7260b8a03d45ccb0e0c94fdb2ba9171259ce823b2425b2ab898d049c1265068ae6596412784e825a049a18e59742a309881663f682a1096d652597a13a596a1e25918ca2506825a4cf80ce5958b922598b4a537964a1fe8b623e08de63b154df50689660b994de0988b4a0b78126597a13a596a1e25918ca2096933e03396562e4a1e62a38f122f596622788ef2593870a20e832a22390a23fa4967049965e84e965a8789646328941a096933e0338baa5958b928648fba592a1e62a08a8e3c48bd659889e239d8eee5938b4e353883a237888e84689653eec7fa2d88fba28f61e7049877e59761e3049965e2e4923186dc72e84a6193597812608aa0dd861cb920c5617b3798a41595c992049825a4cf89da275a17a595615309881660a7a14f3f4a1b558ecb7a0c5433f2ad833d48dc83a059923686d562b8548a4148dd09e22352332bd8bd1429c2560c64edf29e82a92f0cb42254465f01d8109049c126594965e853a13a2f18a5d049e13a0d4a1862a6a1e2592941a5968ae6597a14e84e8bc22ea8992096933e3b794de098a1ce58e82e2049964e27a964603387fa328889242590a681f8f7e0ca82aa86886761979629049d4de84e8baa8538bc2597a1e28618a9a096a1ce58e82e250682622e98e1e5928b62286965a2b989924cf8ede0fe923648c88e205983263f88fe63fa90ea3f4904a3dd90c63988e6a210884625b96623538e3a3bd962a1c2868e868864218f82a203083d208390123d6813a049618784e8352878964a2d8941a5968ae6597a14e84e8992096933e3b794de098a19259389ea59180ce1fe8ca22248f8242590a6379a07e3dfa0520aaa1a258e867658a82e286161935928b6228688e2059a1e658e8e82875a191879cba60b883263f890ea3988e6a8759661873c2f23a0a1cd878e14e84e8992096933e50689f6278964659380ce2b8883a5968ca2223909681fa0fa878835253761e3098a1df0599121876ce8e3bc61d73bc8eee1c28d4e0cc896e874d0c63fa61cf3b28ec62d38c4e3398d3d872cc9a23461c7352829986ece321778de1853d41a84e965e2dd965a2b9825a4cfa1ba59289ca84d8bca5948af62d896460338ca21fe8f822248e4e85390a586ed41a84e835253782625978b765968ae6096933e3c48fde2f296625918a8e39da1ba0338ef21c283323f98fd2868877a58a61c329f90a2223614f3dfa14d86ec15a86e61bf01b810986ec16659388e635a89853e0c89209fcf8228e422709f822586dcfe6430912186cca7a22261af2bb8a5d86ac84a26061a723b8945868c2661a382a9867c076209616f3138d39096c25a264a16d451c28a451619b0b7a19708a8319862d10a81f8325463c7fa28f891e42cd0b2436425b85ba13a28096465968ca227c964e20e941a2b889fe592918e862965e2dda12e5948aea3848956096957a5988bea2fb8c463548d6e77a612f2d887fa84b8a3d864cf12598618b5978b76862618f2ba877d862c22a0c7565f59796593d7c8863d7891d440cb7a4406187197832909ec27a00f61832a4833985fc7fa775617b5918af62f64227176822585dc8e625f61732dd8bd585bd18e84ea16b2de8bd5859cb0e25a616339d8ef5597cf2a597465f1c2865e8269661857cb76856caf62f2465f1c2872e1979639855cc4620a6153352829d84dcb6e2ba8bc982fcca222460a72e1a07b0958e1282b8319816ce763bb54332388965469c5fa1188669463d65a0db8f42595465f0f785d7175865d096d57a6da825a20a518b0f7865d460c92e2d3517f2dc8bc945dcd5225951732db8bd1459c06e01d8a59453c0a22ae514709f803d44ec99e3419127247896683e90a9448cb9e82951073378d3d0bdcbb60bd4b9b))) (q (q (ReplayFast.packedGroup 6 0x2aa8bb60ec850e8c898e64c894ce53695b2644855215298ee1c9879256a95de643c6a619b55b335f990d533c3b28c8850e64393225338aa22a98aaa2a1872e8ca8e914c8c3b22ea932212e95b94c8e32214398ba0ec84ba4c8559b18483194c8d90e56c93228cc959a8cac55235f9911566cbb256f8bb652f8aa62aa98ee1c8873256b959a1a9866556dc73256653232eb8bb607a93228ca98b204ba32556ccbae56d8b2a2c598fe25395b18cecb328cdcb160c66333639990e61d8b2e2aa8b162a185fa17f85ee62d8ece64682d28cc98dd56cc99a56c63333ab8296504632f1a9a1f1879cac287954cf2ed8baa5338bb25368b2e2c58f0a3b294d58cacbae2ed94be05995b58c9c096066632314198d18c7cb322c583118c6c2460c26317016839d8c4e31268b99de10b99758c4e31267f843665c63131098442665630f10b843a6de630b017880242181498c1c04e6d2630322b8f698bfc3620c262f32ad8eee1568ef15f3c9c25f3620b26789a65f457cf26b89ce5f35f573378d3542cc8ba311807620b42172b190b104ac21604a803d7b3ca6a29e8b7e41183297a9cb8e0c65e6f7209e1613e9f09458cdca4585e3733a8c561438d3d41cc1ea25146ff39d90722e486fe4e6c3621ae87d140cc24a29646ff7b38e763b1a20a565803a1bf8e3638b8aae2a3959288885ea79b8ef63028bf600b8d3e8bca2fa0fd8bde16587ea008802e1f5836a04188d22858d6a4e69ea678d9f5610290318bde2f67919e021069b518bde2f610084326db62f76ec84067ab5ecf39da20a5658bf63bd8d328889ecd8bbc86632f62d73148c5a3b05b5f6d7842e10584466ce5b5f8b5843a1029b5d8b5e2d66cf62eb78c84f27275c937249e5a73184de7c15c938ba9c921369c698bac4f21399e258b4cb8a3498ec981dd31e329a075894c6267f3c21a17a46ff1bf8e763bd9eca337a22213480368825f931ada2017c7c40a1059e157b3ccf68ba84d17b2ce7641c5e6f0dc877d496c2ba0414707315a2d20f146ff5658e3638b8aae2a38e763bd95923a7878a1358b923b28ec63378d2a34c8e128b48f668bca2fa2f7850a80487d61f386ba1bf870618e925a40c840a1059e1940cc02e4898ca20da9032487525b7c79e6e7e49fce0ffa2511c1e2ee0dc92591bfd5925658e2e38d8e762e48eca8bea2fe2f78ec68bc8d2a34c8e123bd8cde8b48f661358e9e1e287067b29ece7af9e0201a8c3a8bd86fd1c1ce762e48ec63b2850a1f3860e5658e3638b95928bea2fe8bc84d63a7878a1c18db677c47078c09002419870636d9e998c0cc221be83a2018805a10b9c298bfc3f600ba0118bec6b616a87cd8bdd06282286f98bcc51218287cd8bbcf4249762eb00da0ed537cac2537623f2b0a23d8b9c9e22f262e30df877d8b7c0be33062db7959cc21379f018b5c42277c62d3008a0ed8b3c34e8aa62cb25ba2c72c18b7d8b0dcd23929cc58afcef63be8e366fe62bb0bc83198adcae632880ce0aa911a22462b335aa02d8abc2f20c548f38048ec90c7c8f200f423b2bb8239094cb86094831d8aac2e60c562a730f84ad8a8e0ee3be417305c817a00f40ef0bb82ea03b80e200f430b0c28b260c7629f6fe8d5b3bc8d5a3bd4a472748a458a6c2fe0d0629720090823e7417f216817e26047431d083418a4c2e60c4628f0da87d58a2cb8a8a1cd323b26283238896d89fcf1252a627b3c493dd616d84e3c5985989ace821ba62472d08ef50a0c266891427b0a0827945dc9ba238883a45d60072dca269519caca2b794650cfc33e2f48a8e2a4a00589dcf1289e433f2c98b221d7833e89d627b3ca93e989dc75e3bc62734278e4a221626f2bd8a022f661c32e7883a8704a7f22190a229f626b27f8bd5898cc0634f6153807933d84be22e0cd50b32d887fa42c518f20ea15145ece8a3bf516f8228f91438d0e25d98f165d550e33c08f2e5d64ad72b597593dfcf125d64ad71c9956921ccad6898486b286886a43390e281090e63df916e0a98872397515b098915a84a4a6701f8f65291c0ce157486f2d888e284b8d9a463486b2868a66291886e0a98fca3df90e645e886921bc86e21f90e645ad16a3976153033a151899c26e09993f9898caca2b99491897cc7e31e8ab9895e256260625b5258ada6126257158897d310cf125c240bf31080bd894cc3a4d183a1893c7fa28f624b3888e265c2624709894fd743c5aa1455c0f7039af606e9d0d87fc2f287f62433c0942588fd0468795343032934188ec2da4cf6237006810988ccac6463507f04b803d02fcc3e3b0401341f80be00446ff1b286fd410ccea410622f874897188acb1e2f2622750b8f1650961071a7a105888e2062e48e763b28c4e2ec82f21d1a02e5658cde2a6a0ee886c7f22d356a788696a5887cc5e38656a75a896a63c0969d886e21a5ac8f165aa621b3cb8f0a5ab486b21a8e5d883c0d207361f31d287cd87bc73e1f361e72d58b7d478c1260dc91e184ec59e045568f1d68d6a) (ReplayFast.packedGroup 6 0x8ce84ba176800a2a98aaa56f98f66ae865a150866556fc5da8ce95be093823e02785da12f854200f9a261e98bb22ea9a2d8d5c05e828632b8d5a329196c5fa19699866898432626636f2a98aaa65a85fa19a5abb0fe8bb22ed878667b9a26103843e6ae5a2f4a892963c5929966fd9be66b841668b59bf103844266f636b689844269e5967659994d8d9cc020fc803d67fd972620843a67f631765f8ea6668565332083f556dc73668247932ec8baa56d9a0a3cf8f0e61845db12e87ae17687921c28bb6594a3628c8a3161c8871647f63172ec95b64bc45db1eb870a2cc8aa62aa8b168c5965219b86660fa85da0c6824e12f803d594caa62aaa33a17c824e08f867212f96518d8c60e8ce63232cb8b163b163172ec8bb649892a21cb920182cd31a1c493757f3c16664747af2ec8bb61eb9fce62c987761d95357f3c7ae2ec8bb653c96da6b0c72e5ad596b65a99de65c840266a596b6b0996a10999ad6b0c40e0ff99756aed9ba6269ab33209a7302783f569acc2e1be5a671119879682cbb22ea9a0a56d986a3c9985d682cbb22ea97ca5ee8f165f0599b2ec8baa5c397063c59715662c7be6535967652840e654590f2a98aaa6435933690840e67358f764c98f662a5933111843e68b592764699aa620840665c591b64683fe1049879646d87e10a996963dc442111988d417cb322cb905d632d97e67983fe66d58af18383195bedaaa3ab9ab152ed4ba62555ab65f8eaa66655536558ea665954bb3aa98ad3a8d4ba69c8ea269954bb3aa8ea66b050373aa9a051cdc7366794ffb6978ea66ac4fc73f18ffa65a842e66f4ffb10583fe6654fc765c99fe10299a91cdcea6684458f1638f0a3c09611163d61e3c59615051cb322c5a345013c5961f3400b00285961e2804e13584be0518fc60ec858e1538542154873665c992666a991a682458f16399ed3f1c14612f800a165878a01384d62cc8b163f18ffa67ba3461634ffb1ef85526588d926534fc705184be002859601384d63f18ffa65c99ee554a3153fec78a1cd858f2eb8bb6661a3163fe903682c858e64d819e06e819a02598991cdc78a1538552364999e64fa3161cda0b13f1c00a165850e1f385522cb8b163b28fc66799a063aa86453f1cdaa3649ab9191cbb22ea96165898f1658743a72cc8b1642943a32c58a8617e85fe6da414700285961c284ba05187ce018cbb22ed86a60188fc652e872e56a41471c2a2fa002c00a0e88592051879212e86aa1eb43a30e884ba63243a3051859a8d6851e6564147002814663d804e1358bb22ed84ba0e887861508552153864669a998a0e987a665f993264696f90e9d9720e98fc28c5598b65d992a66b991b8c590733f094f50e8c3a200247931e499e61e399dd002d91a05198f601384d62cc8b2a2c5859214584ba12fa34a8d6819e8d7831a093823e0959fce12a84a68c881d603f80e242c856600f907200292924a1928a1fe99897f3c3de0f89fce303803d8d7cb322c5a34f17c8319051e34e0518baa2ec97be3c497b58d3c1462ec99133c78f425f141472cc8b2e8d2a35a051a34e1ba859a0e887af2ed87ae53bc7221c7871653b47af2ec8bb61eb96c61c495051ebcbb22ed870e1c695190e8c3a267b41478d2a35a166a34a64486aa013a35a06798f61358aa62aa84ba6328146661867267b805a8c5854640199363e5a0a1051c656154854e00299721eb997d002c05a8c58ff6401a0923e583a6051a0a20029922885993d644caa62aa99118d6cb322c5a3520c663338cc90058d5c7aa1eb99dd8d4cbaa2ed82460e1634f2ec8bb612e87858d2cb162cc83158d1c6060c658f712e98f58d0c02e30463333e5814569ada6a68287a668e58f70ec98f6646cbaa5748bb25778f1657558f764698f58cada221ec99e5646cb322a98aaa2c5831a18185fa644c666641c54219a58f70ec98ca2cc8bb22ed8b161e19a4a0c6860668987a614199ed632cbb22eda3422ec8bb663294c2637c72e57758cb2ec8bb61c498b71c594d962cc7321ca950918ac08e88543a72ec8bb61e1854218a83a666a58771c9973556dcbb22ea8f1a4c8cf4a3cc98650e8c7ae692404f56da32a135804e644a3226418c220e88ff6824932215298c94c8cc6a0f4809215598b1013c04e15a932214556fb66d95bf1509a491e4c7921e69a2156dcd92013caa22a98aaa2a1804e634851e3a455533fda0921538542154992666a9a0a53dc092885404f12e804d0f2c6b612a404f8ca98d20138ff682494f6146852263298b202483c953dc62a1468592632806218d98de3f1cbb22ed872a1c9870e53686b654d43a73f183ca31b80926828556649439f2eb8bb22ed839e554872a53d439f2eb8bb21cb87265be40632ec8bb652f95b656f404f0e284d60e9839e0e8804e0188c2230d990663d987662da332646634356b94be8cfc72256f633329490b18cad322630632331d8bae2ec8cde35b621731b83d156cc6aa88554cf0248c6a0f453232a98bb2)) (q (ReplayFast.packedGroup 6 0xb4c2ce1cd800a2eb8bb204997a2148851e14999366a0988225885a20b499590e7c5fe3b142cf14887362ec839e2eb82ce5e88bb654d85324e4a35a53e453314c87362ec839e2eb82ce5e88baa5ef800a04985a226b82d264745331cd839e0b38bb22eb97a22ea97be00281262cc8b1662085a226b83160b4cb2a2c581f263f9a5613f84f26a785da66442cf146839e1c287362eb8b322cb8bb614c952241787ae53c86ea149a35e0b393f20b485a253086863549a390b4cbb62ea83862b542cf0918aaa2a182d20b381e68d6505f1c28b322a98aaa2c596c219b45330e7870a1cd8baa1cb8532417988d14cc5261488baa1cc96ce2eb96ca35489ae658993e6a8816607c93550e7c5323c7936e14c851a169870a2ec990e554839e4d994fa1f1852254353674dd87264d954fb1489fcd0e7cbae2ec839e5d2536f14c936e53e95532ec8bb662a54fb53e936e2cc8b2e1c2851a14886ea41785321698bb22c5950e1f185f67f3a04a55493e9543cbb254396f73d09711543d8ca648863664a54fb4db98ae14c536f3c785312b5d95218d994914cc5a61c28baa2ed85324178526148851a2b5936e3c495614dbcbae2ea87325bd935e354816664f4ad72eb8bb22ea8bb655a93de60e970a059992218d992a1f1991d14cc70a2ec8baa2ed85322b5936e5c245331c28baa2ed8532543872a53e936f146990d14cc5a61c28bae2ea872e1cc936e5d196ba3548166643853214b993d634cf1e3d09761632cbb262b8166630cf424f958af2eb8bb23d0984162acf4255c54cb2eb8bb635494c9623d72a3c5972d620cbae2ec8bb654d97a2059939161fc23e00f587b6539956136994541ec38e41e586f2a88aaa0f880b5616cfc20ea57670278105196c65a653468b1a299fd5bec4e667b56c38d3867156fc79263498e613698c11e4d5be65c84e665f47371e4873556fc4de13c99e51e4cb322c5831a1e28b2e2c5860e1e455b73fd83a91cde32a14787351e4cec61e455170b8a129540cc4a124915301c83c53fec47a6ac47371cd9a4a1ea9a251cdc7961e79a21195cbfa34f45db78da08e25143a312785b5002e34a0028596166a359002cb322c583a262b8009051d89610a997d002c5da0e886a612ea322002998a67b8736540400b195800a0fe8146145991a1a28c273208bdd257c4c212fa3668d083f51a2c68a62a842a665468b10b9a65195c5da0e886a612e868a195895e6538b2e2c587be67b8ec6540495f1a28736195c68a0e88b322c5895e195a3468c5465700283fa17683a21a98656257868a2cb84ba2ec8baa2c58a863b1950230987be6619a861819b6a6508b9669d8a366169851309c5da0e886a6002865a181a31d195c68a3098b162cb83a23b1800a2a88aa613085421548fc632583c217b850e3788ea21958c1137dc09e32283f5309c00a1a2895e30981463f1854a362999d051c1460e84c2717683a21a984ba6659a5e69e850e309495f1a285da0e886a62cb84ba0028b1610b895e37d87be69e8ec63fe950137dc3961964c272cb8b165be8ece540495f00285da0e886a60e5842e25783fe1a284ba0fe9ab219699ce2cb8b161ef99ba3b18ea6540495f0fe98ca6ac9a5d1a2e3620e8465b0fe99460ff842e6529ab265743a3176800a0fe83a28c4996a320865a027a1f20fd465b196868a65c8432620468b10f842661e465b677997610a988d0e8c50e0e88b32184a3350e8c00a19683c21768b162a1868a0e8957a25787ce15083fa66f8c2666b84122e5988d309c3fa10f840e61f8b9722e8ccd257ca862c5957a1fa8aa62cb8de26da8a323b3800a56d84ba6779a1268199d63ab8c26372950237d99ee454a09213084be1508c1281999aa319808618c83d91a2c00a17683c219687ce1c28b2e2c58ece56d84ba5b095be545999a0028b2e12e8b163b3868a36a9a351a2cbae2e58bb22ea8bb61a2975e61a956e617983e614933e39a8e2a0b8826e2d58ac2286895d5b0c70a2eb8b962ec8baa2ed986e6779a126818eae393999a5d7986a55b985e60f98524cf8e6a38a82e209b8b562b0895f3f88fe643a8f762579ecd56fc3fa33099be69c98f5545d5163ab9a36110840e5be8c82671551769099321108c825be55032ec8bb654096c25d9873254555032ec8bb654097161c99575540c72e1ca950156dc3fa6799a22110843e1039a5e6259ab266d465b87c85d9195cbb22ea92e64bd8f164b745db176854219545db176865a6564657196865665980093a4cf0a5ed465719686568c895526824657182865a3a484ba176800a2ec8bb619586ae1e19959195c3fa1b095b6195995956dd94a0ff99453a4d94e196c65a3a4a33a183a32256d4e9356fa33a19685da1358aa22a98aaa2a18606183a352067854215199866a18e9264d8c3601681228cc86f956fc65a002a33a181860e632a32266883fe56f99cd668d9a256fcea6682465b12e85da0028bb22eda33a196a36e1e19aba8da99ed196c5da196854267b465b) (ReplayFast.packedGroup 6 0x1d199be2f45a7b0329b3169dc3b27435a7322aa155699c3ea19c5a571a79f81692ccea34d5a432fe8d3568ec0960415a3752787fa51c5a2f098a1e93dacb861828f694d7c57e4d75a2738e8ef9598cbf23018d35511c6f6511558f21488d505dc1765984f6b5638f69688cc4e3865a076819615684cfe63f498b1682c85a2635a0788e98b167fce763b259ef238816687559df04b8565065c19600f4a632e18a61675c74680b59cf0da8309089c2ea08959c71d187d156cc3b256c49ef05689ed344cd12050892566fca8e87659bb3148a6566dd11e271a0fd66bc986263884a285517b7d5917a34d59ab2ec8e8e81b595f1d1836209186ba65787ca149a18d3dacf6a29856c7098822a87d551b65d88254c9cca23299325541c71a1c496c553bd4ee5419519666c4ba2de8baa66659a323881660c9a1d225a599f2de8e763b28f723478d2a380a0ee41d8eed666c76e8738a9a8764a5b2de8aea29659972459f25662c77a82659872ba8a5d65dc24e0c259730bb831565acbde30f8655659c51e146866d658dc9e28d9c29657ca8e837595b7bf9f1228d9d79541c71254153c327289c226793c1221ca1a2d890e909fc27e221595726e8ca23ee5953189861637485e9653c18e80a594b1daa299651c76a80349ef27ba1a91d8c76288447772de8aea0959b690a1c2861dda009650cb6289355071c3871654158b32b9a1053eecac63ee4e5f2b98e5d2c5ccea2c543a307b83a11c7c71e62c593726ba209496c06e496593310da30d537cb56537592b21ca259649cae686846472de86450e9cc5a0e9592331d8bdd647cb728b9591b2e4a2ad519cae6519590f2e3a1a5591cac22d5964563fcb7a63945db2ba85d9018c36601858f72bea2e10cfc35a0cf431f2628986216831d63bc37e3f658e70dba061218c0a22278861449c8e2449513b2388b6a44e58cb18986163748e19397ce261a38e5d62ec7ea2e18a5b0958a5962bd8ae3cf8f2e4a658af4a78f4a4b9589b0da85a61f64a0703f8a05623c36a8c658832e3831561ec5ae145524f48e924e34392b961bc2be1f6574b2e4974782b83155bec75a1f5523b3418d0a48e50332e19031250c7ea1fc89415b2caea2db95795b0c7f21fb89f2061898156ac7ea1fb8c022fd8af628088c623280fe33050ff43f9b5a108843a78255531fa9031548c9fe251550f3a68b4d53ecbae2b554db7fa9f3235f9fed532c4820f154bb2d28ec943fdc067b884067a24de36d78de243f9e0210a9b6d4ddc59687c455f032855d4dbcb4a3dc46df1b78b4d4d9c74a1f54ad72e487f22898ad54cace822d3505f1cba06940ccaf240c4ea339d8bb21fc8a262e482e62d34de36d79b8e78984067a84a5330487ae2948f363d38f1e4b9929a3048de23a892f140dc4868404ea31bf875e1d1870a564925e4b5927a484826e40d89ae3a892c940dc2e23384ea31fa89da27091ce6c692b5378c83239d92f133bc7521f44ce388f83292cacb922b54b171428d3d2b5ce822aac2f22d34a871659b8d294cc124b687af3d18f423c48f2a4b892964b787371d686fd1a2d28a1fe9291196df5634d8ce23bb464727c836e2f545db2db8a590e9ca5220b42cf1dba1d9051cc7633b8c11018cb7a560400b01885320b387da00282ce01885320d887d9002c00a1eb87360e9406305185320b3800a1ad931e01887be61e40632c58b2e05185321ad82ce002931e1918ec617d8b3217686ea01846472ec8baa16386465888f2e58641470b395be00282ce051853265a86ba1a999261cd8659051c3fa0b38a861a28c828b782ce2a183fa1a28c821eb800a2aa8bde0514aab2ec8baa5ac96aa3c596a1051c14656a94ba10a9035051c1466794a8714c8a861a986ba1eb82ce1cd800a196c65a0e9c3a64784a8714c82ce8c4a1f23fe47af0b395bd14cc2ce1cd800a049853256f45db6619a4a13699ed14ccb322c5a3468ce8a8617683be002873604982ce8d485fa1848aaa1eb8b2e2cc86ea15487ea2a98de214c8cea3048cea1fa8aa22a985421538c965408cba07f89363da4aab18485fa17683be002873604982ce2b587af1eb84d233a85311ebcaa62cb8de22ec8aaa2ed803614c8cea30483e619a87861eb9a4a5be98ed2b5c61214c84c62b545332cb8b163b385312b5c5fa2cb8b321ba8a861768cea1538b168d483ba0ef87360028b2a08f8ad62518d3d2b5cbb22ea81ea61b9a2e00f4a87002873604982ce653995613998b9176c00a2a183c631585d92a1c07a8ce45db2c58b2e3b28c5e14ccea268242cf14782cd0b4c8ba25142cf14c82d20b385266a087362eb8f12354979914cc2d20b3800a1678a861769a262b5853214699b92b5d4ca1499a812a1c59e16982ce0b4800a14985221469a8264d99ba2a18bae2ea8ad60598f1e57e4ad735493292a1c53268985db1f199590b4c2d20b3800a16785a62eb8bb22ed851e148851a64d99ba65687c668985324cd960605994d914cc41e100841a69e99865409899)))) (q (q (q (ReplayFast.packedGroup 6 0x11397e260f8b5e2e6444f81f910a2b689b225a8bbe2d797f50cbcd56096cf423cd975d058cd6a057c25a3be40c73d08f1e52c80c63b88f1e4458f42276832e81f910a879a1ae61540c73c789da0c88bba06783863b88ada09891160b8878a2e38f424ba92ee5fe80ce81e98562d5a1e63388a462b4911244796c61c2872619da382409909e3f48fb605781621f3a2c60a780c615a859e478822e074811633396223d68caa404888e6f2883e13c83da113607b81e8ee33d0a37d274ca763b8496b274816625a511735598d1417e1463dc445b05784590cbd05e8c8832d417d05e610a1b6521432f0b8832e0c9872e445505f05982e24178326445c26252c4d573d08d560d783624459fdb3d39389445c2f284b8e8235583622e38f428598bb22b5a2d23b28d1a83b8eee35391167f68f4e5e65fdb2eca2017f4dfda7f58d727f4616735583623d0a165863c54e1ba496f059a31225b612f3d08d560d8a18d445cef21c2816626c911629b8a6a8758b0e84b496b20e89698d0c9b20cc618f3d3a399859cf4e8e54d67359898d448d7c23c998692b4c9b20598ad22e6883a442896a83e9121833c76e8635c23215994d6c6c4ee71653c727693c5644dc2206e9d41537d32e03395e1355cf4e3d0a1660da99122e382f23a38bb2886a2ba8d0822a8e6a0523b2a2d23798d1a83b97aa5378eee26b979a2e3a2ba09382f23a3a3422eca21a6c688e635589e63578812833639b3cd97c1644e1660da99118e5cf1e5f163935f18f0a5f061672e38bba0c883868598e8e1d1a1fe8d787ce17ca2b98e3cf364f861673d0a1668e1638b3cd8f1e52d63873c794b1859c3222ee83863d0a1663a0a37f3cd8f1e61a61678df873e0bc8b8e1baa1660c6a342180a04a8de89da2ef63833c79841682c8e6682637f3c793e5859c73e7e48f1e588a1664f9637b2d78b566146377032a375031c0c608c829d8ddc6860aa56c709891123f4910a81f96c5859d1123f482622b680ca0a7822a8ae433383ea07e05983320cb8a7a8596373098833119bcab219b636f093831982fc7fa82f602b2a398ba80a621b289a219887e21e18563678d983198dac8e6261623b34c8ecd065c8e688e898d063c18e06563672e38b46254607b2e3a0798d8caae02d635f1498ef58d6c16645c6353451866d089c23e089517345c8a7a25c56c75b1829d846c0ce00049df23989de84663371db8d59880c8e6357a0cd1acc74a1aca2018b1c8e62e48d323b28ec225389de8cd496b3faa07e431910a8b189698cdcb4a2d0a3360c651173bb8ef2353870a8b2832e2c28b0e2df911625b634f23989de35aa119833cc120bea0cd506c166506634b0c991722c2a0fa4428bbd8d1c25608e62cb3faa07e431910a8b26343095a2b98cfe06a2515bf36fc9e7a1019ed1131c4c600f54373148f651a6d8fe8cf46831a0869a50d633f27f98822d181918cdc9520e9c07e0e9565f1c4a33d279c9e6597632b09b871a0cc55071c89505699c9562a395950a2c28a6996323056a0398c7e2d63d963171dba02d55ecc523139579446c2a6446a1118c4d0ca3fc83258c3cc5234e4a5708e860e2954bfb2fe8d398b9c2f262062e3091a2fd8a6cb460c558a7098a01e0c940af02b98a586ece0686e62630c299760c582562d1894e2518d2e20b625b098826e50f53bb4f393a61fe93b9064c19225145c727f85c5894e08207360ff83f832d893cc3a1be50db1fe90da50cc99650c623f41da0dd88eca962d3481f20796c9699ce3a69961571fda1556b0c7326b050db436a20b2b28b6228e602b80aa0ed33fccfe2d3424b2e1824a0c659ab05988e266a476738e876686361d32e4a2b9843ce0e3808c1144ad12a3e450b726ea10d249c9ca05090b6249609b2bda09966ac332874a20933fd9aa23dccfe23d445b0588459884df9a2459cc1882c9a225a61f72a68eed87ccb7a0dba2ad457caea45749bf26f81d142dc1ca3ed90b586ac4ba1328d3d868cfa6073615708a85d9853c83a853601b847a019841c3de1aa84a5840ce623bd49272728142343892583fe08207255b316495b129ccba629c60df38e8eed29cc8e205989a2668832629ca0af43a8fe105fc9f205f609b27a8bc981bcc3e32f421f41e808e08758cb1898c4e632606b2d18319818ce0e380907580ace168254f6f3db901d808ce0a34a8ecd806ceca3b18dfe80450db43190d902cc0b20fd5a432fa9a41543cc0e30287f2543600f2fd8c0232f5f8303489be32b8fb97b8c50a3505ecf1ad85b27275e8b0349be9593c0825935e0b1fe9dd175edf7e8679bb1743e2d62085c9f0dc87d970acc168b7503b0bc8b923a0957e1ef903a8125c076dd81cd6dac2ee8615b5f3138b156d6c22a8085abb2308ccd6ace2521865aa32fb8bf23a6516722b916620a5a9f343857e0509c956a0cae609882a55d6cbf2898492b12d8cba6a049232488b0624a56bb5ae872e1c997095aed75a1cc96b96a1ca8e2a486696a0c4b61298c8280659bf) (ReplayFast.packedGroup 6 0x1fe9be90a5c2960d985c30dc81250d9c296003812a1e283661b042971ab82961d885c21af87be1bf47633cf81260d894263cb9421170d42a3dd85c11abc00e04a86ae04986c20d9a0d91abc6ae0a5836250b87621e294228f091e11d8d6a60dfa24250a46af0a58bba889a0da170c36204942970a4812a00386c21f187be0a586fe8e9a1e1057c15a05742970a4812a00386c21e291e20dca0a65a9400f1a9829600386ae509400f8fb812a1a981264c7867682996922b3800e53882621d8963e1c4811a8078fe64d28fd20aa80d659998fe170400f8fb86a60498286003a0d90a1c3520a161a3059911e86863ef28e86a60494d4b35282a5629c2e2629604f8138f0e3c696a9813d6ae3cc96b128ecf3a3d196a904ae3ee1ad812684886b60498f4628e8b7604a959639d8ef63b28cde38d924a8438f71507d41e5ab8f1e5a7541f3d0941d701c0ce70180f13cfcf3e3cc969d3ddd6a23d296a931ccb5a2df412b04a8a3b1ad86bf0498f46170cf4e5a7412b1ad812604a829653887823c896ad0f4cb760d4a2a904ac6b60498f462e983228fb86aa1af86b60498b761c283fa19d92464929242509962e0a0a04e5ab8e761db963e0468fe23f9a0423f4904a20c96922868ace0aa8f723b2812a3798e0e816a0ee3878cd6346863e1908f7659d85c20238c722d883d228e90121ff90f5813c6aa0c886b62dd8ed61e1a04e183a2b98fbe3ee1ad8f3a04963ef5aa86b60a5cf46049404b0a5804a03763eb61683d1832c46e83254cb01c94c9877c07687763e71818309770ddba7708e5a77b5dbb3938e4a76e61bf3018d45030c866042401303080110c3e1be0c363e320e89aa25c59a767699d218c99a5891d9e23ab9a0d057cd6a891815d1edc35a1df45d31ed85d204650532e482f241489658f7c0ce03c87b207363db2e4a2a98f5c256825418306099498f4c2621a4a01d8f3c3723f6600b80299432a493d14f1cb926504aa330793c5228caa22a28ab22a5a25e12788a233163cb8f29dfe1089bf18f2c39610e9bf16b8c0526b863c730f8d35065cbae2e381958e6d3e63c293d51cecf428e645d71ce85d614687c9413e08633a904e13463c33848b8284d96ca3b08ec6314893639f8d3d1c6c71a1c496bd45bd16e0545b1f70e81a26c7508742181518efc2e6480a0458eeccaa4e84bfb2fa8bf92c0e3ba2c09faa35c9fad8eedfb27ee8d9e7f0601f0328ace8079515113ce5a11363b710c841a77e63b37ae84027955c2b39d9c29113ce4e7ef42c71fe844d0acc2c60ac8ab97f8dfe279f8c2a79c5fe330e8c2e7f847430d687418ebcb7a8b360e71cf9f914f3c5968e953cb2dda0e54e0d3ca4e093cd839ce7644ca0e681653cb3ca93c98eac7560d387c98e9c3721f5611744c8b763a08eca3139596845a02d4f4cb7a0d48bd14e0d3828e993d152ecb9252e63a73c493c94e0e3a61cd93818e9cf464f263a383ba0598e7c73e134639722a88218e4c4d634f630f8c38f463d08f125ef638362b92974a592de3cc92d941cd0720ea54ab14395014fad4aa5298f0252853df4f78f163cb93e94f7d3de3c093d98d6c02600681058d3c2c20af8309376cdce376862122fc8be33360d700684be0f1412b818913103ccae283540e708182020c5830a03c80e604a469b2d689c62ef45c717186998d1c75e1bf632323e8a321fe951a6cb55830df95818c6db1e36d9b31871e1c62d5435f0d7a31908dc20e08d631321388d18c3e30e3c88f4e618630f8e597b555ad5623c49569690da422f762b73d0a2b58b2cf3655b62b73cd961d88ed5723c2956d887cf2a559620355b8f3655861cf3ca970586be1665848f1e58861673d08f12586612f0b8826e1c9833581ec36e3f65a37307907a20090824044cff0b08105138c4e268d4a7b3a38bb233f4a6f29b8a7a22359df67784d180accfa1345e6f2ed82e68865e2b034a1c171bcb7a2f25b1b7849e461059df50d0c2e60d044e31389b1a13684de7325b1b1389c9613c9e6d138c4f613e84e27205a3768d9b1a71484fe79b5b1b13a9b1968dde2a71b84e679749672e48965650e1463b256c783ea07e506565768d948158ace3a3bf55072de83722f454ef0d4a0094f1c87e20051a7887861d031cf4203183628e551732e3a239448ce3a35a877a3be511f83ea07e8d651173faa2ca4318a6a25c5027059a07e83e83321c28efa35391713e0e3923cf9121058cbba0c8819e0a4838603187360584ee354194ed2e6c36a8b94b572b1994121acae221a4ad3275a2b521bc9a621b4a472e4a1cd25ac48e469483f26a9655113cac63e0432f2b396290a7e30e251416303181628d381620cb819e3d0829e11389b24f1444f81f910a2efa3468de429f0b8826220f41630cb8ada09880c60c88bba06783863d0844e27681623f9a07e3f4910a2ef8b5e8de97f6033829e08a875a35a8ef63be8e8a80a416323982e209895160c9870a0568161113c2e2098844e20fc3260598f3660f444f81f910a)) (q (ReplayFast.packedGroup 6 0x19092ca0dc8b7a66f91391cacb6e554464319092ce4b28f2e3c092c64b4872a0cf92091cac6424b392ca1fa8a5a4b08dee3038bf63868b7a0dc90d2495826e2e98e2600e85ea0088c0200b806247b92321a392a621a822a46986b64888cca0448cae0359c09190c6421cd92d1190d0d2495926e1ca92ca44092c663d91ee2b9868e0dc95062a4864248282e21ab9159440d2ca1cd8f81434d1024b192ca47890d24b351e344092c63cb92c9440c6a6440513b3c092d1440c37248f50d35648f833c592d13ddcc0e2fd8c0a3008a512cbcb3a2cb8ab93dbcf6e3e098613dbd3225f28f2e5ef437709883753cfdcb63969d01352cb762f24cef41a9b0929ac83a1fe913928ecac63528b55175c1a66b245c36d1841277e42af1679c9d09cc4027bd412709c994503ec6a6175400f3cf82ae00385c23c6812603e82ca3dd45c33cf82ae00380fa59b8af63d1950604942af03ea1223cf85c23cf8fda0ab800e03e80622de8bd629a8cee5a6968a27c89e24d48a3a0338f2a6559b5a5ac4cef3c4800d29ac00e03e8ced0abc00e03e8f3e01882ae29a8cef3c4942d0abcf3e2de899226a82ae2f54a6b0038f123cf8a6a0ab8fda20e800e2b780fa4d4969a8018a3a3ca8ca221b88e21fe8b625ac827e3d7822a3798d0259642af00380fa3cf83720db82ae0494a6b00380fa3cf82d633b83520dc8a690b5c0ce2b7826248d8e5a0b54cef00380fa33b8f1253a4cef3cf8b7a2f48a9203e94ee1d5a1220494a6b0498f1a53a4a3b00380fa508400f3cf800e0d4800e3cf80fa28ea04e2dda2a928ec12603e800e5ab8f3e3c196aa1d4c77e2a486431d594ed18fc83a354816688ba1e916cc15a83f400f5388f3e00396923f680fa5ab8f2217043332b8a0c1003c0fa5ab8f3e28c8f223c181265aa8b7663d9426478863e0988ace48c8992599800e59d89fe278934a5a080ce48d8d5236da1a1003c0fa5ab8f065aa8f3e28c8f2204998f64788b7648c9666509800e23e87fa727951a0cc934a033a13a6cb433303e96ae3c881260038f3e1699c9d03ec0fa049833228e42974cf82da03c40fb1d483323cf800e03e96aa0a5934a0e0a006350a14a59d429703e8f3e0cf94e21d4878a0a58b72560863e50989e25a082d63f796650b5c16609889d685380f10a5c0fa0cc96aa1d48f3e0038d4259d8d060dc9dbd03ec7523cf833e0cc864203e8a6a16c96360a5942a09880f23f2a07e83e883e0b5968e2a3950516cc2ca3cf42d73ca96850b2caf654142970cc96363cf8752003837e56098ee2dc966a3db87fa33b40fb0cc8f3e0038382801a26e3f68f6e58d966a1fe90d250a8afa5608b220a58cce30585b203e82d68bca0710a5c00e3cf8382801a26e3f682965608b222be87527dfa07616c80fa0b5a2f212c42970a5a19e0b250d30cc8f3e0e0a26e58d8fda59aa0063db87fa1d4800e434931e333a0760359d79434cf3e0e0800e58c4cef76da1922088c4677047533cf83721d44a6b3ca934d1d4ccee3cf91022be942629a800e1d4962e1a1859e4c747532a48a8e1d490d268951035418f3d33bc332003910233b93c9440cf3e0cc868e01894293dbcf2a59e4a6b3cf837200387d9211cb7256046433ca94e518fcf3e84d91e22f543772b880ce48d43330dd8e763cf8b760cc91020db8a8e801a0ea81643333cf83d23d1934a53883325a796650ccd6a25a081663cf80625098262490924639d8baa3f7967623889a2162a1d62a68e1e38e8a4658b871a58f867e8ca833266a82e23f98fca29a884683f896e412a37604f813a190863e88585be3db56a33cf8b765a7a09a599569f3cf806250982625a7963e0468fe63f480f219f998a58b569f3cf924a1dba11509fcac61fe899620e827d5a5c8c2285541f0da87d940dd0361864f3f3cf941d18bce7a18b975948fc74a1f44f3f48f83763d38f3d48fd23e3cf567f89c90c12a8c0522a84f3f5a78f3e5a88f460ddc73604942d70dd82d558cc5b21f653437ab842e7a5503f8ed9b653cfce9e8784763035903d1afc2e2456429701f882504ac2668dd400f00386be003812a1cd941d04ae1e2003c00e04a82961e280621b042970a5812a4c781260188b7a54192322f58f3e22fa0761d8a00604596324d0942b3ca942958cd4264d0d3426cc47633f6966a2de923258da0762f580624c7951a58c8f2a5099676035876159ad6923ca969558dd6663ca966958cde0a59e53cb58b8f2a58c4f3f049812a003806254182962de8bd648c8fda3cf962e5a48a1a599931e50980d60998abe22fa0764f2951a78296754f2c992278a0da5a096ae38aa1c13cfc2960038f3e3c4a0da58d4f3f2de8bd626481265418abe48c80623f6812a4c788be32993ca80189e28368f3e2868f763898f1259f6227035a1c1836d1325a9c60e0c2567f4d4942e5a280ca099a1c14f2cb7a48c931e32981265418a8e3f6951a4f28f3e3dd9e0a508cf1259f4f773c4966d3cfcf125a647632648fba1abc22a0c24367) (ReplayFast.packedGroup 6 0xd6c1260d6920e00491fe1f7920e1d5921a8888f4a480435b00491fe2ea835a2b592150d6c35a4808f32049435b2ea801247f81262de83722b599be1d443572ea87f22898b764ca43470509cf10c9c44210d9b3d060ccaa8444127049801249e832648481820d2a2e50c9c182004927a8b98182049801249e836e35592d9060cf7606081260d183264bc43470de95aa4ab8afa4ad87ea3028bf625592e61ca8d36341a17e4b543270de8afa3c1877e4b941834ad801249e812687c92da060836a0c9418347c801249e81820c9d8ae14c8ad5060c6422b6899a4448fd2049801249e818248485a61cf87ca19d86ae842412704991ce004927a19082f20c9834605681661d092110d1c01249e83261cf81263e08e8e4bc83720bc80fa497803600b834680281990d1c742484873274543270498baa004927a2b58f823a392f24b98f0e4a64127004927a0c992120bf8126056876a65283462ad83564b9834e4a682ce3c392f10d5c01249e83264848bb62b541270c992122ed8126190801249e835a47c92da47389b20d591961daa02d0d5cd4e2ed8ad64b98b5e2ef910a83ea2824ad8b8e21a8e8e46543270498642004927a00d802e0c8819a47391f24b6835635383220c983867f38ad662b4357098816626c91168d2432747391f20d592f2059832664f8ad63c292e50c9d1ce47c83560c9435b2b592e50d5c2f226c8bb23a3a22288692e62d48b8e2ef92b644388e242b8d1212e9249049d1ce004927a19087ea049921205980624b689b240c92d6879910a81f911e8d0835649787328ca92f265792990d5cd4e1d9832735492f1049c01249e92424b6835604940133028c0e3008bf629486420c9801229a863e484a3464bc8d523028c0235b98f61ed835a2bda00e4ab8fda4b587ea008802e7769dea1fe887e4ad9b36801810918fc32629a801219082e22e492424b6837248298f62f5923247c89924ab82621cd92f239a8a7218f92b680191cd465cf0a4bc4a6b3dd806200483720c98642008803600b91f229a9bf64ab91960cf921280191ce042819a03381666bd51971908326004837229a9bf64ab89a62de8baa1b18c0a3038a2630092f235b8e9a5438d5279b82de4848262778863e27f91cd29ac326004920a4b583722de92e61908c0a2fd92b634d8d061fa923280392ae29a87fa3609fe5434c3823f648433c092bd1ffc26280743271eb87fe0048c0e2fd8b7a0dc920a48ca00e21083263869dc24679ded0c9c0120dc8b7a48c83261ff90d23969196467c6b63288ca648751970c886421fa802200d802e6269db6066810a7449b22059887e47050d300487fe0c983722de923280388420c88642008803600b9dee5a9989a727819a0429d1a6cc816646791c20358f121cd859e48b48432de837248c802200b8de63929dba1ad81126cc97462104fb32d28315210cf2a47d92b203592291ffe2e200447df3cb92151d5cf1648347534868f0248545bf0cf87510c9c0121b18a260c98baa2de837216f833e0b987531d4950d16fc5be3ca921516fc0120c983722de923280385be0abc6b60ab45bf0dc8b7a48c920632898f6477802200b91fa044869e0359bb23c4a0da48643270c98f4248343432e4a2cd0c9c0120d383260d085221f543271d5801104ecb7a48c40130c98f46004403b02ea1c9004cf76004806247c40130c98fb248895aa473864226d858a2dd8af643492d646586c61f78c0a303803a00d8bf600b8f223f793d24bc92b6484819a39d88e22d891921c482e20598262274a3d23b296c6210a0fe8758e6e39c92263408d3e3e990aa04e8e3a24781ce16485ea49787fe00485be74d50d349092da43487ea38496c9490cbba3dd523728481913eccf763ec832648d8f224bc52373d183253ecc3263ec8f464ab4fb30c98fb20db923669990d148fcb7a1fa87f23028bf65488d3548dc3263ec836e488877e2a3855281652230c990d33ce8feb3d192e53eccfb21e0994253b4fb301886423ec8f4647c4fb3488811a3f98fea3f48fb24348f4647350d326a90d1488cf4648451ef3c68f324bd4a630958a61478c0d66fa50c70359b311a2cdee4a443270c991ba1fa8c0a3038c022fd90c629495aa80392860dba07a801868a77451a717686125b250c70c991ba4a68ca24a195aa1eb43274a6864246991e201891ea47b8bb21fc8b762898e762d382de26d802200ba3be05982620b583264a18fe63fa8fde43e90c64a288e28a091328758d823798e3a397925147bd1ee4a6520b2ba98b947bcf2a4a751e31eb9299469d29a3c492a1464c2e209899a144ec16639a89b625c51030b89a2d31cc75a0134a7323882e22e7a1b63f88fea22190c645d92a9274c26229c49733fc91923fa90c6354872e2748971266c99a31c50d309881668f74f832ea8b7a0bca219190c6424a38f464b24b6f0bc878521acbb60bfa219190c64221a92ce2db92c632bcbaa2b54b6f4b2864221a92ce8888f8121ad2ca21a8f2e4b1486b))) (q (q (ReplayFast.packedGroup 3 0x801927221b926916fc1260b287ad0dfc7ae04942d704987ae004835604986421fa802217692722de806254183724798af62f5926680389923289dd20b587fa46c85c649a435b0df91e50d5c126004835649092760d68b7a79b85be498872a39d863d1cac126004835616f92623c6928116fc35a00492420d592760d48b7a0b98bb628985bd0d5d2420d68bb604983562b592de1ca834e3c0a0ba4b8472b0d592420d68bb62b592950d5c35a650835a0d5877253b43570d682fe0d581261ca835282d929e1cccf024a8472b049835a0bf835647b463f3cc927d0dece2609990e5) (ReplayFast.packedGroup 2 0x77c844278042730ff840a09c42d730ba305004c2d63dd80120dc82f258e435726a918d0b5d2220df8cae00441272a3a059004c12600482d63d192610b5c3560c88126004864200d802e0b5822a16f92668038ade2698ca23dd85da06691b2059918e0d69d19176d2662b7883a0e090d2)) (ReplayFast.packedGroup 0 0x2730d682726c6840e1079e250d6c35a4d0842610d9ea10d6ddf6))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,27952979976),(2,114340),(3,88108),(4,105667),(14,7613663612555785),(18,4758338403678032390),(19,25953923245),(24,115353),(25,14315832778760),(43,8670640303840903),(44,2051487103507484191878),(47,66441957),(48,5357938585176137),(49,4582881094558301713),(57,3970499860179796113),(59,13354301989513),(60,9856648229432337),(62,25953136288),(69,13766483845257),(70,19662509981209),(73,34291965145),(74,9857678891561489),(78,59085472),(81,8847939646900418),(87,34279881743),(88,7223873141223953),(92,13351212359300),(93,7296516234747524),(95,15489718362759),(96,5911824444034404872),(98,3501489288642110596),(99,14251008269956),(100,3970641080187719812),(101,8812476094559374),(130,4205497314038876296),(133,2093475991198667276),(135,1894047872303763972),(137,93843),(141,18973426985476),(142,28642218644),(146,55915673),(148,55918725),(150,33871675962),(156,8175442374248489),(158,13352958760068),(159,2093335735418264137),(160,12528182637079),(161,59076255),(162,17549015999623),(165,674370982311033580561),(166,19248976242696),(167,2328567414023475532972),(168,266379987861218873837889553),(171,59081385),(172,4439367421650092697),(177,1071787896534285455880),(178,59085505),(179,66972859),(180,4205109735787696777),(181,10281332988987913),(182,147225),(189,3501489288103136388),(190,17279518606523),(194,82068),(195,2032750367912719618694),(199,4294759445659458692),(201,3176313734648058376),(202,19662099985430),(203,2092913033848825864),(204,9856644067895313),(205,10066995192540174),(206,21516594318),(207,34284602015),(208,66421407),(209,4258723830093339153),(213,1588051654918547473),(215,78481),(217,2143357926891024847368),(221,1876317633397928465),(222,3811435706829984263705),(231,17419639809701),(232,8212346883627145),(233,32935873173),(234,20079519484420),(235,14311925773832),(242,8176060850326692),(243,21516454481445),(244,66437791),(245,31858448522),(246,20217230544390),(275,16798722586681),(278,3589081871039508782596),(305,13356715543684),(312,31721605165),(332,114368),(343,896327230841352891409),(355,17347417013800),(364,1320385537884763464204),(368,2996169743511343652),(369,7931629561520772),(370,16317984118956),(371,33604335282),(372,600638190227451559449),(373,5638851964182024),(376,1921456566119264700936),(394,20218434833929),(395,17418840562348),(401,59088529),(402,8178677569393288),(403,20151465702444),(404,8707201487456450),(405,16317580155052),(406,8989365270595788),(407,7050432593597062),(408,5912986078203382852),(411,8669056259419814),(416,4041639283470139961),(418,3825926647516031552),(421,6767926818665001),(422,24202295128593),(427,81941),(428,50687657),(431,1587452561877381652),(439,4511425704497872571),(446,20079520532996),(447,34291942078),(449,4602378477791957157),(454,6556816276487711),(455,6768202503454263),(460,8950256611160640),(461,66976449),(462,33873248832),(467,50687647),(472,9856648233628182),(477,64078549),(479,34016178336),(484,15348108646925),(511,785105595571998831121),(512,11406618723912196),(513,11406619797654020),(514,28506688165),(519,16798347274957),(520,15696548434117),(521,14595962014340),(522,15695473642116),(523,15696547383940),(524,66450645),(527,6026877271229082641),(528,8950875489104460),(529,30252827289),(536,15833180768905),(539,1588263179654564884),(540,15421656855129),(545,7516303142908367898),(552,16042291978889),(559,31329723048),(563,15970888681608),(566,146062607159184021505996712653974),(572,4566455576962368685),(573,27702433418),(584,11688643994617868),(585,1660038951218717198),(586,1159216066543669387544712),(592,16248049867459),(594,31730014916),(599,2236169731245799711876),(601,66443451),(602,4439752590419635349),(603,1016014860589587770385),(604,2649399901189596528142),(607,16383207118022),(608,14321487285390),(609,16383207117966),(610,16383207115918),(611,16383071587470),(623,4902630614198654984),(628,1126911498020117295633),(631,31998188233),(633,7473339381654148),(635,14252096430607),(641,4042592983527531145),(654,785376304128700459016),(655,11969020535539732),(656,11970670340647444),(657,8916930101606060),(660,16661580728544),(661,28642218681),(662,59091652),(663,66433237),(664,64072388),(665,15696548432533),(667,11547631627283976),(670,4601426640569988762),(671,285798488128400087401924630),(673,4186142944763338760),(680,22279223282185),(682,8811378329097403),(692,2182315359256980497),(704,16386971770940),(708,7786519121491432474),(709,31869474993),(714,17415879103675),(715,17281662946454),(725,23376050819604),(731,8950050333473947),(735,24202299093072),(741,31324459145),(742,27565323921),(752,17280321821380),(754,30256771280),(755,15491466895520),(756,30256771232),(757,30256767136),(758,30255718560),(759,31870799016),(760,4902736579635454472),(761,7011619336587609122),(766,33885114028),(773,34291176167),(777,31870767271),(784,8952248132747318),(796,34276208813),(814,8530729728574633),(819,61182120),(820,13766485398046),(824,1750392832935080982),(827,2328567378978154305690),(828,8425243860378778),(831,3338585781964180612),(848,33885100204),(850,34016178384),(853,14112633700895),(854,17557080868030),(857,15902035250318),(881,2092913038010362900),(886,33215563924),(888,8174891275718697),(893,16448426692233),(894,215893),(919,13237654558633497),(932,7894510565912640),(936,34291943071),(943,2337917169014756448962),(944,66447596),(948,16317161753220),(951,9857681042977288),(952,8949636802314815),(955,34291182830),(956,34291182782),(957,34291178686),(958,34290130110),(959,17557085609150),(975,8600954436118540),(980,201485),(981,17349448419500),(982,7081983121665035268),(983,261619953289292855430646852),(984,7154040715702963204),(985,15696548432516),(986,14664677542548),(987,17488628777086),(988,66450676),(989,114883),(990,208749),(991,8952248669618234),(993,207625),(994,7786378383466204182),(995,32936921749),(997,207629),(1000,207631),(1004,65910944),(1005,221969),(1006,1876493624525727752),(1007,203541),(1008,151333),(1009,8178122433841193),(1012,215833),(1014,59091616),(1015,59087561),(1018,33874049089),(1019,10102389892739120),(1020,221983),(1022,31320526473),(1023,59093152),(1027,19662509981206),(1029,213885),(1033,7448935515048132113),(1034,217897),(1037,4403726887793812140),(1038,34007774905),(1039,2996169743513440806),(1040,33885083813),(1041,181023),(1042,215863),(1043,4511953608862430380),(1044,8918857607128251),(1045,204601),(1046,222011),(1047,66447508),(1049,204605),(1050,8354875116201114),(1051,208745),(1052,2003119425784651268),(1053,17556010027202),(1054,39487557129),(1055,13351211830404),(1056,201541),(1057,11440149518095364),(1058,191301),(1059,207685),(1060,208709),(1063,215881),(1064,217929),(1065,57780890),(1067,213837),(1068,31328406153),(1069,5912387944550011462),(1070,34289608370),(1073,4184979313560670745),(1076,30254924433),(1077,34022746337),(1078,2183831177381321289),(1079,219989),(1080,8954177932292666),(1081,7444104811786046486),(1082,7516303143849202714),(1083,7444245549811274778),(1084,7570346339377648666),(1085,7083676930625537058),(1086,215929),(1087,4295601049061874729),(1088,10068167183053329),(1089,16455824414892),(1094,251872878025808138563233800),(1096,66952887),(1097,1016519721563463126084),(1098,151309),(1100,34291968225),(1102,10106652781723153),(1103,10351841726713381),(1104,31861330085),(1105,13356179985540),(1107,4439367835568378503),(1108,15691170269833),(1109,191337),(1110,1587452352362197524),(1111,32808217236),(1112,10774465837557287),(1113,2106899606564699736713),(1114,7426197619424145464),(1115,10314249611252740),(1116,17419646114477),(1117,22969371630153),(1118,4602555018545043646),(1119,30255718605),(1120,2310120247737570400922),(1121,16455825725612),(1122,13081444705449),(1124,739295614445572338193),(1129,30254925989),(1144,2143357926889411858969),(1154,59091651),(1165,1059843060325487896240260),(1166,14044990863981),(1167,17349176821393),(1171,17344739760237),(1174,5922058382938758),(1225,7048438648984080),(1230,31455777837),(1231,38401764895),(1233,20151466490412),(1239,4041638730347864621),(1241,25952084128),(1243,66447515),(1245,25952349869),(1248,28491950096),(1254,50691225),(1262,2328115997146575047184),(1264,15420849431117),(1265,66443412),(1267,30249680045),(1268,59093151),(1271,8954177921282576),(1274,8954177923366936),(1280,16865848279194),(1281,6415121025106489),(1286,3085761198471752987665),(1287,25952346257),(1292,22967089928777),(1293,16315023723140),(1297,2069391371005626440216),(1305,14595412521561),(1322,31870765705),(1326,66443419),(1330,15691842407049),(1331,20217629527567),(1334,4295746327951757392),(1335,3608800588128596489),(1339,30248877718),(1341,20218434833935),(1342,34011449019),(1344,31317904009),(1345,59093185),(1349,19662107328025),(1350,14595962014368),(1370,17484853329950),(1374,16317309628629),(1375,34006200992),(1376,30256759449),(1377,201523),(1378,6128983214411520585),(1379,8177645701632135),(1380,34291942071),(1381,34291969214),(1382,32941099674),(1386,30251779729),(1388,31186573993),(1389,26676589251076),(1391,29976774701),(1418,17557083487415),(1422,59064474),(1424,47394352671),(1425,6677218756628),(1426,8882501906942100),(1427,28507736741),(1428,16036109831814),(1429,2346562741221358864920),(1431,4582213068229726239),(1432,33886689996),(1436,204661),(1439,3092013497195602152516),(1445,8213379964543113),(1454,4583551327031819807),(1456,30253352593),(1457,7442766772962079761),(1458,32808217284),(1469,17479207797302),(1470,34276204704),(1490,66447520),(1497,5922471102452356),(1523,14183645102673),(1558,20285677914628),(1563,6802699956071049),(1565,2346201817042747686455),(1566,16243745966225),(1567,13351613172868),(1568,53821594),(1571,50672273),(1576,8988400374095521),(1577,1587346799245663240),(1578,17475986571806),(1580,9859944751049745),(1581,2345768479916733255710),(1584,17474107523600),(1586,8882776784849044),(1588,34140111418),(1591,2346201177255962234911),(1593,30256763537),(1597,34016166553),(1599,59085457),(1601,8668505698034838),(1603,27971127435),(1604,3753197108367465481),(1606,66418336),(1607,30255718093),(1608,32140284584),(1609,19257708261896),(1610,15421656838740),(1612,6486037373407781),(1613,15420595675727),(1619,31998184587),(1620,6556962062936210),(1621,4263160532183048),(1622,4402421487757457456),(1624,4401715867710414860),(1625,16929735402134),(1626,16317842282664),(1628,57753739),(1629,82053),(1633,66437845),(1634,66976439),(1637,1921998405724320063501),(1638,17557482739899),(1639,17557482734765),(1641,3807524265697766960),(1643,4295322396969738382),(1645,6362500855786379272),(1646,16315023723157),(1649,17549419704480),(1651,50669713),(1653,34288009915),(1655,4295673070036801702),(1659,1206513730503195504684049),(1663,34291964124),(1665,160001680983323423639778745396241),(1666,16383072345223),(1668,10106235355671569),(1672,17350255041236),(1673,34288008375),(1677,1894190812847936004),(1678,5921439236297348),(1680,17349178923176),(1682,33885112524),(1685,2180901623405970739737),(1690,20080728492548),(1692,16039743163012),(1693,31726066345),(1694,4184979313552273937),(1696,5048292744135714824),(1697,14936870577318),(1703,16241439037969),(1704,17488635873978),(1708,8601641915870372),(1710,31327604873),(1712,3465321331036290591),(1720,13491064803845),(1730,17349179200172),(1735,6203462870114831),(1746,10280714513697284),(1747,14311925762056),(1751,32945576113),(1754,66404491),(1757,144145),(1766,16796599294612),(1785,16317849112744),(1788,2143575159334322085929),(1789,30252831392),(1790,17557215627458),(1791,1749476389053805076),(1793,739186787666307326478),(1795,6203463698489870),(1800,32004480651),(1802,34291962536),(1819,59093200),(1828,15966583967789),(1831,30249676976),(1859,17414535352517),(1930,285798432680011037745097745),(1933,62232741),(1954,2143357926889411858961),(1961,53818516),(1970,66976492),(1971,30249669265),(1976,33885100209),(1991,6203733590430247),(2005,17349448419532),(2011,14319200804929),(2016,2182738192483231761),(2017,8389848203586158),(2019,8880231463292992),(2020,50691241),(2036,4295746327955415102),(2038,13213498393104),(2040,8317831813843536),(2046,16799558127732),(2047,32139233448),(2048,5174290599591316502),(2049,30252810385),(2052,8918308121838765),(2053,8918308121844418),(2054,4565750926103905453),(2056,8918856801299117),(2057,1097289300864635915751974),(2058,33737496714),(2059,34288008379),(2060,30253355662),(2061,16383207117454),(2062,27836912270),(2063,19662106279450),(2064,213845),(2065,26078940292),(2066,34021161147),(2068,66447547),(2069,15489719176334),(2070,34291969262),(2071,16935246204054),(2072,17557488000706),(2073,14663325914246),(2074,57775764),(2075,31870799048),(2078,59091601),(2079,211743),(2080,147217),(2081,53310636),(2082,203557),(2083,26486067365),(2084,199463),(2085,32805857940),(2086,30256766665),(2087,15144361987204),(2088,9432784883685892),(2089,129749),(2090,7588217796536591382),(2091,5174431337616544794),(2092,2346092744527199895056),(2095,3027448872384670765576),(2097,34021172956),(2098,16042292241063),(2099,34290130107),(2100,34022742221),(2101,30645766795),(2103,34291178679),(2104,5590769657777778198),(2105,50689705),(2107,17556679805122),(2108,3811453721503374023194),(2109,4184979313560662545),(2110,211791),(2112,34288008315),(2113,12599330949256),(2115,17418972417218),(2116,5912387943879447048),(2118,7327705999880721),(2119,17419776673986),(2121,14818675486108680),(2122,19662099985433),(2123,19661703626254),(2124,16042560671909),(2125,59091664),(2127,17350252669096),(2128,7367300252774537),(2129,128660),(2132,812721562863855217672),(2133,30254860821),(2134,30256767177),(2135,34016174281),(2136,34291965118),(2137,17484855964200),(2138,59089056),(2139,17350253728940),(2140,34016174240),(2141,16383207119558),(2142,11979535153146388),(2144,29167271566),(2145,66404506),(2146,24262142864398),(2147,17205014639759),(2149,57750549),(2150,57685525),(2151,14595962014345),(2153,15146256009355),(2154,31869475003),(2155,34150109224),(2156,5911824443227778568),(2157,19670831480345),(2158,33618242231),(2159,8883192468707500),(2160,558200063828146558086152),(2161,1533938094001367048),(2163,8881879388569654),(2164,66418324),(2165,1206513730503195102030862),(2166,34290105531),(2167,16313948932745),(2171,25953136816),(2173,34291178707),(2174,14113569838726),(2175,34275423922),(2176,17347414388766),(2177,66976500),(2178,11971017158466116),(2179,4902736167321215502),(2180,7331833062660668),(2183,8881876167344158),(2184,34291942075),(2185,285798432680011037745099286),(2186,30255718603),(2188,997784500822728020500),(2189,7047339142091398),(2190,8954169056608798),(2191,8989227292394679),(2193,8599510254410288),(2194,8952248132759136),(2195,20075359783428),(2196,10103418794548232),(2197,14321487285439),(2198,8878989144768023),(2199,8213862748890262),(2200,7754883077855904),(2201,10878109904407),(2202,17411578094746),(2205,17488607769104),(2206,8952243032473616),(2207,8952244106215448),(2209,17419639823021),(2210,34022726317),(2211,25953919121),(2212,29569924756),(2213,9541847003204100),(2214,57775776),(2215,17554396513470),(2216,8988401584932030),(2217,4277481785309874312),(2219,57767584),(2220,34279881915),(2221,33866957352),(2222,57767572),(2223,17555470255294),(2224,16798722586636),(2225,34011454125),(2226,17338546045470),(2227,57770655),(2228,34022738637),(2229,66439877),(2230,7330466055092269),(2231,34018282664),(2232,98969),(2234,4401716971380695085),(2235,31333140553),(2236,34291142295),(2237,4185825808144715817),(2238,25953917609),(2239,50672276),(2240,14389802781321),(2242,1804118820294498826),(2243,66699456),(2244,8178677567555720),(2245,66968763),(2246,15966582935560),(2247,17414535350916),(2248,3608518558708175368),(2249,7258857692533897),(2251,50687664),(2252,10312046829900804),(2253,17557080868027),(2254,114324),(2255,15146256009364),(2259,48575113),(2260,2272451012076800382084),(2261,9434159951912461),(2262,11565311006345),(2263,34291154097),(2264,8701967509033095),(2265,16247378249876),(2266,16383207119502),(2267,57750661),(2268,19662099984910),(2270,17345793802845),(2271,34157424737),(2272,33881687744),(2273,17475179692568),(2274,17488609853976),(2275,17336666997264),(2276,16317982808109),(2277,8213655246444741),(2278,8952243033534480),(2279,16106311735434),(2280,8989432915544258),(2282,25952346271),(2283,59081375),(2284,3752846776486359593),(2285,5851883828957705),(2286,7046786156089872),(2289,17349179200204),(2290,2143575159334315774473),(2291,59091649),(2292,785159744526801973777),(2293,64073941),(2294,66404511),(2296,11759150042456590),(2297,48581280),(2298,1840989839199308804)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26637,get4 s26637 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26637 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124a131273c9c2273539707b8a15273c9ce4e5568713585b5555cb7667f554765d987d4fdd9365f789ba60053ef26e93b14a0d2824fd80d24fb52830329281539d54653995554c2d54a55787fa54f47171c593093a6c2e282b4cfb33e8e9959ac0ce2b8909e3f49669506cba643a8fe242f941923ac8ea821a39e43256831379d8d548ddce5489d8d59fdca678e84fa7d8567b2fca1bd59dcd0a343978d59bccaa6cc566b86c8331075c1d615954336df81a274e50db436967e50c5417347a01232ea3114b7c0ce03494150c7d2de0c7467b1e28679201cc1e2015253245925100dc02600d5667219a32125cce6a25c437b2b98379464c9a2464462f18b8ec1414c0ba8f24e973a59051596c7128f4437726a8375591cca649d45d77039b1e06b85d5385cf2252c47831e08d59207ce16207563f3c8984158dcf224f9423b5fd823a607563352b867e5c3534f6fe8efd3a2c7ee1fc934d356ce8a356562f275a1190bfc0ca1a482a9062c2fe06255d32608011566d06a34e558b034800155ec01205c55532e7a0f1531cd0252e47a353187a1548c4fa71055137ea9e561029eb93afcb8a3af550f278a17553ecc3e83254eb3ce93e14d2c57a1629349539c7fa54e54e32e28e768b48eca3b18d1a818a3a1531c7b21e79da11e8dd9a1e89db150bc9ae591542b3ce985d41de05a347a0ed269cd6a0049075164c592003418326981810b3c2ce2a3917d199ce3219954275fb8f125fa542366b8a0d432cb422d186e93edcb1e223cb423b141cf2758ae203381660dd8d82275883a8f890c2432909e3ed888e36d81cd501cb222d089454f2c1ba76653533cd95594d3c98e00453472de83522f553434d098123ca980d4d0d80e4d08f1260553434d087365e053433d1980d49dd27658753374cd934279684fe71a534313d84fa731533773f9e8613c9fb54cac40a6d85323145957a692531f21a86dd060cae203581814bdd2f64c784da1379cd14c7e2ea7c452f77999e321399c71390cdce39052e32a28a8e32552df1fb87f225f80114b4d2d24b79c7e13a9cb14b7c4fe1399ef94b4deea72984ee7d852cf80a8ec94b2d4ba86152c772e9c861369c5d3c6cb623c652c330e907137fcb8239e8dfe3b145e717986714afc9ba1fe892125ec97a2b052b32a78a9a19952ab23887554a9c56a07181ae64452977799dd621d9ddd4a3c4ba0034127049877d4a0c0ce531527f3a18dce3bf527732895e549ccf124cd526f620926b2d28b268a152673c18f1258752633cd96251bfd2625848f1e8ad86fe588526385986fe8ad8f2a585525f1ae86b60455257495843210f9e25495def610a9e453dcc69a098a1891c6c71a53f870e544467b49294061a4867a50e4edf843a11e3dc488b2b8909e3f48ede222525330a805e200524b492940a501940d492d24a567868e575524b19f940656852433158512532893649052473d48149490c512202a08e12188d5195cbea195421f108821d48ccb8a253421f011821d330cc4a1218cc148bcb8a2514ac3004a29e35b487364a88722b08ace528522b3cd94a13a2ce863a290768a84caf32b9b65489cf2a5e252230418de1487df7635c9f79486cf4255b4caf32b9ebd485cb222f4520f32a87c9481cc568a9429f0a78d41480db7e1089f0532bc43a77e476b53e8011062c76a062490f2438cae6a651ff311a39547ec8ae86751f713b9a6147bdaa66af8e5268c51e713999b1477c50e00351c33ab9aad467cb362888b1a593880a22a894d289ca2a2898cea3158c11415c4c2003501b1a89056406490f242890d465cc361be518f2cea1f5424c3c20034cff01c848a33f4f9b4248f9a055511f0ec800d446d5d23d095d5445c40e18c959d444c1d668e510f2cf8b1a56650431818f8140cc8ae2534fa301d94353e0cb3e2c68319344c8660454b532d48d11266c87e2664f6f14e8ef13dac9623ccd4f64078fa205b4f272be979132bc9166a2490f2439a912d4cf6e2d48f1632b4f1b2b195893a4cf223ce9869344cb525f18e925f04caf3c097b9064cb8e0644bbf2ef89ca270939d2efd39627697d12edcf4654e4b533db8f263c68f0e6174afb3d198211b8cb8e25346df1b886dd194ce321944adf6589c892b5cad67d18d9a7d24ad735d8d827d04a730339be9201c87e2014a6b4d186f926cce8e8cd499b0149a351edc9ba1ed476720e876509fcb6209f43572b88355171cb72171403700da1f9255c50e41049433379b09249c36a65d48f702e9ae10a2c77a0a2486f5b0801121ac13623d47df25080111f2cae244647b72b2a0bd1ebcb8e898477315f89251d9cac621b45c70db85c51d5cb6288c47531c89ac11d0c2563da472b1388643145800d18fcb8e2e18f65176de463929e4d16fde461089df50dfc37e16f9e221059e7916fc40a0ff9f310dfded27a7842e77f435b0d6837e809844210f9b6d0dfc35a6d89e961119ead0d6c35a0df84121059bb10dfc35a6de84227bd435b103841e1069b8d) (ReplayFast.packedGroup 6 0x33aa05a83b80be5f74d8f153a2bd134dd3a06a9f010b4c1d62d48cea14285223a282d24118c56363873667584d204c859e2849ee264a87c662050471488e8a147a2bd363c1d614796990b4cc3e8e89b09075c2d207597dd277dc8206d9cc10b4d866277a30e1678b52315850a0b449df8c3859e8c381d633ca1ad25dc60a181905d228c02688d46e77bf84de79445c31ef98ed128cb2a123c97621a41d72d481d652a84a230f85c22558b8a8c386e6123850e1f3904650791191b9c50e33a83c6006a39e0f587ce182a049170cb5278d81d5128cb52075850e30f848625582d30f1801a01e81eb87483d5075cb5207586e68c388a217082d212887da27781ea5d149df17088a25a597451b9cd3261942d317088a26ae9745075cb52170a30e2288c3e33a800e34e8d3e56f96b22e281d612887ce8e7874a00c813604c8b4e3ad86e618641d72d48c3e33a8d3e34e8b8a22885c28c389de07581360b48ccd277cb5230f8cea34f88a217089de8c348a38c385a62d4850a170849e1488cea17288a28c38c3e34e8cce86b88ba223922e23b88ea17d99be363968961bc1c20699d51075ccea8e781d61f549df2e3a2ce277a2fe0d8986d277ccea8d681168e789de8c9856563be186646813213456b365e99e213798e1170e30e63b85c25aca1ad63be30e16799ae86b4ddf63b99427c08dde6f1594306f81c26df58ef7208dde6b6504733aa39e04b9429105c4164119e99223cb8a223922d630c73a8168e3638b8c563478a515f7d7de7c38d827c157df3648db67ee504710590466d957bb70b9cbe28d9cd132bccae3bb575b89f94a1498c34e0c2511b49891195d1d7463638dbe7c357477c08d927ec56b31ad84a55a6e1621ce568b7b19e621009f650b4daba0b453973d0a385498cf1e630511b89e93d50ffc3fe7a69f1e7c145c349885c27a6507734a90752f0d11a3d18f4e58448a330f88a24e588c224b8bc1586cc828b74cff151854250a87ce1f5809e33f54335ac9e166df843a7c1542b5d694312adcab68d852031d69865453ce768a24a172198a15026c09a453441748084161049bc9498c5c263b9e153b9c08e5f74a131d686fd076c0725a288c2284810e0769a09369cb223b24bc32638a112c8cb222f04d6f10881e66514cf364a87c66514c8733c8c863b98d6d163c58e49896192d4d94250a8b52169942a2d4859e5a68da6619942a2d4875a1499a263be8e36330569b369986650a8b52149875a689996266886fd369d42a2d494ba5d1a1864f187c21f18da61bf992a5ee903e1f482ba64a903e04588c25a65867619a37e6188f0661758673c48f423ca9865689da267ed8d767ee59a36ae99a1689cd823669fc166fe3b27d659af40f87c67659b261019d8d66ad9aa3d08f2a4f659ab8e393d55eecb524e580be7ff99a1369d9623698c76167a2dd50ae30e7b2873b1ce97ba50a97b55eecf465ee4bbf2758bbd40fd9aa40f9ea966ad9aa101a3b678e59ab6d184026e859a36688d767979ec21019bcd668dec679884066f44da73699fae3669fa9369cda636c9fb5658d9627ec8d767eb59633638da67f059431468b5164ad92a6509f5e1009e59657dd221019d2d652d94a7e788826f0594b21d887a6f2587f61f994a06a9d561029d21652dc5a1029cc5651dd8e765840a772594364a841e1029e3964fcb1e81a4fb318187c60c24caf2c88fb1108c42232b59377569c1a13e9d21108d93610284226d159377969bca1019ebd64adebe77e84367aa58bb7eb9e5613e9cc161fdc7606a9d2d051ce7a02f81455a7cb222f24b532d4969e1ca98ba7c28d9a7c1987e12385521f358ef1019b7d62edf0a8c38d9a7b29f068e0872a31298af1548d5950cd4327204b5361a8b51626c5627e4586b5d187290ffd86a0ff8416796586b77e842e7af538f4e28f2a4e34b535a7872a61a969e2d4872a33d855235a8d620ef8ac11cecf4e1ce57bb3ca97b92d4d69e1ca8b5261ad87e61a4b5361a8cf631d8c4a32f8d6e154855680c8b5161fcc4a7ff4b532d4a28e2d493de36a986a1f39d5a12881ae6f3586b36a8db67ed433b0da81f509ec27a0ce58173c29821377c1c606e9cc11b9c6e637785e95d9c0725d9569f5a79f0a44acd767c341570489129053d50e2a2991d001c14e0018155604c36e801580f3c595755fbc30a85187be3bd57df01180d95f4c77a68957bf1ef83095e4c3720c2578370aa30d5d6d75a6b681a66c053df4f7a39a4f8575b06b81ba70657473b086124f156c301882ca045504711184127af43eb4118699089c3ea08956b35ac9b461119e595acc42e10a9bc9170c5c210a83fe6d956af2198a095aad0727b056a71519ec15a8c86620a42fb0bea0295a7cdaa3649fc15a6c8ba252512b01181a244a569302281b205b512b53d912a05241db02581d95a2c8c25a2568f1568ac14e5c8c24e549cf27689cd089c22600f52533158512532508701790862004f9b01784ee2458f9a49441db076810d5a2cc76)) (q (ReplayFast.packedGroup 6 0x2de8bd22f5813a5b0858632983122a388be51b8b4a3bc80d25d14bbb1ae84ba2ee8f425f397df16b836a5bed6fa61957cf8de8bba21c825a47e99aa2df933e8b24b7f81f910a2768b7d5f2c7261ff57833df97515d9d7665d456eb5ba98225f598060998e2a32aa2255d0d74225c97395d9cf2a5d5575b32a9bde5d1c7ba6e3502b40a8fd55c5e1b60989a11438d0e25d453974e597595c1cf124c145173b0860a145526749996214c6c3724c0947e52b82ca3f6946e7e0949949cd2724cb4b5b4c68f124c44a432b38a41271d6f65c0455f0988b5a271855d37dcdf65c056f747ea1cd3c0d8166074df75c28f025c14cff33f8df55a3c4ee7c043c30f0851557acf1e62a404f1cf804d130c58688343c30f084c2304534f88e8f2e60351fb3cd95e93c2cbba43891fa5d746671998f2e1998f0a5c453274c9a3b94d2cd727ce4f173c796f5199cf165c545df177866547ecf0a5d850db0f9854a4d342c72d882c516dc99643641cb26781c9156c5b615646831359349143c68214348eb23b88e942dcac642d516745991f9449c99644946971a486952efc19e2ef568b1179765580c5f20c25243490964d57acf425c355d30f584e155dcd3269d4f173c5970d49ddd7e7cb8a367d34ee33b891220044b0b580927684495e51dcce4e2b441cb15f814205988e207287723e98b0a5b155133d193e1174c71217450db1fe8ac620e90d9449c7fa2d8912553cc76e8ac50e7238883a26590e642a891d52ac2e250654332228fe54fdcf065fe4e173859459449c83a44951533d191514f2c7fa55497e126fc0ce26f53872e9826e389a0024cf51533ca8f125f24f6f3db94ae3c194b1440d77a3c497713b8c77a3564c8b3228f2a3c197c5322cc8a5f247073b88705411d09e0604f6f3ca8f1252d4ed34f98f064f84df755b8def3c1957135bcf2a3c4984533fcf123ca957533ccf2a3c497fd332d45a3ca945d322cf125f0465f1978945309c0a28154be315f8bdf440a0822b0430f7bb9f763689f7109ec2e609e802e0c3427b0b9830e228801602582792d4c9fe2524ac326d8be12aac9ca275976928ecb6a0b889d11a5c2921a586865b44a131518de125cc0d628e48077689c4606e9b291d4d4c263795ad1c8db224f29c3d1c1c70661d96d91c7c55a4e443370b889720cd455b156930d1c1c7521c1471754e80ce4c447071c794f11b9cdee4d045b71c887150d1c9ca3438345156c72e4da41c306d81c26b1453f06f9c1514ac696492447b2de835253b8a922f344772de83528608bcd11cc47203280d251a44734e880d64bf442f537940d105d2de57a433b74981a271941d72198cc902cc1d615180b10b4d94a41141938db819102cc1d614682d21ce84160b48a0650a84720758b528c380b23159152347833a63042d311c841607582d2619852a1d6809e1f387d6496854a5fb42d30758b5211d84721cda1ae105911a50a809e0b4854a33f842e15087ce1f5925a0b0a35a11e8b8a34c892e00383d65ac8e822aa447b64f942111cc47a1ce81d611c847a14ac41650a99a911ec1d611ea30e1528542858447b0758472105853e105873650a911910bda5e679842e65f447311c852911dc4762d48c26075447711d81d611e846e105853f50a8a0511dc1d611d846e14ac5421f340b32ec81d61cd8e768bc852a46397d28168bc25e08a8e50c809e02c452b39d87360758b52337855a0ce8ef202f8bc238e8df650c441710581d614f85b6169852a5a645b78c385a614fc1d6105853e16d85425a645b78c3853f07585428a3441715281d50ffc6e672f43cb01488050cecc8a35a968d075c3ca1ce833a39d84160f281d62d483fe1c18a1216d8bc235a9c2a14f8d322838a0661f9511284cb52075833a0f2841639d83fe1c1978235b8bc11c1ccde14487063db43ff10583ca0ce8b520758cde5e08bc20ff8c5635a8d620048edd105c3ca1ce841614981d5250cd6a00498ad105c3ca0ce81d62d48d6a2508a062848a0e1054a133588d6a3378d261548ac1281ca063d09fd9281d3863d193d5250c1d60ce8d6a3588b5233789421548ac202f8ed1250c1d60ce8d6235a8b5233785522b08d262819205143d4561a396cd0f2c33a2d481d61cd875a35a8d620f2850e16785962508cf2284450f2d481d60ce875a35a8d620f29f922f7441715582d10f2ccde3158ac10cec33a8c3841662681d50ced3f68c384160ce83ca12287ce15481d50f2e30e10593f614383c92aacaaa413450f0ce98662d481d63378c3e31da06e230850e3b7433b4fda30e50a833a44653f78c3859e10550477ea9bc621f9f993b4ced236f8db27c14ed37c08db67ea4b6f5f393f5134dc767319ada2669cbd105cb52075992286b85260ff8c5610580723b442d30b4986e13449df2e3a33d1fcc2e62db450f1fb87f257442d32779c19075cb5233a81d60b4904667594aa143875a31c8efa38d86b62f7c6fe2f783fd52ac75a6775047075969a15381d60b48b521ce8e8a) (ReplayFast.packedGroup 6 0x36e9ff116acd9236a9ff5165d0526fc85e26d3455f1579c1213f9d29157c4f613c9c25145c51613d84f2712451770d84fe764442b70e9c421369c35039c5261488e89013c04e16b80e650743b32c7a2990d9c18655e42a73a1a1b908ecbbe27393ee4e7404f1ae804d05cd13a545404f15780e64dd842a0aa823a0d89396098859682988722e9911a2e4817201380e61e288be0d985aa8be83b255d870a1d78e023839a7634782a661897524b6984a606a1b638a8e6a1eb892a44e8a1a2d88ff23e283e660d84c220d84aa237969689542a73c782a50d9d3960aa911a86b86860d98a8505cc6ba05c842a15782a905cc6ba10a804e16580e6446a0a608e83623d0939621c8f7e09882e24dd96ba8928c4205c95161a3a1ae3f9915a0ec851505cc1720b88f7d0d9c0c60d948bf3c597011ffcb8280647af84788f11d7e0c66ac4743894a371089c2268d445971ae85951c5c6ae2d546bb0dc8239171cf1e609459710a9865157c0e6165a3a9145c22a412a0e218544c32e98e9a54544bb03a958d013c0e6013447347e89c510ac0e631c44171c995650cae2763b4423b16582390c4c9d6130423b1f680e708e80e60da99ce183974908ec23a0d3a3da03942a70a9976108ec6b608e42ab57a95690a9d4b260882a65c4423b0c486ba039842a08e82aa0dc8fda1dfa1722bd88be5b09d0e3348b5a4a09bea4c28f1253942ab08e831255a831257a823b10a83121ae80e60ca823a0dc8fda1dfa1722bd88be5b082aa1658416431940d105e31a3c484150aac0e674382aa11c85968c642ab3298f1269e96567a2947108ec31286b86ba0c4832a12e82da14580e619d823a61894a21cb826286d80ca1ff8fe66128fd20aa8abe297423b1ae83120ca84ba0b685160b8823a4e5451710a867686b83673d08f1e52c855e608432b0c486ba03985160dc8fda1dfa1720ca93822bd88be5b09d0e49c85c649c93265c18f124ef93aa0358365171c47233f45170c4911910ac0e634c832a1f185150cad26e03943131cd80e50b6d8d25e042a759086990a0cf0a438423b1a996ba05cc26262c82da0ca40e7039a3ae039834e619875e4e940e71a980e60a08172039823a47ea3ce5c0423b039a3ce05ca20212e86ba05c82a689980e619d8312617975e4f89bfe4cf822a3f9a07e3f4910a03c869a08e431312e86ba05c82a689980e62e186760c4933e1ad8fe63f4842a4f5961203c812a5fc8abe2958742165932110ad33e2b68b5e2dfa38d0c4c25a5d442a748a94ad05cc0e605c828309599cd05cc0e68f396f6039a3ce3d0a21e1ad8f4205c84ba3ca82664f69a065d5417f095830905cc6ba3d08f2a52940e71ae84ba19d86b62ee83121c585ae0da99ce249822a181987a10a80e60a081725c040e708a842a8998172039956105cc23e08a8b7a63f85c648f99720c595460b78b4605f817207d820202e89920a9960a578a1c657b42a71eb8a122b382a63f590a22798b6225c89ee39997f5284d7ea483982927bca1a2b382a63f28fce3f5a0424288a3e4f289e760181825f547af5d0974d039c42a21c984a58497526178a1a2d980e65fc80d632a89720a9981a3f587ae27990a2264a11260d40e76178e664b69612039981a69089ee3f282a602e8a1207d49ef0b88ba681f955243ba12e60d88de27b40e72e389fa039442b503949652898fe1718cce51a947a5468caa26e87fa3ee9f2a10a9e751c5c3122ee86b61ae84ba19d8b0a1c5961e55b975e4f898525f294ad2c2c6b612e86764d8970250e96fe5af95a253f87fe1c293cd1c5c3122ee86ba1ad84ba19da2662a183722de8bd22f5813a5b08a8e22f8b0a53493fa4c48dee1c58cd21619bca6e38ea61ee9c0a3bc8b4a5004b0b1ad83722de8bd62f488be2af96c204e84ba19d8b0a35b8596431d4de8c64d6f11ca15235b4cff33f938135bd66e5ce4b0b51287262c24cff4ed93a24c983652c2d40e4bf85864978472333975a51a4a874f594a261296125d497ca55843133ca83121ae99ce181987a16b823e08a89260da86b619d87d62a18b7a63f923e1918bd6519899205c875a07d8f6e02e8cfe35b9a823f590a22c28f1206097fd2a1d7de0c4cbba1ad86ba0c489c60dc8b7a2f48bd604e96c23ca88be59196e656990c650f43132ee86ba1ad83123ca95664c594d64ff83722de8bd22f596c2032858632988be2a143133898bba1ae86b612e867609b83123ca931a1ae8bba389826e0c48f2a4cc822a47898820b786762b9915a1c293a716587d54ccc6ba2ee8e2609b83121ad84ba19d8f2a0c2931b0dc97564f6984e5f29615478c6ba2ee8e2609b83121ad91e258593322de8bd22f5813a5b088be591a0f657951e31ae8bba389826e0c484ba19d8ca6478931a61351e31ad8b7a2f48bd604e96c222f951a69e93ba47893a54c6d7665f293d90c4c6b60c4822a3ca94a64c09412526931a0dc8b7a2f5813a3298a1a2b289e2264946e78a94890c4cf6e1ad8f2a52993025048372))) (q (q (ReplayFast.packedGroup 6 0x381ea0518cba13c84e61e48272378863a0b09d8918ec88e013800e07a8639223c04e00381ea1388cea32f4793013800e07a8cba13984f21529e2e0518d82724463b8d6903a57441475868cce334804e0038cba13c81ea1399df21388c3e65b8cea1e48d3e2e281461f39e121cf841a4139b3e3ad88c222e888d051c1ea013800e1388cea30f8d3e2e28cba13c84e677c87361e48146574a39e8129e1a17d9e0e18e85c322f8f16310414765b804e00384e233a8c3e34f8b8a04c812e04d8b4e05185c21594cd3013800e07a84e20138c0d32fc04e0da98ed32ec04e00381ea1388cea02c8c73013837263b4c0370e84ea71241eb0138c0231783c6006861207a93c5304c3d64b34c0f3338fde65a4c030138ec231583c601e905d2b7cc022b784e613a9cea7428a3670c4adf49d84fe2b74c0b3f78d3d300d95a5ee84ee7619fa228d9fc52fde38a4fa47ff33d8381004c0121ff422700482250f0c0120f0418f004818d2efc0124364bbb0048d8d051c0120514b7f004a2bd0bec0120be4b6700494151e0c0121e0418b00481892d7c0125384b5b00490752d5c0123b74b270048d59194c0121944b1f0048ebd05dc01205d4b0b004a10d26cc01226c44c700484c52afc01288f4a87004a06103bc01203b4a73004999d297c0124514a570048cb9294c0128474a3f004a065236c01283b48930049bf91edc012827477f004a0451c5c01223642f700482f510cc01280543830048c1100fc01200f40d71c58382801843260880d63ca9825035c77e1c5838280184326088ca2273954a623948209890d24d08ac6286a1727b3899227c95f660280d68708e261ed96f110cc77e434838280187164d08ac628698fe623843285c9ece26489f23c4947a57b96ea1edc5a64d944330e0a0061c58f0610c47172248f121df838228f8716426889232890b620e8f2a62387b652d948e27ca1711edc77e0e08a3e1c5909a2248ca242d883a1ed80d61919ece58148930e0877e013800e3438a3e1c5909a2248646610912620e8d8242d48930e0871642f909a1fe8ac626e988e45d86465219ece57f8caa03588911c5e0421c54a3f1df90d228f985662390d2525864660a9ece45d960a41190c128fc77e26e89ce0e090d26238ca23c4949e55782621919ece60c960e035869e1ab87c91dfd8fe43494261df98fe33c877e63f93f65fd477f2738b7a63f83828018baa013877e85c8a822af89f22918a525f897d65fe973a54e8e6a0b88a3d294c38280198fe2948f125f64a530e0a17227c98fe2948f125f94a5301383828018baa1df8a8229198fe2af89ce2de8f125cf953e0b88a3e398904e3b24a3f2388b9e2d88a1a43c8dfa0c2831608aa17a4db4a133609bc910ccf12607440328484f610c9bb61009b7110cc4321019eb1284ca3e284841a27b9e49284ca127814a3f6d58a1313f9ace713841a715484362e884213d84fe71946671998df527bc4f613f9c55279c52613849af51194a521bc132620484379f84f273c451714595211fbc87e08747eb15181f51f7cd0e34296ed1ecc25a5d9474366399922d347334f0873226b89b64ec47334f093ae27698011b9d26a003468b0dca171039c2628dc87423f987b2849402f2de83528a4402341f80130048c0a3038c022fd920a29440130048f3a004802e3fa401300b868a4a7804e0048f7600b8c0a2fd89ed004c68a00b802247580124a7804e0038c0e2fd8e1a3028d464ae81424939d09008c86e3dd40133dd8012191868a00b91d64a7804e00392e63dd80223028bf634e87de49392ba05080e66a783c6393847e72c468b1cc868a3ca804e0038d0a3028bf600b8d3a3dd80121fa8c021b989f256a838232f92964ab46e73dd87de1b9804e00391ce0508ea6732468b1cc868a4a6473327987321fb8f2a4ad47ef1fb8f751cccf7600b8c0a2fd8732210804e27bcd3a1f7484321092b51ccc7324a649e72798f2a4a649e72fd802e23e8c0a34d8c0e386804e003923a7f186f62fd802e23e8c0a34d8f7621b804e0038c0e2fd802e386802274280e605083c683991b11b9c6e64ad49cf0b9835258e47ef0048c0e1fb8bf6269950d1dacb76826402f1da8c023038bf63028a520048b7682680221fb802e191806204289ce279950e2788d6a27b92ae473962e47c49ef3c48f464a849e74ad8f464a249cf0048c0a2fd804e0dca16a2788d3e271d4ba58e476b0048c0a3038c022fd88fa2948b768268cbe19180621da89c6013837234f92c91dacc023038bf63028a520048b768268062008802e191810a1da87ea3d18f224ab91ce49e91f24b592f226e87fa0338ea26f092121ea943204649c7008802e04287ea4a692924a191ea46e8ca21fe8a71039c00e03984e125ccb462c989f6251492b0d981f5249c76e87f45af15a85ae17848f32e0a021237cd763609fdd21cdede1019c011ebca0a35246bb1ae9f327d08d7a7d146bb1ae8d9e3619f491aed34a7cd45e35368d9636b9ff516bcd8a) (ReplayFast.packedGroup 6 0x69147332cf8b1a0c58b3628b8372283818e50846b32cf8b1a280873a0da831519bc51e1f4462f6789a0213f98cd170cdae325457307689166a58eae69341db6388eae645411f2cf8b1a0c68b362c689521708a2a2a58a823b7811e2348cea295411f17086121818ede15c824617e807a27d89fa23e886628b81da5a280ea494803e04789822558e9e186862e67c9a0e67699d267e8c320178dca39488024228df118bc4e66939a6e64b8c32069a309186ca9a2a7866a64598da63398d6631990218c8e5215f9361170c57227d8b362c6804e2548c421ce45732cd8b1a251419710b8d1a31c873615c8eb610b8b8e013800a0658e6a1f3803637d874a15080b218088f217084e6669419715ca2e23ad842e2e3a2ce346804e1e2856a169859e0f58e2a148852614782ee065861915cc572013862e1ac9ab115cc42e2e3804e15c95be05188f237d8e7a1f3874a6ac457310b936e62087c2349804e18b8b1e16983d6146852615c8c7e653842e4db98821f083620dc856a8818b8e8b3878a186c61a0aa911a4e582da1bf80c603297162f79839186c61a0aa911a4e582da03180ca2f79835186d32e503961205894d115cc66e6ac442f0138cea15c85221728d2e78d9b5e2c58ce638a8c7232fa05231485260d887c60f5851a1cc9422176859e8d688ce000859610b457378d804e33a861a15c8b928e48c4e1d787cd23cce4e5ac461b15c8cea01388f234a8c5631387ce1d2861915cc6b63ed8fba2e48572183a04915cccea3ee8c720138fa638a80b20d88cbe1cd83d604ba35a8e48c3e724a1ae15c91193f3c54a3784fbb34b804d3edc04e3e995be34b8fab8518b92874831a2cf8df53e9ccea0138c5607a8d293e2c37202c4f7f5248f425254c2730987c61764e4f63384da62f45db1138d8a13c85da3938e5a7a34c27309804d1b6df0213c9e21186c61a1b69ab13ddc4da7184e4758586f656e475f814874a1d7466f38f866e3254327112832517acd9e3618e45088c22217a4733264873280d82393d7cf160f14f5707a89553cfda3210799c13c7ddbe76b84fe70f4f1701e83091a8cd6e2d340b72a78a9628b80b50f3c6360f386a13c2dfb66f3844a7d84ef70c2988201b877d3b7cc5601e83c53b4c7c61454e4b3be8ef62a3921527bc9ee59f4e477419fc213c9e91339cd2e3398fb6374cc4e8e44d8b3629d023939cad362ce4a3cf4c274bd8e4a7244bc36e48b9f13f9ad1124cf5e39184912b0ccea3158d2927bc9ee72c84f2792444f1139f5e3929f69261cdf614548eb100903d157c55e64d457315c88ea714843a6b448eb13c9d1e0689b3d1d8c6921d846ff1bf8bc11ffc9964aa476b23a804d1cbc06a8934697362804d19ecdd20e044932e790e50cdc72e0cd41db12481d9190c0ce599452b14a867a492869651640b702d803d14fd9c26728eae66c43b72ce8b361da91c269641b707180661ff81b66be424f0ed8641070c1c600081b60709af9071c53e071423f093823e00f442b261842a1399681261c42a76784f2762498308f824e00845e704b802229785e5228dcf213a9c8d20fc98a2618a8a88a47ff07092a6019476b6aa9aa62d341c34a981c11a0cc761ff465f2dc8866067829223989e258b865e0258c25053c0ce098819e1a0883e3c8814e2d79841053c8662ea819e0a488e6278814e647962e2a088a22ca85e1074c2621da9772073979a074978a248c8e6053991e2788a8a1558981074c9d6033857e34381420748faa3eb90ae3f492be248833285597a91dac76a3f7979a072978920fcac23e9a07e83e883d044c86604446bb2248efd109c4266e341b706d81aa6b4453f06c86b9071d912071853d3afe3326d24e9b4958e9a10e9e1125ec93a460456315889793a8ce3a19c4e9b111925533dc8da83346bb4a999120689c8d178ccf64ce45af1ae85ae36885e13a2cc960e047932a19131135c4d61e44c0b1358c09304c4d63044c0f1358c0d3a1c4d63d548f31359679003c8f20034e6b13595d1004c012003404f013800d2fec4d62fe4e2b13598ed389d14e00348eb13588e9386c4d646142fb13582f92d9cb660034e0b13595992d6cb5a0034dfb8a2800d195c4d61954df7135904d37bc4d66c2429f135829d0f5c4d60f54cef1358ced172c4d6172462f135862d36bc4d64414d9713594c9363c4d640d4d8b135a39d35bc4d680a4d5b135a16d351e2c60034d4356c800d29cca720034d3f13595010e8c4d60e8495f257800d34ec4d68234d33135a085348cd220034d1f347800d144c51200343b70ed800d141c506003450b142800d12fc4be00343c713583c5166c59a0034d2f1358d4134ac4d63514cff34b800d33ccd2a0034cd31358d3932ed1720034c4334c800d291e2d638296c905dc1760c743c30f0800d22fdcba72192c613a9e36737488f1c48fee4034793814896631391064638a4518ed44a1bd94ad138d85e1bd9751051c1ea013800e1388cea63b8372051873686b41478cb804e)) (q (ReplayFast.packedGroup 6 0x1498e49133c37210b8b722f48a8e1d68efa14987d5118c75a117c3721f444572b58db616a43db184a1450edc8f25ac84e613c996d0dec0ce1f243430328bdd0cfc6f2174432b3ce95110b2d2fe0b28f2a4c042cb4bf82ca3d192f90b2c11e1cd9305076c22a851411f0478f223c49389047ced60ca8ed6446811e0dc804e0768d1a38a41db0dc89c5047c37210b89c503fc1da0b2a2e207680fe3cd91d103fc33e46a811e47681da03f919a2b68a1e1f9834246da22246b9386472433f076833e0b2c2ca46d433f04791da564833e47440ff03f91b60d0c1da0b2cf4a47240ff46891ca076834203f41db47281da3d191b5076d1c61f88a1e1f981da46a874e47291a22e9833e47498f61a2a3ce56482ca466899251991da46f82623888ca229f433f3ca91c9076d1c61f88a1e1f98b7a0dc91ca8f393822b2811e476833e56091a246682ca85a8ba60de91be2649096198411f3c491c903fcf2e47440b72cf8b1a0c6807a288802220280b603f8b362c689524d081da28b811e07c8a0a0638b3603f8b1a2888022202895202d93420768a0a2a5852626341db24398f2642890663e40ff14480fe3e040b702d8f81047cb3e2c6831502dc0b614480ff3b784561218a962a68a261498c9502dc53e02d9a1a2c68b3e698831a14699c24109a321418612118863214985226ad993a31b80920f69012561916214786ca69f40b714685061178f822a68a9e410866a2cd8b1a288802220289522cf8b3a02d80fe047861218c8ece07684fe693989224596de5bb887e1cc83b5076ca22008880a63c81da5bb87fa5b9445f3e08a9a2a7904219a8b362c68a22008880a2548b3a12086123b3850634f811e186846213f8eae170411f63684fe68740ff68584fe63540b766c84fe631402315c811e02d914204780b634e804e0088e9e28880fe59340b70478082318845e16084861208a2a2a58a9a148852602d8c961338381160c582117811e288964e187919e12c461f2cd8b1a40c45830088e9e255446364584fe6af445f0088a22047964e2a58a82115846211788d624d85820138f821ac86120769909160ca22047964e1188a962a0845e23589f60088e9e1ce4023443802215cc11e288964e2cf86067a94023008853f17e8f8112ed6d61a3945d008c0224778a22047964e2ce802232e804e03fcb362c6894e27d8739008c53e15a80221ac857213a98e1008c11e187822a2a68d3a14f8082288964e31887f628b8a962a78a8224d8a2632d88d612e80fe117802219a8c9680e862e1a0858218c9a1613998d51a0da1e13998d918bd1e663145833a1857a15f93824d693561a2942e4d7457315a86b2642453f0478b3a2888a962a68a9e2c68a8214f857234e862e49087321158ece68c9a1a47b866a16099c118bc11e14f857234e83fa2199a0e67699d26808dca2898c6632d99fa3948c1a32c915637c457314191de680453f14f9a1e676850613f98d914fcb3a2c68d023b38a22047964e3188a962a68a9e2a0853e34e85721cc8d9611588d619a89f617084fe02c45c364598d66408682631458318c970d15ccd0218b453f340853e0138b3a2c68ece04785064679a0e67e8e525f0453f14187aa678411f219811e3e0860618485c2013911e1d788ca22f896a14f99f2891857224598cd15cd78e57c8692091947d14fc8660478f821818612170911e1d788ca22f896a34090922cf8a2a2c6858215c844210383b614f8c82415838115cc58222f85c2447804e3e08612047879a15c95c51e6c582219811e3e0860618485c2447875e23288be25a87a61e69a4e6918c2a15c81da4218122153992d160c8660478f821818612170911e1d788ca22f896a013886626087a669398e22458581260cd025e395da110843e26098f26a3989e230890d260c90624598fa64088c261c496b0139a1e6769a2a68f8eae63689165e3858357c85823e648cb1708f821848b3a2c691de3b348bf3e085fa1818a9a2a788be64192b122fc75e1709092447804e3e085fa181807a4779a626809a3268687a622f911667048bf28a87df28b895d1d7c5c2141468318c8e525c3461b6939a6e6879a5a63899b22458e5210795ed170cf8217e86121818a962a085c21cc88d249485c22a08a963e0860618485fa1cc88d2120811e186868213f9a4e69b9a1e6968916394851a57b841e66c46833e0860618485fa170873214686811cccc4a36346833e0860668c85fa68699c218c8a9a2a7866a1848a962a088d247b9aa61208f3e568461b3e086122ce8b1a3b385c217e86060478a9a2a798d6636990a146866a63186321f745c33e085c23b786b2638990a13a98cd170ca9a2a08f8218186121a08a9623485fa04783be03f845e18686b21708a251acc6b247d99e11acc4e613f9a011a0cf8217e861201e811e2ce8a2a2a58a9a2a78b1a2a08d3e312868223283c678d846225a8a563b386b22ce8a9a1cc873a2738eee1d784ce02d475f2cf8b3a153a18e1c199ea22f84e6) (ReplayFast.packedGroup 6 0x136a2d91dadb3e13c9ad11b6ccea356843710d861256f8eba0ed8eb637d8b2a1b686021da46db18483b63ad95be3ae8df631389b202f44db1b684da1399c6510dccea374423b2a6843505dcb6e05d8239133c73a38387ca1ee8c065ed873a8c38e767b28cde20c8eee13397a91f2c7828c347bb8c388da1cea30e39d8a863bb44cf54b8e762e48ec67b28c4e2ec8a9a38d8e3a23684325b4906a3a5978a09b82de13389c2338479f0dc963916fc72a1f1925a23a443b6a79341107c41e10e44533a6845110ee2f610e932a6d0443b10e85bd1e6dbb66ea89166b547730168ebd1d7d97228f83091d5cc4e1b7474f0338bdd16acb7616a46df33a8cd11a8cc2601346971b786a104dcbee1a5813204d86de2d3875a6a846af4328d311aac4e66bb467313a8b9d190c6427739daa1399c49190c64213f8c01190dd9e13b9c4118bc36a62045f74e08f7e058935109ecc1e09e44372a58a2a3a2441f8bd8436107457373c9cee35c9cf514ed21e7dc44536ec99326d0444b14687e90ddd8b652f43370cd8d9e3619e910cdde7e35c9e810cbc8da3bf42a37bc9ef621f9b7909ec87e31a857232c4233236822f2508eed085ca5e3a841db35d8d827a141d32a78449053ca5e19c40e740a845102fe30e02f80e60188e15039e30e02f80e60538c8a5f1978a3f79812440811e273952e07481ce3519799053c0e68c380be3c88afa05389ce55c414f02fa30e60496363c88fde5fe8e9205381ce351963d039e30e02f88fa0768f223a48b760859636272858a08b97fa2bda09a4f4963e55c88e2072816609882326158b6203997620b88bde596896e5b189d202e962235d90aa398891e3b290d61fd8e022d940e76158ace2bd93d255c82622dd82f2259a0528db8e028c7827a1e78692039962202e8b6509ecb7637982f28658dc508cc0be8c399863a4422f02fa30e3a48f2208b9986615422f02fa30e0859636033886616289ca3a48b7623e829228c87fa743827a08b9efe7c99b861ea8796850a1c67bc9f161aa822a18b422f3c88292085963616280ce23e8e922198a32743827a0d495721fe89ca4ba92ee08b9bc21ea888a6ea8fe604685f65d8422f1fe88660a4811612783fa125848208b879e1ea9f9e7e28d8214e9fa508bc2621fe80ce16289ca8719f7e7019e3e08b8232327845a56d427b1fe8866769966677181161ea849676d42173c8836e63f864681e97fa58f98561ab8765076e30e2de80be5f18292085811e076952e0d48fda04e97aa440827a19042178c38b7a02f97c6322836e63f864681e91025e697aa35483165319125076e30e2de80be5f18c8a07489ca085979a82691020a88b060cd97aa1fe832e37990d6814972e86d8fe607696690cbc0ce0988f1a0cb90ce08aa07e874a1b65cb42a38c38b7a02f8c8a5f181d2085979a82691022728ba20a883762598eca5cb8e6286d8fe222183365ea437702fa30e32297c607489ca2de82165e6a09a44082a22e88d020cd97aa28687fa2d8891e42aa07e43b8eda84a43378c3998632242a32de82de0b8972e2598d020c6822a1d599865ea4217272826223e81660cd972e2598cf286a40bf4548f123d1a30e2dd80be3608db23968ca2395977a2bda09a3f798e65e88f264e488e201893d2518953609882a2866896d02fc0be8c391520858dfa31086e63f79ea63b083a62c842178c38f463c491523c98216160836e86194c61d742173c48f468c382162739535085cf123c98f461e697b28c3806251889ca02f91522dd8262085a09a44080ce1fe87720b142173c989ca5ec8b6228680625188b765e888e20dd977a2bd87ba3478cf22d58bfe085869e1a395de5b68cb635042175ec8a1a3c98b6227297a223887ba0dd977a2b9821602e80ca5778b6666e874d1eec9663b2973639894a91e6e30e66191511d3c8e22b9a2ba417831a5cd8de60b791925b18a7645a42175e88166629928e5cd40bf8c391522dd8f463c480be379874e3c98d0e27395361d7939205089ca07297a2826910208599865ec475f8c38f463c4836e63f864681e830a44097a25ec822a1ff474f3d1a30e3f791023c48062273981251895364e4865e07397a102fe30e3d18f1245480be3f7910201889ce4179812518953608a93920d5874d02fe30e4358e825cd8e7e3b0a3923c980be315a30e2dd9c9214785da4db8316417836e16085f20509ca28b086ca736474f19797a11ccd1523a48c891c7c59a24a471b7389cda35c9cdd1b6c6da72346b326d89d65db468b33788d91a0cb7a8ae43db2fb93390c7ceca0f68ec1063c18e0c7455b156a0b21c7466b3a08d6d198d76a268976d18cc1b206a9aee13d9acd18bc7f20c644cb1328cf5187c8da3bb45f781482f217d851e89a461b2e3a365170cb9216ac96630445830479391112d98219c8705107c41e1129b3915cc87e44b91364208f862a881423b944cf133871a54b87265b444cf1c6972d118c462133853f1819791133c4ce1ca84621ee87c6)))) (q (q (q (ReplayFast.packedGroup 6 0x5be40d70138462035404f04d81321f180fa1ca8cea10b815e01380b2002834e0bc8b8e0c686da81492f637b8ea61a88149057c37204cc15e0588b92013800a30481321e74163057957e04d415f057800a1cf87d614999d6619415f5418a8205740378ab8035057cb7a2ea80fa013879e8ab8b4a261413705a8162002a1ee04d815d05ac162002851e87b4137058800a04d8965058dc9e147845d04dc0fa0588baa10b8b7205a81360138462211859e3f78bfa6f981161d5851a176841e499413701387ce0ed81361b7416b10b81623468c71058c00a058873e1f44163002842e0138b8e0bc831a0588e8281486da1f0860217341630588009057d866149a02d051c43687440fb03e837205181ea002815e058d8661d1a02e14987cd057c14600280fa07a87be17b82f21ba8e8e619414b6178d5655b40fb03e853e1f4851e1f640fb0518f5601381ea00280fa8f999c68b88f1e199858e1a18bf5051df921cf82ae00240db7578d8275540c775a8d82759403721b83d5002c036167800a3d580c500dc0c610b800a315803605a8bfe25d81ea82987ce1f6834e0da83620ee8d1a2e3804e0f58d3215485421cd9c2248d8a5612c80ba4e5911a0b682aa0588be20524037031800a10b804e48087ce18180360f5400b031842e01383d604c862e2e3831600280da0ed8df68b3a2e20578e7606586b61a987be051911a4e582aa4b181625ae415f01380c6036842e0f5813218b800a2e383b600680268b88cee1b78bfa04d87ce7e486fe1a983f648840db031842e2e3804e33a83d6146a2e216785a604ca35a0c580da02c87c637b841e8ad8e45031c216083804e8b880c61ad815e1ca860a1818d3a298830a4988ade0da938217d8439057c0c601387c63ec8515031c27616982768b88216083825a167856a02c804e1e286f6057a38a4f7858e032827a19b834e031934d09ec69a05099b5057c0b201386f61d687d28ad99aa0d3921a3d082e218e8162032981e2f78f72057983d031c0c6171427750787ce1f6834e1c2a2e2085820e1e2875a4d382824f7a38a3d080c654583ea3c0423708d968e730423713f88a1087df361399cf1085d86a2e494ba67f804e170851a16785a6009a1864f181ea16fa1ad083c04e08382162e4986a52e85c23b2859e169851a009a146861961207a85bd085c20e013985e1388d0a011420f087820e147859e149939a07a82162df9865085c04e3ec81ea1498c4a3179ffa1138d8a7e189ae39184fe3609a55083c21e8b88f2a3c4823625d86061a982161ec84724988416083423701387ce4b4874a1d6970a1a39395087c04e1ca851e16785a6146821e4e694ba170a35a86180b21bf87c6100421f013851e4e68ed2167804e14780b21bf89ae1a789ed085c6065ef420f01380b208384fe1399f21083dcba72184ea737416b2e28a5205a8e023b1416b2948432834414b60d8f1260e40ff1d4965e0dd40db62087c6065408b57095c6573912657240870bc906a33d407326588e220e8a1a2d887fa12440571de8215011c82a01180b20158b7a67f84624e380b20158b7a67f804620a8329015c14a02f40470159f0a0119d5a0699cc9011c0461559fc1015c0461499fc1011c0463649f09011c0da20a85060119bce12088be5a1404777380da1469ec2141882a3e296861219fb601c9fa20208c6273280461f98085011dcca1469ec201188fa1488055021c52208781a27564073036850620a8f8a5a184867ed847e7d8851a7b080467328e5a09e40570559d59011c3fa20a804601588be5a18506036405701180da14183fa20a96863e28fb23d78c4a3c240477c280da20a80466f380567d884421039fb67b08d3e5a28ffa320854209d85de0f0405703680466f380721f29d5a7c29cca06983fa20a808a18185ee7619f52083839201581a603f81228288f923ef8f6208d80860a48105022c60a0fe882a1818d3a2b78a624e040471f29d5a7c29cca06983fa0368d4e20a808a10f844610480467d89fb67b08c4a3208542835860605a83c615b82fa00596521a9962a160416b76187ca7569cca04880da353804e4a390560e085ee7e5882a03f9f520e4820e3d68f9e05a8322156927e42e47cb2229bce14887ca7c2488b0fe80da20a807268e806202c40db2229f0a14880d9222c56a1ca46971a58565221c06a41c48332589691052c0b20dc9dcd036dd5a7979cca1ca814a20c9bce02281a2016812220a851a7b0840622194f6256901e3e180da2198a0a23e815520cc72a20c849e6ae48331ca9e5e7ed8832102888920cc72a146883122fc82a5b080b120cde5e7ed8c22732805a5aa414b3538b0220c9bce7569cca7eb81aa258805a048851a7b0809205b8f9e3d488be7e8890a05248bf1fa90b120cdd5a7eb9cca06a81227eb8832101888920cdd5a20c888b1469ec1221c0923cc48330248f6920addce1ffc36e02c47eb84d80b11f9c86621f882a7e847cb10496a51eece8e2dd90d667f8c4e26c44db) (ReplayFast.packedGroup 6 0x24b8b2a25543db82681250b5cfc20b543676c99dca21f9dc5089db7e1769f0507ddb7e13b9ad9053caf671b413b6e09c860689d3d04cc72a31384cd045c03a02a802a0058365002c00a01340ab07d814d002c00a58e80aa1ca81322de80620c2806e1df809604e8116133966231385b258e82f20bb80620c3828a1de8e3a5808225045c06224d89726048115002cb7a018813258e830a01b877e025813a0f680aa1ca8c4229c800904ec2022f38af6045400b58e80aa0c2825604c806e1df80a2025809e1ca8cea3408b7a2d283b26ae8ec62c2860e180813a2f48d6609c9a864b8858235387a2002413358e82ee0c2813208f444b1128546053c5d600e413358e83da0bc8b4a02a872a0ba8062273801604c803a1758546155854e201814e2fc8c4e30f8de203f962a0c3c34e6ac414f58e83da0ba801604c803a0bc8b7a175854e201855627385460bb830a2f48bba2a3858e08985f205340ab02a830a58e83da42486063c5877e0bc85fa2d28062273809e3ff8a8e2bd9a8617d8cce477822e0cf858e0c340ab0c28f1658e83da181877e17e82ea04c803a1c885d602a80622de8bd217dda8614a43db0bc82ee39a8f160f683c517bdd827e78a367ef45df6579b01176c87e7bf45d36f49fa621f9fb916fdb667ad887e7af42d323382d2049459f10386f60dd45131b7a1d24ce44e3193872d135c87e049403b00e859d0cad11e0d3403b02f832a00e80890cac32a16f44cf692872903ac0ea04944c31448949089d97608942cb2128125047caf6049403b1c2811e1de876e174913237983d239d80620b284c213884d62a18b5e6618eee13393822a38aae5458fe23f9a04243e8fd23c6a20a397992604987f600e45d33d1811d13ae15a049411f04793e6174877a04793e617684ea02294e9174c4ea53a9362174811e4f98a7217645d317680620b284ea19f857a17793721bb85d22739311177c5da04793e613a8f3a1ee93e1176d3d63d384e9171c8923bc408b555913231395961a2a161002c00a02245bf002938d16cc00a1cc41d300281d1169c00a332459f0028a0514ac00a14a458f002870503fc00a03f458300287f115bc00a59d453300285310e8c00a0e8455b00296850e1c00a0e1453f00296d5143c00a5df44eb0029389138c00a4d544d70029369133c00a4df44c3002930d12ec00a5e6449300297a111cc00a514446300295c9117c00a5c8444f0029725111c00a5ea4443002979d10fc00a5eb443b00297c110dc00a5e3443300294c110bc00a575441f00295d9105c00a57744130029459103c00a517440300294090fdc00a5cb43eb00295ad0eec00a5ad4393002971d0ddc00a5104373002952d0dac00a549436300295090d7c00a54c435700293f10d3c00a1b0433f00287850c8c00a5f142fb00296d10b6c00a5cc42af0bc8df50aad2e2192429300296325f04023288802220242832e1875d09ec8ce0494103040812509ddbf6049425b3f78125085c00a489412704989ce01341270858bb6085825a02f804e3d18f3a4e897f60db8125096c216096804e0188f4651a425b0138262085858a02f825a09e82765ce96e219f833e22397f61bb8a7109ec2163d180be0a087ba5fd40bf00280bd096c25a09e82163d197f90a0cf3a085427b0858f3a66282163d197f509dcf46085425b3c88217013800a273951e018944e096976a09d82160a0937a198826223881660a4977609e8e768758a8e1eb42930028f2a5dc428300297720db8f2a09e9776049c792049427709d827b002910109dc00a096976a273951e5dc86464de8aaa3ca97767b29132313999a35a8b265c6a05a2d6870a0b88aae050857e33985b2263425b248800a273951e018944e604937a0988b7a2ea82161ac8166088977a5dc8ae6096857e09d99fe39d8d023498d1a23695968169026875870a353914a2c38dc2396915a08a8fa909dc00a7e39771096c00a088977a5dc8e267e342378518abd088c00a3b580bd087c6f601142175f8800a3d1976d083c00a12e41eb245887e73141976f089166b6416b0bc8221058c85e0fc8c95057c00a57294c20d5940904dc54a12a41330db871d03cc00a5678f4656840d708d821e011408709880f1013c00a013873a2d7a30d013c00a01380be39d8b927b28ec631380863808131021c00a02180d602f8bb23d1804e02c84d61bb975104cc9a62d640d73d38087002804e2e480d639d8ec60218f421334087002a30e01380862e48e762a18ec5021c00a5e1815e5e588e204c952a5ed804e2e48e763b19eca3138bb202c969a4638eee021a0de2d681361c28e1e5ca96ce0b7a0a65e98a1a2d881620d79456143826e80f84c23f986d282a416300281ca281415f013814b2e48e763b19eca3138bb2052918e0218df62d6414b2e48e763b19eca03ecc4e33780f904dcbb24638eee41a88d904cc04e2e48e763b19eca313878103ecd5e2d540d7002a30d013c73a002c04e16980d6013836a0028b9a10b8966)) (q (ReplayFast.packedGroup 6 0x2d1831a2d086023b1403300c80df39d80bd00dc2aa0644033013832600c855a0db9b6a6468c1100cc51e0fe8032012808a2738baa0c98eca3b18cea3ea8e2a0c086122d38a9a180860e14685ce07d81d213c98e900ccbaa0c9849e120846a00c8eca3b18cea00d8faa3139b5e0c0897a149823900cc0320c9884233a8faa38a83022d380de694405f7ea9e7a13c9ced00cc38e0498032275803900cc99214881e607e8176148805e0e389920db8b6e2eb8faa1498032262885a08f41e705d8cea0798e2905dc526017838e1708033264801a00c81760db9b690e7c6ee012439b38488090e3c04e264a15d0d9c5ea4cd434b2f086721aa43272dd804d0b4dce66b99cee23384d5082c9ea04941f71c2858e46280fd07ac4e613c9e1d078c34a0b9963a0134147051a051065c34e65441732bf812505bc3f61bd8439055c3ea100846210c8172105414f114832649584266d440df63e84f21d040db1c3872610c40b31508bbd024c23e1ed408f7c9887e7cc405f604804d014c14e049404b014805e023804a0249d22068815600e409303780da07d8092065816e02c82d1065c09216881f5024c196024808e014805e036804a23d81f600e8366068851a147852630e9d2e7519d4a757985a44f4197023805201780da07d815600e855a0d981a2050849a1199d2e2669d55055c0de07d815605bc1f200dccea38a8d2e24e8035024c0de33a808e014805e036804a23d81f60fe84060e6855a146852610885de7ad9ec6172812223e84ee0249eb9023c52207d405307d8052706852e017804a7169c76101808e0149c1a0369cbe30e88f61559cce31ba3e9014c0da72f804a7168c3a037805e23d81f6014819e15683fa05b812621f9cc653e9c7641c8526733416f07d8052067855a0fe805e0369cbe0129c5a30e80de23d886605b846e71d85da20088fa3869072733416f07d8052067855a0fe805e0369cbe0129c5a30e88f60ea81f60179cc63fda09241e851a71d405307d803a014803a055c0da03781f60b485a202c40df01281f603788420118d7a14984dd037c04a01781f6037851600e81a218b40df011863a07d405307c9c41012c15603681f601281e208282d1012c1f615a83960558d02065850240b90de017816e71d808e0e380da72f80521f88c5615683fa121847e7319ca6134907a21f8c6a30788fa404901e408a3924208f8641b8cd60f280de0128cb243d8b6237a8a41078c156065805e0369cbe0e79cc621f85b2049419707d80da017816e07a81e2121819615641e303681f60b481e20f1852274b43c7123803a050899a0d941e306781e27539d561fb9d2d07ac05e06881ea00e439f07d8c5612185b213b8581082c48602ccc0e02c41eb0558c5603681f62558b1615d851e16883c6006866a13b922e0e786ad055c0b2036820a0b4804605b805e07d81560498a0200e852218e848e0688142753899a74b415708281f601780da0559cbe07a836700e81a21489d4d07ac0da0b481f607c8365055c16e036820a16f91a60b4804601781f621f81ea731848e0788b527559342055841a7d7860618285ed055c0da07d852605585d1123c03a0688522755420b07d848615680da065c0b21218cce3308a022bd820905bc51a07d409321ea29620c405f0369bc26b6805e07d85226c084fa149851a6f49b66024855a0fe84864b09b45024c1f606585226c084fa33a851a6d980921499bd217288fa6b681220369bc2017819e1239bc6258816e4918f9d123c48e07d44fb07d85262849bd1123c1f26c9419707d9ada01184fa6d180da0659bc202c91a61238486312855a0f18b52006807a4d085aa6c58a3684f9bd5123c0463669bc9036c1f61448046123855a0369ada13e9b461219bca1498d726f440db03681f6144804618ec52635d9ccd036c48e00e851201184fa06880d918bc52215740db07d848e15685261489d2212180d9145c1f214544df73384fa798448f123807e1ff8309123c62e12384de209462f1ff817d144c62e34b89361fa851118be0a6144cc5218b882e006807e33a851118bcc5218b89362c581f518bc63a24f862d18ecd2e15d862f85680b117dc8d204945db42390060ea45d715f89d67c0448f63f80b107dc0b212381f60db864116cca0202c45831958cc515dcb7602c448f07d8cea12385760b481fe314812e8e486de0f5893212880225ac45771238cea07d80b228089fe049a39278d8c527248db608944ef27f80b1123c1f612387fe08144df60480b1123c1f630f8cea8e489fe01341f700e8dde50a81f6137848e23e84ee24d892e02c89f60498cea151812e4ce85761288ded15dc22606e84d115bd13202f44ef00e942a155804615f9129123c03a50a848e011855613b856e15d912913bc03a50a848e04b85aa02c448f00e81f6137942a3779e3656f8cea04b848e4ce8b2a34b44df67881ba63844a314c8b2907dd42a3779b7e62498966b681f613780466d18cea04b933a13b84a22b044ef) (ReplayFast.packedGroup 6 0x5580d208dc0ce5038f2a504415702280060199b9e6f29b8e14a87a627886ca161828608d8155121ccaa328961e3ce842d0e3cc6202084d21dd804d07cc5a22f241df13485bd010c60a1819b99001c4e600185066e881de6ef9b4230d84e601081f26ed8eae0e39bba3368d7235e9bb26eb9ad601686fa4028f7a34588fa1e691fe69c847e01f915e16a438f149800507cc4e61428005077c0060109ba207c9bb6077820613d9b4212185266ec8d726ee41df13f84b607782de0e3831912dc5c60019ba21b3851e6e941df13f800607c9bb66b581de141891a24085c6621988a2c4905a12d86d616e861512dc00607c9bb66b585621419b426e8805a30b879629a41df00185066d084b64018f966b5805a07745c76e884b6400906607c9bb61c085633aa9ba113fc0066b585066d0805a12d90063e584fe3e388fa077c1520489afe07c81de6ed44ff12d90063e580061419b426b5805a07c9bb61e681520489afe077c55607744b700185066d09ad601681f269a9bb507ccc4e001852e14241df35d9bb9001c0066ec8db66de40431399ad60109b7a07c9bb64779b4213f9bb212d814e36e8c2200287726eb81de0489afd13fc042001db7a0018d926ee41f301084fe6de40430109bae07c9b21010c4e61429bb635e8d9e6ee80426ec44ff35f8da26ee80066ec44e76b59ba213c84fe6d0844e6ed404314980076de800636a9bb5001c0061589afd001c63a6de9ad606985da6de9ba26b584e601081a60018f928228c7630f8cde0e09ba213985c5010c63a31d8c3e33783826de9ba26b584e623e85626bf80423e4a08a171de366d0805a4659bbe37380be15485c5158cc3e18e8cde31d8561010dba2139a3568289baa0109a7118edb7a36f9bad18cd93e25f4107027810518bcdd633e46031808a924f4804d144cc52144460353b804d17bd17e177c11e2ba84d1172dd7675b8d7275c417305c8af2134413759298ca04d84550f0cbea2fc8cfe0f0445f096804d06bd28e02241ab06a81ad083c20e0a443f70fd804d113cc5614b91dd0fdcffe2a383f632b80bd0fdc55602a43bb2ee80bd0e4ca922ac84a10ddc4d6047436385a804d0b6c09a044427f0db804d099cb7a0db85c9022c08a3d1808a01380be3ce82aa5d7408b02f83f6022998a3ca82d9022c3ba0dd82660fd80be0138b7a09f811e3ca8bd216f93d22f282da0db83920d88992082808a39d81fe1178eea67b427f3288b7a3ca82da44c8b5e07f8de60e48d6a358845e177827e11345e72e190a5172c11e17245df291801102cc8da02c43770748375043c09a2ae810e10943770dd8f4651245db168804d045c59a04545d30cf8eea07f45cf01b80e200f45cb06d8bcd170c11e4f445bf04781b22f2419f3998a39030c19e030410f067810d16cc19e5ab45ab0678a15041c19e041419b0678199156c19e34443870678385081c19e156403b0818039080c20200e459b1668039168c9fe00e459f27c8039077c1de00e41f307c803907bc1ee00e418706180390dbc36e00e40e30388039160c5a200e417b05e8039078c1e200e40732b180710dec9aa0de457718c8049112c51a112416f00c816d140c0321674327140832515bc0321d5452f00c86dd137c4de48c451700c8ded144c032334450300c86e513ec03234b400f00c800d13bc0322fe44df00c8c41043c86604344d72198821134c86620b44c72198ccd049c8d604944a32318125123c81a049447f22a812511bc8ae04944672038125114c816049442b22c8125109c89e04944232268125106c89604940f703d8125102ccb604943ff20481250fac8ba04943cf23081250f2c8a604943c722d81250eacaee04943a721481250e6c84e049438f2de804d0d2ce32179433700c8e090a7c0320a742a700c986508dc25620782a608d43272e480323108da63f79ea60e98ec10c7c85635942ab00c8a7107fc0322d699fd06dc126280803906cc9f604941ab06c9ade06a9b0506cc1b206f9c1d06bdd6273581a26f6413b04e81b606b81ba70741b76b781a66c1401300c8011051c1b604bc1fe00e40ef01da31e2e080ee3168a4a45980dd03bc0ee3b0410b0cd840a7b58d727b640ef87788ae3e880df84d804d00cc0de00c9869037c04e33a81464ce802600680de03b8062042812e302421b23b8091051c03205141d3018804d037c04e00c81d21ca8cea037a39204bcc4e15b40df00c81d21ca95be0ed832604b80de37d412f00c81d21ca812e24b83b6128412f00c81d21ca80ee00e81c204b814639a41d30c981d278d831d074c04e3f7804e14c832615b86120e68faa369408f2338126074821a0239b89086c8762209b85074c8ce074812507ec87621f800107ac3fe07a8f7672241f701b854202785ce08684c5074df326e3887a7ca40ef07480ed079c34a01240ef00c81e6002a1863c582ea03b8929079c03210a41d30db804d064c93650d417772a9cd67199c7a73e8e521e383cd00cc0321478d324328326))) (q (q (ReplayFast.packedGroup 6 0x29928e022801614284be01f801e164859a031806202b80567f481aa15683e9015c08a1c380fe03c805638ea0de297996617ca14502bc03e0058592166856a0318022118843210081662f79d327499d7675c82d618a40a7147801501fc01616689d604780c671b403f1468015007c016146804e029801616480c60078b7613180dd007c0a601d8016164859a0318022007803e11489d6562403f00880c6005859a16480a6007807e64f80ae27589ca108848e4d0897e00f40af2de807600080d2037401f01f807600780da0188b7a02b80df10a8bc9029c07e01d801e005859216680c600880a664f80de11484de2758002013806203682e5037c0c6037807e005859200880c616680a601d801e0138b7a03ba2d60dd8bc903bcb7a01880da02b84e9036c682018a146837819502bc9d60b98001029c07e01d859627589ca114848e4d0803e0b2863100fc9da26d89ca14398021a089ce018808a550965a51d4017031802200580ae00f80760708de100fc0c602b80160fe816a00890560298bfe0368c9232383ee1f7853200f814e0d382b2112403f00580ae029905603685320fc83fa031816a00f83c605c811100fc0c602b816a00583fa0298bfe41580da0fb87de32383f23248aba257821200f40db0fe80c605a80223f18de209c92e208e80ee32580da0b6839903bce3e013834e0b08bd9036c2b60b092e2031816a04383ba08040a703180ae00583fa05a802241580a63f18de209c80da03b834e05c82b608e8aba043842621896a2061a36903bc02202b80160298de2031816a415838203b8566025834903bc77a02f40db05a80da38c8381036c16a0d382be3768381029c0c605a905615080a502bc04e02f80c605a80160fe9056236a05a02b85de5a7861d02bc02241588da01d872a094917a1318451010cf66134825900dc0ee133401705580c6005905605a84be00d80be23681b60cb816228fa14500dc156031816a4158036851832e02f40370368156031801616b816a15984be4158042002807e66e83020c18932091911200d80a706d80bd010c02212b8076025863e0244017036815615984be005817a08f8016077403f18f87b5005c2ba036815612f8566031816a415831e00584220108a222e18282119848e082803e06380a621a80ae2a98c7a19483aa1c5830282540af0298a2281780ae2cc8249010c0c6108816a0c780221ca81da66ea17606680a60108b2e3bf80bd076c0c605a831e8ce8f8264f897e066804202b40170ae80da05584be15980c605a81da0058c7e8bb41db031816a036815615984be0ae831e4158b860a0838e8cea0960c68b460ea819a25f8c7e07643ab28880a602ba25e2368652390438f031830284d82490a0c28202583f50c7ca8a10a8016293831e0c2401713584d285d8016066431f2ba8af20e142bb05580c611e804d055c2ba09480c605a807618f84d20f181550aec0c60374253031854e04b40db03181c215080d9070c076041c54604b40db03680c605a863e15181061ed809e04bc1c204b410712f81060f8823d041c546031800a09f81aa0ae8105076ce060e040db036870a18040db07683ee0f980f203681ad076c70a031816a41581b607683de4a3858d076d28e03f41b723686b905acc5231185ad031c16a094847e11b802203181b60c7851a43f8d8235d8872076431f14981b73f38455031c16a008872a164804e09483ca4f4816a07481b611f846e149928e148851e022831e03f80c50c7d7d20a380f214a80da14e428f5f4834d0a1cf0610541933c88f3a589416b31481d2094804e06c8baa10683ca0088b7a0a189ce0c799ba064831a1a0801600780be2c98ee20a38aba38b85d205a9a22188431f013825206c8b7a314905634d8dfe02f89a607f428b142844a0a2428731482850c3c2f229e424b2e1824a0e183150a2c4ae00242872888a663e04253094804d004c01235781fd094c286314893613596a2094836e2de807e0c68b460c385b20c7828a07f80bd0a2cc5200884ce14d82890c7cc522de96a201f831a2d184d60c7898e0048aae19680bd0c3c5567d585b20c780110b9c0ce4b794123c384010a1c2420a18c5a14785260a2cb7e02f42870088242018859202f928e14785262df97d22fc830d031c71a03188de0689be1090c0221ca420b00a82421ed417f082804d038c0e200e41572f2804d010c8da02f40230138062010964e31880825a883aa008863e055a302095a3d638185fe44785321eda14605f80ae02f9056236417f02f828a02f802a05f895e2ad417f2698eed055c156318808218f804259396a20ea8bc9055c042593815605f82e6179417f010964e0e1817d077c27e0c24157010964e31880825a8804e06da135010c082318804e2dc85de055804207741570138b7205585bd07cc0ca16183722f784b9039c0ca161869e32980e662c415744784c6318808201385de2dc81f23188082134838e38485fe01381d24a3911e15689d61418486) (ReplayFast.packedGroup 6 0x6c04e018802a010801a00e804a00880de11789d600f806602381ba0b4403f117804a00a803e00e404b006802a013804a017801601d85260158cfe17b405f00a801a252940633f805e2a3822e02f405f013801a45f404b00a8042006803a0128016252827a14289d6038808e041837e16284ae100404b0068556149812d00ac01a012803a00a82060178042148806e03a80f6147852e31483920bd807a2dca1a6024407b012803a00a820601780ea04083863bd406f00e802a081805e120804200688424cd852617a405f00a804a006804209e83fe14b8522017803a2108576157405f006804a010827a114853200a80b60ff804e2dc811e04983a6017821a253405f1df8335012c02a00e8206010809600689d601284820198522149895617281a215c404b00e89d6010801a017802a00e8206006804a07e846a32789d60fe8522149806e7959eba75488867ec406f00a803a081801a01281fa11a84961fd8ca2275802a147852200e82060fe801a252856e05d84f27499e4277f9e6a53386361e39019012c03a275804a00a8526010801a7e680ae2c0404b00e89d6006804a02b8841012c01a79c84f2739402b00e801a012809a27689d626d8b8e00a8042025895614b8cea31480da0a7990e50189de239807a053806e01f827212a80a205495f9012cb8e010801a00e80d61b8872a25280a627588ee020814603a809100ac03a0068b8e012809a275804214b8cea31480da0a7990e27783928d3806e0ec807a01f802a028810a054838501fcb8e024404b010801a02980d61ca848a0514043006803a01f804a04d80f203586e201e804104dc04a006805625280ff149801503cc49a081404b2e3807e03c804e16f84c6126804903cc4ee0138c3e2e3a2ee16f40071a480ca00140e3006962e00e407f013807e2e385be00684c61278bca2a2803a4d1806215a80e203f853681580f216440ff00e89d6025801a0eb9f6e03385a501fcb8e0388096006803a01385be018934601285d61bd86ee04d865e03f404b006805630f8b8e16fa2ee31d80165018049010c07e00e89d6006894a311846642c8452051852604880420a9414700e857e006872a079814606f85567258d7a72640e3006804e03880bd054c11e12840f31b180f1022c30e022414f07d808904ec6c605b41371b18501048c4ca022411353c8089043ca7a022410b0628089038c2ce02240d34c78089030e2ae02240ab8ae8089027e1da022407b1b18d3100cc76e0224027164911e04d401b006804e06c803a018802615685924158096027807a1ca80be0068cfe25082324638b4a00c409f006804e06c803a018802600fd11e156403301881b22ea803a6209ea625e8bc601b803e236862d009c096013806227881b2264803a00980320278236155806201680a9027c9ce155815a01880d232a805a0c48fae4278fd229b8f6e1d8818203f8f06124405b5f4828e14a800500cc096009803201381b200680c600e88fa13180b20348caa161809e6c39aea0169b5102cc0b23ce8f4658740b31078f2a10b40ab0648286107409f6be9b3e6e1809e6b4405b048805a0548f92822872e1be8c2e1429bed027c05a1cb812245b40970c9804d009c03200680261648729009c01a3488cfe01389e200c809e06c803a01889ce2ea85924a3a10602a942a0228bc6030894202c8b26187918e12b84a61c2a1462248c9a19d860e08aa25e09780260de85a61bc8f4652b402750a80962b880ce1af80263a9954d030c58e0cf8139027c55616483c20ee409752286f211c407b006928d00cc01a00c80c6477861900cc032006850500cc04e06c801a00c911e131404b8bb8c1602f403300680c600c822a013806227389e206c803a115854a18184b20d6815e16282261ea82a100cc01a47740276c49b960699af1006c04e00680261ca803a06c89e2273806215f80320bb82f217880e203c403306c801a009872a2e3831a00c895234c85fa24980bd00cc07a1848c621dd84d1009cb8e006803a24d892e15f804e2ea81b2278806200c81ea0ed807e724887e04298820c6897a2f180261da8049009c06e030803e009809e0258c861a5410b2d282ad00cc03225540f30128032022839e1bd835e140874e110401b00e852601381b227889ce006a31602f401b0138032018808a03c83d6009801a030804a0e786f603f40f3013803201880ee03c86ee03fc4420d781ce10340f368983a201240ef342821d038cd3e115403b1768039037c02213040db145851209e409b11384d901fcc3e14b4057090894900ecb8e026807e00e859a16084ee30f81d6015407f2e3803a166858202980ae01f894502bcc5214b40a72528d3a2798366210409b253807f09f83b1015c04e0db827500ec27e002803a0388ef500fc09a030401f60b949a0d09559005c016148804e031883e031847601f803e005859216680c6008850a00780562e5800202984060ce40a774c81a271e40570429fee35d9fe9007c03e)) (q (ReplayFast.packedGroup 5 0xd89ca7f58916735403b015805d00cc0362729e72719803627289161429e7d00bcf3a00340278848035004c0366659f35003c032003811202f400f003803205280bd003c0320138b7a0f68026074800e0048f2a083853e89685a6013802e0a5836d00bc036004800e00c804e3ca85a6896820e85a8fda167843e1fe8ad1009c03244880bd004c01208883224488031004c0320138b7a0f68062104800e0be826e08883220098d6a04481fe4cf8fe23f9a0424058fd20cc822a00b8de61dd801100bc03600c82220c881120138b7a35a81fe10e8e662da8d060f68eb23c6813a111801629640270db8039004c032088832210e80820038d6a2b8812a021842e19d862600983be01580ee048400f01380be2de803200b8aea4f483723ca835e39d800e004402f00c802e273837100bcb7a0f68f2a014805a033802e0da83d210f405b01883560f4840d00bc03632889ba65582c608a8de600b91320d74053078836e167a1720d7403301d80360168066013809601f803202f8b7a0188f2a1698bd2098836e01e843e2868b6202482de0b88072014409300d88e2267896e5068d4e840407b00d8b7a2f28bd20db81ca0318a59016c032013809a02f8096018837210e84ba104807a020805a095844501ec0362de819e01e80732a6809d00cc09a013806200c8aea04780660dc84ba10484460738059019c09a025806600d804e025807e0478aea0188f2a169843e09885b635d807101fcf2a110407702680960dc80673ca835d016c036020826608a876500cc03202680960138b7a01885a62f48bca0db807601680a201980b201f81f20328f2a1108bde0d74067025804e2de8056164806612f854248180ea03d8091028c0560258396028911e02c405b0138b7a2f4836e2f280760188096169805a02f40a3013806202585a602681f23ca80e6098835d016c036154851e6a784561ca90560f38c4a187889210280b2032805900cc03202f409b01383520788b7a2f58076170409701382aa02f405f0d1803500ec59e0d8403701380be00d805e0aa803900dc036017cf3a017408f0db81ee58e830a00282ee0ba85cd022c28a1ca406f02f860a01b860e851851e8d740830db830901fc58602c403f2de836e030403701380be0aa8f4600f401b006803501ec01a022407700685b101bc01a04c406700684cd017c01a085405700684f9014c01a043404b00680d1010c01a8f1403f006981d00ec01a10d402b01389d62648051) (ReplayFast.packedGroup 4 0x8401f01380122de826600c8baa015803a0118066642805a0129cdd003c02e0074007001800d020c02e0a4407f0bf800d00dc9be00d407b464803501dc11a00340731a4800d01ac58a00340671bb800d017c57a003405b1e5800d014c7aa003403b343803500cc14200d402700b983d008c02e52b401b00b956d004c17e004804e00680220d880160098d4a44c955603e98a1009c00e3c89571008d346013401b013934600b8012005956d004c01209f8361005cf460034013003803616289ca005801a0d180220048036005801a0d18505004c012723401b1138017005803a03f8025005c0261ca800e00d89ca136858a314801a6e281c61558015009c00e00d89ca16280267c9803200d800e272858a7c080521e59f19014c00e00d802e27284da1629e227c084e2003803600b858a27284da72388fe2448cea788806a0e28c3a1f899f67c08ba60b8854e1cb9d423fd9002116967209a900e3f890ea1b48e6e39c9ee62f98f463198df27cf8c4e19e40331ca802700e850a00d89ca00c8026011403300380362729fe200c9e7201487121479fc9014c02e00d89ca00e8702418a08a1be813e739403300e805200b8702418a08a1cb8031014c00e1c4851e))))) (q (ReplayFast.packedGroup 3 0x21400b0138b7a0db8316003859a00281161df8f1609390560108089003c36e0238361000c04a0068006013801600080ba099806a007801206b8bde0094003007802e164800600080b1001c04e018801600840030138266001806e007802a032800203196ca01c804a01a80622de80120068262016829a01f822a2b3800e02a405b0078fca81f807606b401b0058019012c5c2013402f007804e0478b7a2f280c64f4802e4158266018801200581ae008801a009807a20d85f6010872900bc04a007911e00b404b013801e018832a02f90923b8402f0138266018801602c8006) (ReplayFast.packedGroup 2 0x2f804e0aa8006002805600e8046019805e013800201489ce006803e00c80866dd8035002c04e0188002002806a005800603380be27381ae00680762f78fe60098fd24488082)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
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
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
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
  have Z1012:=zl 19 0 [18,17,23,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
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
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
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
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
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
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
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
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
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
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1963:=zu 37 0 [45,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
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
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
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
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2714:=zu 52 1 [53,48,20] (by decide)
  have Z2720:=zu 52 1 [54,48,20] (by decide)
  have Z2725:=zu 52 1 [48,60,20] (by decide)
  have Z2726:=zu 52 1 [48,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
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
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3363:=zb 4 1 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  intro h16 h56 h64 h70 h78 h85 h87 h90 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u21 := (R u85 (m.sepC 20 (by decide)) 85)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u81 := (R u113 (R u85 (R u65 (zu 16 1 [20,0,48] (by decide)) 65) 85) 113)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26637 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 3 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z991,(zp true [11,19,21] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1754,(zp true [37,38,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z187,(zb 44 5 (by decide)),Z187,Z187⟩,⟨Z1121,(zp true [14,26,61] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨Z1953,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),Z1953,Z1953⟩,⟨Z2734,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z403 u70 70),(zp true [14,31] [32] 0 1 (by decide)),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u90 Z1343 90),(zp true [19,38,61] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2093,(zp false [23,53] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨(R u90 Z2979 90),(zp false [17,18,51] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z698 78),(zp true [7,11,61] [] 0 0 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R u64 Z3265 64),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨Z35,(zb 24 1 (by decide)),Z35,Z35⟩,⟨Z1007,(zp true [11,28,31] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z263,(zb 53 5 (by decide)),Z263,Z263⟩,⟨(R u87 (R u85 Z1185 85) 87),(zp true [14,37,38] [] 0 0 (by decide)),(R u87 (R u85 Z1185 85) 87),(R u87 (R u85 Z1185 85) 87)⟩,⟨Z1990,(zp false [9,30] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R Z2784 u120 120),(zp false [6,23,39] [] 0 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [21,59] [16] 0 0 (by decide)) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1385,(zp true [21,28,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2178,(zp false [27,57] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨(R Z3047 u124 124),(zp false [17,27,39] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z774,(zp true [7,21,35] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1601,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z1601,Z1601⟩,⟨bk109.1.2.1.2.1,(zp false [3,17,27] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 (R u56 Z3281 56) 64),(zp false [23,51,53] [] 0 0 (by decide)),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1027,(zp true [11,37,62] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1856,(zp false [3,23] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u87 Z334 87),(m.conC 1 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1218,(zp true [19,21,35] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2044,(zp false [17,30] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1420,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1420,Z1420⟩,⟨bk107.1.2.2.2.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.1.2.2.2,(zp false [17,39,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨Z823,(zp true [7,31,41] [] 0 0 (by decide)),Z823,Z823⟩,⟨(R u87 Z1618 87),(zp true [31,37,41] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3351,(zp false [27,51,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z152,(zb 38 2 (by decide)),Z152,Z152⟩,⟨(R u87 (R u85 Z1072 85) 87),(zp true [14,19,31] [] 0 0 (by decide)),(R u87 (R u85 Z1072 85) 87),(R u87 (R u85 Z1072 85) 87)⟩,⟨Z1882,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1882,Z1882⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z369,(zp true [7,35] [32] 0 1 (by decide)),Z369,Z369⟩,⟨Z1267,(zp true [19,31,35] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R u56 Z2063 56),(zp false [18,53] [40] 1 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2863 56),(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z608,(zp true [38,41] [32] 0 1 (by decide)),Z608,Z608⟩,⟨(R Z1464 u124 124),(zp true [26,28,61] [] 0 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk43.2.1.2.1.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R Z3206 u94 94) u128 128),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u90 Z927 90),(zp true [7,38,47] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1659,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z1659,Z1659⟩,⟨Z2476,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2476,Z2476⟩,⟨Z3417,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(zp true [11,19,61] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1769,(zp true [37,41,61] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z191,(zb 47 2 (by decide)),Z191,Z191⟩,⟨Z1134,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1134,Z1134⟩,⟨Z1961,(R (zp false [5,54] [46] 0 1 (by decide)) u70 70),Z1961,Z1961⟩,⟨Z2754,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),Z2754,Z2754⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1353 90),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2100 u120 120),(zp false [23,57] [46] 0 1 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u90 Z2991 90),(zp false [17,23,27] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1575,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1575,Z1575⟩,⟨(R u45 Z2312 45),(zp false [3,6,57] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 27 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1015,(zp true [11,31,38] [] 0 0 (by decide)),Z1015,Z1015⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 57 0 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 (R u85 Z1189 85) 87),(zp true [14,38,62] [] 0 0 (by decide)),(R u87 (R u85 Z1189 85) 87),(R u87 (R u85 Z1189 85) 87)⟩,⟨(R Z1994 u70 70),(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2795 56),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [26,31] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1390,(zp true [21,31,41] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨Z2201,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2201,Z2201⟩,⟨Z3067,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z807 78),(zp true [7,21,62] [] 0 0 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1605,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1605,Z1605⟩,⟨Z2329,(zp false [3,17,51] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3317,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1031,(zp true [11,41,47] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1863,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1863,Z1863⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u87 Z343 87),(zb 62 5 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1228 87),(zp true [19,21,61] [] 0 0 (by decide)),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2049,(zp false [17,39] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z565,(zp true [31,41] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1430,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1430,Z1430⟩,⟨bk107.1.2.2.2.1.1,(zp false [33,53] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,31,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1627,(zp true [31,37,62] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [3,23,53] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3375,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z160,(zb 41 1 (by decide)),Z160,Z160⟩,⟨(R u85 (R Z1093 u81 81) 85),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1887,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z1887,Z1887⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z379 u16 16),(zp true [7,61] [32] 0 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1279 u26 26),(zp true [19,31,47] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2067,(zp false [23,24] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z615,(zp true [38,62] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1473,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1473,Z1473⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R (R Z3210 u94 94) u128 128),(zp false [18,39,51] [] 0 0 (by decide)),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R Z959 u23 23),(zp true [7,41,62] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1674 u94 94) u128 128),(zp true [35,37,47] [] 0 0 (by decide)),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R Z2484 u128 128),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3434,(zp false [30,39,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z999,(zp true [11,21,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1778,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z1778,Z1778⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 48 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u87 (R u85 Z1177 85) 87),(zp true [14,31,38] [] 0 0 (by decide)),(R u87 (R u85 Z1177 85) 87),(R u87 (R u85 Z1177 85) 87)⟩,⟨Z1966,(zp false [6,18] [46] 0 1 (by decide)),Z1966,Z1966⟩,⟨Z2770,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2770,Z2770⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [19,38] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,23,39] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z724,(zp true [7,19,28] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1582,(zp true [28,31,38] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u64 (R u56 Z3273 56) 64),(zp false [23,30,53] [] 0 0 (by decide)),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 29 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1019,(zp true [11,31,62] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1833,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1833,Z1833⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z305,(zb 57 4 (by decide)),Z305,Z305⟩,⟨(R u87 Z1194 87),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2006,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z2006,Z2006⟩,⟨(R u87 Z2831 87),(zp false [6,30,39] [] 0 0 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [28,31] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1408,(zp true [21,31,62] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨Z2206,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2206,Z2206⟩,⟨Z3105,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z815 78),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u87 Z1609 87),(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk45.2.1.2.2.1,(zp false [3,18,27] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3321,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 35 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1035,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1035,Z1035⟩,⟨Z1873,(zp false [3,39] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨(R u56 Z2645 56),(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z354,(zp true [7,14] [32] 0 0 (by decide)),Z354,Z354⟩,⟨(R u87 Z1233 87),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2053,(zp false [17,57] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨(R u56 Z2853 56),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [31,62] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1435 u26 26),(zp true [21,47,61] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk107.2.1.1.1.2.2,(zp false [39,54] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u64 Z3169 64),(zp false [18,23,51] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z905 u26 26),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u64 Z1634 64),(zp true [31,38,62] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3388,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z173,(zb 41 5 (by decide)),Z173,Z173⟩,⟨Z1108,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1108,Z1108⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z389,(zp true [11,21] [32] 0 1 (by decide)),Z389,Z389⟩,⟨(R u90 Z1287 90),(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2077,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2077,Z2077⟩,⟨Z2942,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [47,62] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u85 Z1507 85),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3237,(zp false [18,51,54] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u87 Z968 87),(R (zp true [7,59,61] [] 0 0 (by decide)) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3462,(zp false [33,39,53] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1003,(zp true [11,26,31] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1782,(zp true [38,41,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u85 bk65.2.1.2.2.2.2 85),(zb 51 3 (by decide)),(R u85 bk65.2.1.2.2.2.2 85),(R u85 bk65.2.1.2.2.2.2 85)⟩,⟨(R u87 Z1181 87),(zp true [14,31,61] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1975,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1975,Z1975⟩,⟨Z2780,(zp false [6,18,39] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨Z474,(zp true [21,31] [16] 0 0 (by decide)),Z474,Z474⟩,⟨Z1362,(zp true [21,26,61] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2155,(zp false [27,53] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,23,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z749 u16 16),(zp true [7,19,61] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1591,(zp true [28,31,61] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u64 Z3277 64),(zp false [23,39,51] [] 0 0 (by decide)),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 31 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1023,(zp true [11,35,62] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1847,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z1847,Z1847⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u87 Z329 87),(zb 59 2 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1213,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1213,Z1213⟩,⟨Z2021,(zp false [17,23] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2841 56),(zp false [6,39,53] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [28,41] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1412,(zp true [21,37,41] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk45.2.2.1.2.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z819 78),(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1614,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1614,Z1614⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3326,(zp false [27,30,51] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 37 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1040,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1040,Z1040⟩,⟨Z1877,(R (zp false [5,6] [46] 0 1 (by decide)) u70 70),Z1877,Z1877⟩,⟨Z2652,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2652,Z2652⟩⟩,⟨⟨Z360,(zp true [7,28] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1244,(zp true [19,28,37] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2058,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2058,Z2058⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z597,(zp true [35,61] [32] 0 1 (by decide)),Z597,Z597⟩,⟨Z1444,(zp true [21,61,62] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk107.1.2.1.2.2.1,(zp false [51,57] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3183,(zp false [18,27,53] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨(R u90 Z920 90),(zp true [7,37,47] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u64 Z1643 64),(zp true [31,41,62] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,27,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3395,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z180,(zb 42 5 (by decide)),Z180,Z180⟩,⟨Z1112,(zp true [14,26,31] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z399,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z399,Z399⟩,⟨(R u90 Z1336 90),(zp true [19,37,61] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2084,(zp false [23,33] [40] 1 0 (by decide)),Z2084,Z2084⟩,⟨(R Z2968 u26 26),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,(zp true [26,37,62] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3260 u128 128),(zp false [23,27,33] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u87 Z981 87),(zp true [11,14,31] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3467,(zp false [39,53,54] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z992,(zp true [11,19,26] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1755,(R (zp true [37,38,59] [] 0 0 (by decide)) u124 124),Z1755,Z1755⟩,⟨bk113.1.2.1.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z188,(m.conC 4 (by decide)),Z188,Z188⟩,⟨(R u85 Z1122 85),(zp true [14,26,62] [] 0 0 (by decide)),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1955,(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),Z1955,Z1955⟩,⟨(R u56 Z2748 56),(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z405 u70 70),(zp true [14,35] [32] 0 1 (by decide)),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u90 Z1347 90),(zp true [19,38,62] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2096 u120 120),(zp false [23,53] [46] 0 1 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u90 Z2982 90),(zp false [17,18,53] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z710 78),(zp true [7,11,62] [] 0 0 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [26,47,61] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk45.1.2.2.2.1,(zp false [3,6,30] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u64 (R u56 Z3266 56) 64),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 24 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1008,(zp true [11,28,47] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨bk43.1.1.2.2.2.1,(zp true [38,61,62] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z268 u14 14),(m.conC 3 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 (R u85 Z1186 85) 87),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R u87 (R u85 Z1186 85) 87),(R u87 (R u85 Z1186 85) 87)⟩,⟨(R Z1991 u70 70),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2785,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [21,59] [32] 0 0 (by decide)) u124 124),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1387,(zp true [21,31,35] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2179,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z2179,Z2179⟩,⟨(R u64 Z3057 64),(zp false [17,27,51] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z776,(zp true [7,21,37] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1602,(zp true [28,38,47] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u64 (R u56 Z3282 56) 64),(zp false [23,51,54] [] 0 0 (by decide)),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨Z88,(zb 33 2 (by decide)),Z88,Z88⟩,⟨Z1028,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1028,Z1028⟩,⟨Z1858,(zp false [3,27] [40] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u87 Z336 87),(zb 61 1 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1220 56),(zp true [19,21,37] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2046,(zp false [17,30] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨(R u56 Z2846 56),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [31,35] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1421,(zp true [21,38,61] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.1.2.2.2.2.2,(zp false [30,57] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z828,(zp true [7,31,47] [] 0 0 (by decide)),Z828,Z828⟩,⟨Z1621,(zp true [31,37,47] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,23,33] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3357,(zp false [27,51,54] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z156,(zb 38 3 (by decide)),Z156,Z156⟩,⟨(R u87 (R u85 Z1082 85) 87),(zp true [14,19,35] [] 0 0 (by decide)),(R u87 (R u85 Z1082 85) 87),(R u87 (R u85 Z1082 85) 87)⟩,⟨Z1884,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z1884,Z1884⟩,⟨(R Z2677 u120 120),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z372,(zp true [7,47] [32] 0 0 (by decide)),Z372,Z372⟩,⟨(R Z1275 u26 26),(zp true [19,31,37] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2064,(zp false [18,53] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨Z2893,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z610,(zp true [38,47] [32] 0 1 (by decide)),Z610,Z610⟩,⟨Z1466,(zp true [26,28,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R (R Z3207 u94 94) u128 128),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R Z932 u81 81),(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1668,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1668,Z1668⟩,⟨Z2479,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2479,Z2479⟩,⟨Z3418,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z996,(zp true [11,19,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1770,(zp true [37,41,62] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨Z2522,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩⟩,⟨⟨Z192,(zb 47 3 (by decide)),Z192,Z192⟩,⟨(R (R Z1147 u70 70) u94 94),(zp true [14,28,61] [] 0 0 (by decide)),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1962,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z1962,Z1962⟩,⟨Z2759,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z2759,Z2759⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,61] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [19,47,61] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2101 u120 120),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u90 Z2992 90),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(zp true [7,14,61] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1576,(zp true [26,61,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u64 Z3270 64),(zp false [23,30,33] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 27 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1016,(zp true [11,31,47] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z273 u14 14),(zb 57 1 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 (R u85 Z1190 85) 87),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R u87 (R u85 Z1190 85) 87),(R u87 (R u85 Z1190 85) 87)⟩,⟨(R Z1995 u70 70),(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2827,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [26,38] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1391,(zp true [21,31,47] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2202,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2202,Z2202⟩,⟨(R u64 Z3069 64),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z810,(zp true [7,26,31] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R u87 Z1606 87),(zp true [28,47,61] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3318,(zp false [24,39,51] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 35 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1032,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1032,Z1032⟩,⟨Z1864,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1864,Z1864⟩,⟨Z2626,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z345 87),(R (zp true [59] [16,32] 0 1 (by decide)) u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1229 87),(zp true [19,21,62] [] 0 0 (by decide)),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2050,(zp false [17,51] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R u56 Z2850 56),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z579,(zp true [31,47] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1431,(zp true [21,41,61] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.1.2.2.1.2.1,(zp false [33,57] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [18,23,27] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z883,(zp true [7,35,37] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u64 Z1629 64),(zp true [31,38,47] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2382,(zp false [3,23,57] [] 0 0 (by decide)),Z2382,Z2382⟩,⟨Z3378,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z161,(zb 41 2 (by decide)),Z161,Z161⟩,⟨Z1095,(zp true [14,19,61] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1888,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1888,Z1888⟩,⟨Z2681,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩⟩,⟨⟨Z384,(zp true [7,61] [32] 0 1 (by decide)),Z384,Z384⟩,⟨(R u90 Z1281 90),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u56 Z2068 56),(zp false [23,24] [46] 0 1 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z616,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z616,Z616⟩,⟨(R Z1492 u21 21),(zp true [26,31,61] [] 0 0 (by decide)),(R Z1492 u21 21),(R Z1492 u21 21)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3211,(zp false [18,39,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z960,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z960,Z960⟩,⟨(R (R Z1675 u94 94) u128 128),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R Z2485 u128 128),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3436,(zp false [30,39,53] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 19 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1000,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1000,Z1000⟩,⟨Z1779,(zp true [37,61,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z218 u21 21),(zb 48 1 (by decide)),(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R u87 (R u85 Z1178 85) 87),(zp true [14,31,41] [] 0 0 (by decide)),(R u87 (R u85 Z1178 85) 87),(R u87 (R u85 Z1178 85) 87)⟩,⟨Z1967,(zp false [6,23] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨Z2777,(zp false [6,17,39] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨Z455,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z455,Z455⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [19,61,62] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [27,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z746 u16 16),(zp true [7,19,35] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1584,(zp true [28,31,41] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u64 Z3274 64),(zp false [23,33,39] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 29 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1020,(zp true [11,35,41] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1837,(zp true [47,61,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2575,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z2575,Z2575⟩⟩,⟨⟨Z309,(m.conC 2 (by decide)),Z309,Z309⟩,⟨(R u87 Z1199 87),(zp true [14,47,61] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2017,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),Z2017,Z2017⟩,⟨(R u87 Z2832 87),(zp false [6,30,51] [] 0 0 (by decide)),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [28,35] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1409,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1409,Z1409⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk45.2.2.2.1.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z816 78),(zp true [7,26,62] [] 0 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1611,(zp true [28,61,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3322,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 35 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1036,(zp true [11,47,61] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1874,(zp false [3,39] [46] 0 1 (by decide)),Z1874,Z1874⟩,⟨(R u56 Z2646 56),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z356,(zp true [7,21] [32] 0 0 (by decide)),Z356,Z356⟩,⟨(R u87 Z1235 87),(zp true [19,26,61] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2055 56),(zp false [18,23] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z589,(zp true [35,38] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R u90 Z1440 90),(zp true [21,47,62] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.2.1.1.2.1.1,(zp false [51,53] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 Z3171 64),(zp false [18,24,39] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z906,(zp true [7,35,61] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1636,(zp true [31,41,47] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,27,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3392,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z174,(zb 42 0 (by decide)),Z174,Z174⟩,⟨Z1109,(zp true [14,21,61] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z396,(zp true [11,28] [32] 0 1 (by decide)),Z396,Z396⟩,⟨Z1296,(zp true [19,35,61] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2079,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2079,Z2079⟩,⟨Z2946,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u85 Z1510 85),(zp true [26,35,61] [] 0 0 (by decide)),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3248,(zp false [23,24,39] [] 0 0 (by decide)),Z3248,Z3248⟩⟩,⟨⟨(R u87 Z969 87),(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [35,38,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u49 Z2505 49),(zp false [3,33,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3463,(zp false [33,51,53] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1004,(zp true [11,26,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1784,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1784,Z1784⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u85 bk65.2.2.1.1.1 85),(zb 51 4 (by decide)),(R u85 bk65.2.2.1.1.1 85),(R u85 bk65.2.2.1.1.1 85)⟩,⟨(R u87 Z1182 87),(zp true [14,31,62] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1981,(zp false [6,30] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨(R Z2781 u120 120),(zp false [6,23,24] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [21,31] [32] 0 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1365,(zp true [21,26,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2175,(zp false [27,53] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,24,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z750,(zp true [7,19,62] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R Z1594 u23 23),(zp true [28,31,62] [] 0 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u64 (R u56 Z3278 56) 64),(zp false [23,39,53] [] 0 0 (by decide)),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 31 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1024,(zp true [11,37,38] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1849,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),Z1849,Z1849⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z330,(m.conC 8 (by decide)),Z330,Z330⟩,⟨Z1215,(zp true [14,61,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2026,(zp false [17,27] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [6,39,54] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [28,47] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1413,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1413,Z1413⟩,⟨bk43.1.2.1.2.2.2,(zp false [30,33] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk109.2.2.2.1.2.2,(zp false [17,33,51] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z820,(zp true [7,28,62] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R u87 Z1615 87),(zp true [31,35,61] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk109.2.2.1.1.2,(zp false [3,18,54] [] 0 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3327,(zp false [27,30,53] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,(zb 37 5 (by decide)),Z139,Z139⟩,⟨Z1041,(zp true [11,61,62] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1878,(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),Z1878,Z1878⟩,⟨Z2664,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z363,(zp true [7,31] [32] 0 0 (by decide)),Z363,Z363⟩,⟨(R Z1253 u120 120),(zp true [19,28,38] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2059 56),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z599,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z599,Z599⟩,⟨(R u90 Z1450 90),(zp true [26,28,31] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk107.2.1.1.2.1.2,(zp false [53,54] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3189,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3189,Z3189⟩⟩,⟨⟨Z921,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z921,Z921⟩,⟨(R Z1646 u16 16),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,27,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3399,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z183,(zb 44 0 (by decide)),Z183,Z183⟩,⟨Z1113,(zp true [14,26,38] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1939,(R (zp false [5,33] [46] 0 1 (by decide)) u70 70),Z1939,Z1939⟩,⟨(R u113 (R u85 Z2720 85) 113),(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨(R Z400 u70 70),(zp true [11,61] [32] 0 1 (by decide)),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u90 Z1337 90),(zp true [19,37,62] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2086,(zp false [23,39] [40] 0 0 (by decide)),Z2086,Z2086⟩,⟨(R Z2971 u26 26),(zp false [17,18,27] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [61,62] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1528,(zp true [26,38,47] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z3261 u128 128),(zp false [23,27,51] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z986 u81 81),(zp true [11,14,35] [] 0 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1731,(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),Z1731,Z1731⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3488,(zp false [51,53,54] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z993,(zp true [11,19,31] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1756,(zp true [37,38,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,51,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z189,(zb 47 0 (by decide)),Z189,Z189⟩,⟨(R u85 Z1125 85),(zp true [14,28,31] [] 0 0 (by decide)),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1956,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z1956,Z1956⟩,⟨(R u56 Z2749 56),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z406,(zp true [14,38] [32] 0 1 (by decide)),Z406,Z406⟩,⟨(R u90 Z1348 90),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2098 u120 120),(zp false [23,54] [46] 0 1 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2989,(zp false [17,18,54] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(zp true [7,14,28] [] 0 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1572,(zp true [26,47,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 Z3267 64),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 26 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1009,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1009,Z1009⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z269 u14 14),(zb 55 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 (R u85 Z1187 85) 87),(zp true [14,37,62] [] 0 0 (by decide)),(R u87 (R u85 Z1187 85) 87),(R u87 (R u85 Z1187 85) 87)⟩,⟨(R Z1992 u70 70),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2786 u120 120),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1388,(zp true [21,31,37] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2195,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2195,Z2195⟩,⟨(R u64 Z3063 64),(zp false [17,27,53] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u87 Z1603 87),(zp true [28,38,62] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.2.1.2.1.1,(zp false [3,17,33] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u64 Z3283 64),(zp false [23,53,54] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1029,(zp true [11,38,61] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1859,(zp false [3,27] [46] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u87 Z340 87),(m.conC 7 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u56 Z1221 56),(zp true [19,21,47] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2047,(zp false [17,33] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨(R u56 Z2847 56),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1422,(zp true [21,38,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.1.2.2.2.1.2,(zp false [33,39] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1625,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1625,Z1625⟩,⟨bk109.2.1.2.1.2,(zp false [3,23,39] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3363,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z158,(zb 38 5 (by decide)),Z158,Z158⟩,⟨(R u87 (R u85 Z1083 85) 87),(zp true [14,19,38] [] 0 0 (by decide)),(R u87 (R u85 Z1083 85) 87),(R u87 (R u85 Z1083 85) 87)⟩,⟨Z1885,(R (zp false [5,18] [46] 0 1 (by decide)) u70 70),Z1885,Z1885⟩,⟨(R Z2678 u124 124),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [7,59] [32] 0 0 (by decide)) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1276 u26 26),(zp true [19,31,38] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u56 Z2065 56),(zp false [18,57] [40] 1 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z612,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z612,Z612⟩,⟨Z1467,(zp true [26,31,38] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R (R Z3208 u94 94) u128 128),(zp false [18,30,51] [] 0 0 (by decide)),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R Z957 u23 23),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1672 u94 94),(zp true [31,61,62] [] 0 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R Z2482 u128 128),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3432,(zp false [30,33,39] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z997,(zp true [11,21,31] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1772,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1772,Z1772⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z193,(m.conC 10 (by decide)),Z193,Z193⟩,⟨(R u87 (R u85 Z1175 85) 87),(zp true [14,28,62] [] 0 0 (by decide)),(R u87 (R u85 Z1175 85) 87),(R u87 (R u85 Z1175 85) 87)⟩,⟨Z1963,(R (zp false [5,57] [46] 0 1 (by decide)) u70 70),Z1963,Z1963⟩,⟨Z2768,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z2768,Z2768⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,62] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [19,47,62] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [24,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2993 u124 124),(zp false [17,23,30] [] 0 0 (by decide)),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [7,14,62] [] 0 0 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1578,(zp true [28,31,35] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u64 Z3271 64),(zp false [23,30,39] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 28 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1017,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1017,Z1017⟩,⟨bk107.1.1.2.2.2.1,(zp true [41,61,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z300,(zb 57 2 (by decide)),Z300,Z300⟩,⟨(R u87 Z1192 87),(zp true [14,41,61] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1996,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1996,Z1996⟩,⟨(R u87 Z2828 87),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u90 Z505 90),(zp true [26,47] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1397,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z1397,Z1397⟩,⟨Z2203,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2203,Z2203⟩,⟨(R u64 Z3070 64),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z813,(zp true [7,26,38] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R u87 Z1607 87),(zp true [28,47,62] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk45.2.2.1.1.1,(zp false [3,17,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3319,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 35 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1033,(zp true [11,41,61] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1866,(zp false [3,30] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨Z2628,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩⟩,⟨⟨Z348,(zp true [7,11] [32] 0 0 (by decide)),Z348,Z348⟩,⟨(R u87 Z1230 87),(zp true [19,26,28] [] 0 0 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2051,(zp false [17,53] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R u64 (R u56 Z2851 56) 64),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1432,(zp true [21,41,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.1.2.2.1.2.2,(zp false [39,53] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3153,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3153,Z3153⟩⟩,⟨⟨Z896,(zp true [7,35,38] [] 0 0 (by decide)),Z896,Z896⟩,⟨Z1630,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1630,Z1630⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,24,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3380,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z164,(zb 41 3 (by decide)),Z164,Z164⟩,⟨Z1106,(zp true [14,19,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1889,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z1889,Z1889⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z386,(zp true [7,62] [32] 0 0 (by decide)),Z386,Z386⟩,⟨(R u90 Z1283 90),(zp true [19,31,61] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u56 Z2069 56),(zp false [23,27] [40] 1 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z617,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z617,Z617⟩,⟨(R u85 Z1503 85),(zp true [26,31,62] [] 0 0 (by decide)),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 Z3215 64),(zp false [18,39,54] [] 0 0 (by decide)),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R Z962 u23 23),(zp true [7,47,61] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1677 u94 94) u128 128),(zp true [35,37,62] [] 0 0 (by decide)),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R Z2486 u128 128),(zp false [3,30,39] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3439,(zp false [30,39,54] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 19 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1001,(zp true [11,21,61] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1780,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1780,Z1780⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 48 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u87 Z1179 87),(zp true [14,31,47] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1969,(zp false [6,27] [46] 0 1 (by decide)),Z1969,Z1969⟩,⟨Z2778,(zp false [6,17,53] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z459,(zp true [19,61] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1360,(zp true [21,26,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [27,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z747 u16 16),(zp true [7,19,38] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1585,(zp true [28,31,47] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u64 (R u56 Z3275 56) 64),(zp false [23,33,51] [] 0 0 (by decide)),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 30 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1021,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1021,Z1021⟩,⟨Z1840,(R (zp true [59,61,62] [] 0 0 (by decide)) u124 124),Z1840,Z1840⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z321 u23 23),(zb 59 0 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1201,(zp true [14,47,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2018,(zp false [17,18] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R u87 Z2833 87),(zp false [6,30,54] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [28,37] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1410,(zp true [21,35,61] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,30,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z817 78),(zp true [7,28,31] [] 0 0 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u87 Z1612 87),(zp true [31,35,37] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3324,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 37 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1037,(zp true [11,47,62] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1875,(zp false [3,51] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2647 56),(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z357,(zp true [7,26] [32] 0 0 (by decide)),Z357,Z357⟩,⟨Z1238,(zp true [19,26,62] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2056,(zp false [18,23] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [35,41] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1441 90),(R (zp true [21,59,61] [] 0 0 (by decide)) u124 124),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk107.2.1.1.1.2.1,(zp false [51,53] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3173 64),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z907 u26 26),(zp true [7,35,62] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u64 Z1638 64),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,27,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3393,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z177,(zb 42 2 (by decide)),Z177,Z177⟩,⟨Z1110,(zp true [14,21,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u113 (R u85 Z2714 85) 113),(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z397,(zp true [11,31] [32] 0 1 (by decide)),Z397,Z397⟩,⟨(R Z1306 u81 81),(zp true [19,35,62] [] 0 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2080,(zp false [23,30] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨Z2949,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [59,62] [16] 0 0 (by decide)) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1515 u94 94),(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3255,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3255,Z3255⟩⟩,⟨⟨(R u87 Z979 87),(zp true [7,61,62] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3464,(zp false [39,51,53] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 23 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1005,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1005,Z1005⟩,⟨bk43.1.1.2.1.2.2,(zp true [38,47,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z251,(zb 51 5 (by decide)),Z251,Z251⟩,⟨(R u87 Z1183 87),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1983,(zp false [6,53] [40] 1 0 (by decide)),Z1983,Z1983⟩,⟨(R Z2782 u120 120),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [21,37] [32] 0 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1371,(zp true [21,28,31] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2176,(zp false [27,54] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z772,(zp true [7,21,26] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1599,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1599,Z1599⟩,⟨bk109.1.2.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 (R u56 Z3279 56) 64),(zp false [23,39,54] [] 0 0 (by decide)),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 11 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1025,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1025,Z1025⟩,⟨Z1850,(zp false [3,17] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z332 87),(zb 59 5 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u56 Z1216 56),(zp true [19,21,28] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2032,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2032,Z2032⟩,⟨(R u56 Z2843 56),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1418,(zp true [21,37,61] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.1.2.1.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z821,(zp true [7,31,35] [] 0 0 (by decide)),Z821,Z821⟩,⟨(R u87 Z1616 87),(zp true [31,35,62] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,23,27] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3328,(zp false [27,30,54] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,(zb 38 0 (by decide)),Z141,Z141⟩,⟨(R u87 (R u85 Z1070 85) 87),(zp true [14,19,26] [] 0 0 (by decide)),(R u87 (R u85 Z1070 85) 87),(R u87 (R u85 Z1070 85) 87)⟩,⟨Z1879,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u70 70),Z1879,Z1879⟩,⟨Z2670,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z365,(zp true [7,31] [32] 0 1 (by decide)),Z365,Z365⟩,⟨Z1254,(zp true [19,28,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u56 Z2061 56),(zp false [18,30] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2859 56),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z602,(zp true [37,61] [32] 0 1 (by decide)),Z602,Z602⟩,⟨(R u90 Z1451 90),(zp true [26,28,47] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2241 107),(zp false [53,54] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3201,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u90 Z923 90),(zp true [7,37,61] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1656,(zp true [31,47,61] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨Z2435,(zp false [3,27,54] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3412,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z184,(zb 44 1 (by decide)),Z184,Z184⟩,⟨Z1114,(zp true [14,26,47] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1943,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),Z1943,Z1943⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R Z401 u70 70),(zp true [14,19] [32] 0 1 (by decide)),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u90 Z1341 90),(zp true [19,38,47] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2088,(zp false [23,51] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨(R Z2972 u26 26),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,11,31] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [26,38,62] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,6,23] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R Z3262 u128 128),(zp false [23,27,53] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z989,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z989,Z989⟩,⟨Z1742,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1742,Z1742⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3489,(zp false [51,53,57] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 18 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z994,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z994,Z994⟩,⟨Z1768,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1768,Z1768⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z190,(zb 47 1 (by decide)),Z190,Z190⟩,⟨(R u85 Z1128 85),(zp true [14,28,47] [] 0 0 (by decide)),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1959,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),Z1959,Z1959⟩,⟨(R u56 Z2750 56),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,47] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1349 90),(zp true [19,41,62] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2099 u120 120),(zp false [23,57] [40] 1 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u90 Z2990 90),(zp false [17,23,24] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(zp true [7,14,31] [] 0 0 (by decide)),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1573,(R (zp true [26,59,61] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,⟨bk45.1.2.1.2.1,(zp false [3,6,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u64 Z3268 64),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 27 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1012,(zp true [11,31,35] [] 0 0 (by decide)),Z1012,Z1012⟩,⟨bk107.1.1.2.2.1.2,(zp true [41,47,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z271 u14 14),(m.conC 9 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u87 (R u85 Z1188 85) 87),(zp true [14,38,61] [] 0 0 (by decide)),(R u87 (R u85 Z1188 85) 87),(R u87 (R u85 Z1188 85) 87)⟩,⟨(R Z1993 u70 70),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2787,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [21,61] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1389,(zp true [21,31,38] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨Z2196,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2196,Z2196⟩,⟨(R u64 Z3065 64),(zp false [17,27,57] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u78 Z806 78),(zp true [7,21,61] [] 0 0 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1604,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1604,Z1604⟩,⟨(R u109 Z2328 109),(zp false [3,17,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),(zp false [23,53,57] [] 0 0 (by decide)),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1030,(zp true [11,38,62] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1862,(zp false [3,27] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u87 Z342 87),(m.conC 6 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1222 u23 23),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2048,(zp false [17,39] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z559,(zp true [31,38] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1423,(zp true [21,41,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.1.1,(zp false [33,51] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,31,61] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1626,(zp true [31,37,61] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,23,51] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3373,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z159,(zb 41 0 (by decide)),Z159,Z159⟩,⟨(R u87 (R u85 Z1084 85) 87),(zp true [14,19,47] [] 0 0 (by decide)),(R u87 (R u85 Z1084 85) 87),(R u87 (R u85 Z1084 85) 87)⟩,⟨Z1886,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1886,Z1886⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1278 u26 26),(zp true [19,31,41] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u56 Z2066 56),(zp false [18,57] [46] 0 1 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z614,(zp true [38,61] [32] 0 1 (by decide)),Z614,Z614⟩,⟨Z1470,(zp true [26,31,47] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3209 u94 94),(zp false [18,33,51] [] 0 0 (by decide)),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z958 u23 23),(zp true [7,41,61] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1673 u94 94) u128 128),(zp true [35,37,38] [] 0 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2483,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2483,Z2483⟩,⟨Z3433,(zp false [30,33,51] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 18 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z998,(zp true [11,21,41] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1774,(R (zp true [37,59,61] [] 0 0 (by decide)) u124 124),Z1774,Z1774⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z194,(zb 47 5 (by decide)),Z194,Z194⟩,⟨(R u87 (R u85 Z1176 85) 87),(zp true [14,31,35] [] 0 0 (by decide)),(R u87 (R u85 Z1176 85) 87),(R u87 (R u85 Z1176 85) 87)⟩,⟨Z1964,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1964,Z1964⟩,⟨Z2769,(zp false [6,17,23] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [19,35] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [19,59,61] [] 0 0 (by decide)) u124 124),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2999,(zp false [17,23,33] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(zp true [7,19,21] [] 0 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1579,(zp true [28,31,37] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u64 (R u56 Z3272 56) 64),(zp false [23,30,51] [] 0 0 (by decide)),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 29 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1018,(zp true [11,31,61] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨bk107.1.2.1.1.1,(R (zp true [47,59,61] [] 0 0 (by decide)) u124 124),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z302,(zb 57 3 (by decide)),Z302,Z302⟩,⟨(R u87 Z1193 87),(zp true [14,41,62] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1997,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Z1997,Z1997⟩,⟨Z2830,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z512,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z512,Z512⟩,⟨Z1407,(zp true [21,31,61] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2204,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2204,Z2204⟩,⟨Z3076,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z814 78),(zp true [7,26,47] [] 0 0 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1608,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),Z1608,Z1608⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3320,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 35 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1034,(zp true [11,41,62] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1867,(zp false [3,33] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨(R u56 Z2640 56),(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z353,(zp true [7,11] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R u87 Z1232 87),(zp true [19,26,31] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u56 Z2052 56),(zp false [17,54] [46] 0 1 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2852 56),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [31,61] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1433,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1433,Z1433⟩,⟨bk107.1.2.2.1.1,(zp false [39,53] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3158,(zp false [18,23,39] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R Z904 u26 26),(zp true [7,35,47] [] 0 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u64 Z1632 64),(zp true [31,38,61] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,24,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3384,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z165,(zb 41 4 (by decide)),Z165,Z165⟩,⟨Z1107,(zp true [14,21,31] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1890,(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),Z1890,Z1890⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z388,(zp true [11,14] [32] 0 1 (by decide)),Z388,Z388⟩,⟨(R u90 Z1284 90),(zp true [19,31,62] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2076,(zp false [23,27] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z618,(zp true [47,61] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R u85 Z1506 85),(zp true [26,35,37] [] 0 0 (by decide)),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 Z3220 64),(zp false [18,51,53] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u87 Z967 87),(zp true [7,47,62] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1678,(zp true [35,38,47] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3460,(zp false [30,51,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 21 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1002,(zp true [11,21,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1781,(zp true [38,41,61] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u85 bk65.2.2.1.2.2.2 85),(zb 51 1 (by decide)),(R u85 bk65.2.2.1.2.2.2 85),(R u85 bk65.2.2.1.2.2.2 85)⟩,⟨(R u87 Z1180 87),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1972,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1972,Z1972⟩,⟨Z2779,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z463,(zp true [19,62] [32] 0 1 (by decide)),Z463,Z463⟩,⟨Z1361,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1361,Z1361⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [27,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.1.1,(zp false [17,23,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1588,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1588,Z1588⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u64 Z3276 64),(zp false [23,33,53] [] 0 0 (by decide)),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1022,(zp true [11,35,61] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1841,(zp false [23] [40,46] 0 1 (by decide)),Z1841,Z1841⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z323 u23 23),(zb 59 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1212,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1212,Z1212⟩,⟨Z2020,(zp false [17,23] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2834 u120 120),(zp false [6,39,51] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [28,38] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1411,(zp true [21,35,62] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk45.2.2.1.2.2.2,(zp false [17,30,51] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z818 78),(zp true [7,28,47] [] 0 0 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u87 Z1613 87),(zp true [31,35,38] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk109.2.2.1.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3325,(zp false [27,30,39] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 37 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1038,(R (zp true [11,59,61] [] 0 0 (by decide)) u124 124),Z1038,Z1038⟩,⟨Z1876,(zp false [3,53] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨Z2648,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2648,Z2648⟩⟩,⟨⟨Z359,(zp true [7,28] [32] 0 0 (by decide)),Z359,Z359⟩,⟨Z1241,(zp true [19,28,31] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R u56 Z2057 56),(zp false [18,27] [46] 0 1 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2856 56),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1442 90),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.1.2.1.2.2.2,(zp false [51,57] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3176,(zp false [18,27,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R Z908 u26 26),(zp true [7,37,38] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u64 Z1640 64),(zp true [31,41,61] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,27,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3394,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z179,(zb 42 3 (by decide)),Z179,Z179⟩,⟨Z1111,(zp true [14,26,28] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z398,(zp true [11,38] [32] 0 1 (by decide)),Z398,Z398⟩,⟨(R u90 Z1335 90),(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2082,(zp false [23,30] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨Z2958,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [59,62] [32] 0 0 (by decide)) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1521,(zp true [26,37,61] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3258 u128 128),(zp false [23,27,30] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u87 Z980 87),(zp true [11,14,19] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [35,41,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3465,(zp false [39,51,54] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 24 0 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1006,(zp true [11,26,61] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z260,(zb 53 2 (by decide)),Z260,Z260⟩,⟨(R u87 Z1184 87),(zp true [14,35,62] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1986,(zp false [6,54] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨(R Z2783 u120 120),(zp false [6,23,30] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [21,47] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1383,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1383,Z1383⟩,⟨Z2177,(zp false [27,57] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,27,33] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z773,(zp true [7,21,31] [] 0 0 (by decide)),Z773,Z773⟩,⟨(R u87 Z1600 87),(zp true [28,35,62] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u64 Z3280 64),(zp false [23,39,57] [] 0 0 (by decide)),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 33 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1026,(zp true [11,37,61] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z1853,(zp false [3,18] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z333,(m.conC 0 (by decide)),Z333,Z333⟩,⟨(R u56 Z1217 56),(zp true [19,21,31] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2043,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2043,Z2043⟩,⟨(R u56 Z2844 56),(zp false [9,23,53] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [28,61] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1419,(zp true [21,37,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u43 Z2225 43),(zp false [30,53] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.2.1.1,(zp false [17,39,53] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z822,(zp true [7,31,37] [] 0 0 (by decide)),Z822,Z822⟩,⟨Z1617,(zp true [31,37,38] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3339,(zp false [27,33,51] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z146,(zb 38 1 (by decide)),Z146,Z146⟩,⟨(R u87 (R u85 Z1071 85) 87),(zp true [14,19,28] [] 0 0 (by decide)),(R u87 (R u85 Z1071 85) 87),(R u87 (R u85 Z1071 85) 87)⟩,⟨Z1880,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1880,Z1880⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z366,(zp true [7,35] [32] 0 0 (by decide)),Z366,Z366⟩,⟨Z1266,(zp true [19,28,62] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2062,(zp false [18,51] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z605,(zp true [37,62] [32] 0 1 (by decide)),Z605,Z605⟩,⟨(R u90 Z1453 90),(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2242,(zp false [53,57] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨(R Z3205 u128 128),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u90 Z924 90),(zp true [7,37,62] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1657,(zp true [31,47,62] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨(R Z2457 u16 16),(zp false [3,27,57] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3415,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z186,(zb 44 2 (by decide)),Z186,Z186⟩,⟨Z1115,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1115,Z1115⟩,⟨Z1950,(R (zp false [5,39] [46] 0 1 (by decide)) u70 70),Z1950,Z1950⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R Z402 u70 70),(zp true [14,28] [32] 0 1 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u90 Z1342 90),(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2090,(zp false [23,51] [46] 0 1 (by decide)),Z2090,Z2090⟩,⟨Z2978,(zp false [17,18,39] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1541 u26 26),(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,6,27] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3263,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3263,Z3263⟩⟩,⟨⟨Z990,(zp true [11,14,61] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1748,(zp true [35,61,62] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk113.1.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3491,(zp false [51,54,57] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
