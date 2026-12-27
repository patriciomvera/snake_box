import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s41493 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16712130791) (lf 1071947978161569804) (lf 90117)) (node (lf 720663361889681550) (lf 878301993096364056) (lf 1071953475719888944) (lf 720663361889681550)) (node (lf 66524816023593) (lf 900803493190025240) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762089264516544363790356) (lf 9298113878533520130106) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 79791760605864921497911300) (lf 1729450434685042752) (lf 8781415869095107444750) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 102265520603182) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576082975) (lf 9150422816960100646942) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728667) (lf 116009885581324) (lf 1728667) (lf 1728667))) (node (node (lf 927828394254614662) (lf 3260715) (lf 101165807665208) (lf 927828394254614662)) (node (lf 26941055131661) (lf 1008919579315667022) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512007) (lf 9150503887250951602216) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 130856044576828) (lf 6778560549) (lf 6778560549))) (node (node (lf 12282175639) (lf 3318163) (lf 792724797909237798) (lf 12282175639)) (node (lf 32439284424723) (lf 1134986279256440848) (lf 32439284424723) (lf 32439284424723)) (node (lf 100948774286038799349235726) (lf 900825483422728238) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980222125) (lf 792708305234821128) (lf 16980222125) (lf 16980222125)))) (node (node (node (lf 1597575) (lf 136905641238745) (lf 936845484885409804) (lf 1597575)) (node (lf 12953329809) (lf 878296495940796446) (lf 936849882932019256) (lf 12953329809)) (node (lf 12953526425) (lf 7527136356769936703512) (lf 12953526425) (lf 12953526425)) (node (lf 581655) (lf 9298086860234290741312) (lf 581655) (lf 581655))) (node (node (lf 7379454313395251101828) (lf 3293449) (lf 882783596854083598) (lf 7379454313395251101828)) (node (lf 31339370061833) (lf 927848737836482614) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362592317) (lf 8265069173412979130398) (lf 4362592317) (lf 4362592317)) (node (lf 14832804045) (lf 950352989795991572) (lf 14832804045) (lf 14832804045))) (node (node (lf 97316511015049) (lf 3506487) (lf 1044949473497514064) (lf 97316511015049)) (node (lf 26941189349391) (lf 5829855753602429288464) (lf 26941189349391) (lf 26941189349391)) (node (lf 99135754527527676485861384) (lf 1008900880973807660) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 1044909887320064008) (lf 16577798375) (lf 16577798375))) (node (node (lf 88520954929289) (lf 3285391) (lf 1071947978161750054) (lf 88520954929289)) (node (lf 12416606357) (lf 8265006115321614434320) (lf 12416606357) (lf 12416606357)) (node (lf 1071970524325265550) (lf 1135020364117164078) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 909417) (lf 936823494652952584) (lf 909417) (lf 909417)))) (node (node (node (lf 4630814725) (lf 16980599019) (lf 936856480001851404) (lf 4630814725)) (node (lf 1466531) (lf 819747502097350696) (lf 8560172060188781084734) (lf 1466531)) (node (lf 34638576115755) (lf 9298086838244058185752) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 9298276015816687157320) (lf 8120901717) (lf 8120901717))) (node (node (lf 42332338626571) (lf 3195157) (lf 7674584206371291693076) (lf 42332338626571)) (node (lf 97318121808009) (lf 1116999922454822970) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115221553312) (lf 9297933724652820332584) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709823778976) (lf 950356289807319082) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 3422740499) (lf 3547567) (lf 8560054952304818077732) (lf 3422740499)) (node (lf 61026049777679) (lf 7084261372214724771856) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 7822284272944942678060) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915977) (lf 8559955857719852957704) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2080595987) (lf 3424633) (lf 9002803834970951778346) (lf 2080595987)) (node (lf 31339772796967) (lf 9150512881256066826256) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395921) (lf 8265042165009354391606) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846348531) (lf 747675606019325964) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 10134610055) (lf 16577847487) (lf 7010501416418004992014) (lf 10134610055)) (node (lf 30239724199943) (lf 878304193461829676) (lf 30239724199943) (lf 30239724199943)) (node (lf 68723839311931) (lf 8264916051025648255006) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564270233) (lf 9298276022413756923988) (lf 14564270233) (lf 14564270233))) (node (node (lf 43432789794823) (lf 3178789) (lf 1044925284241702948) (lf 43432789794823)) (node (lf 32438747504683) (lf 1135012670153392192) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713432342661) (lf 7822257249148155150376) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 1044951123838697520) (lf 1990887) (lf 1990887))) (node (node (lf 1253525) (lf 3539277) (lf 936838887815741476) (lf 1253525)) (node (lf 3288702993) (lf 774698303832293392) (lf 3288702993) (lf 3288702993)) (node (lf 42336231399437) (lf 9298113870836938735660) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 6494001586253917896712) (lf 7181262891) (lf 7181262891))) (node (node (lf 14765260954) (lf 864780748316999696) (lf 7674728333653995716650) (lf 14765260954)) (node (lf 105015642742935) (lf 756688303369289752) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229322191048) (lf 7822284280641524072506) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139104933028069) (lf 104464342564876) (lf 139104933028069) (lf 139104933028069))))) (node (node (node (node (lf 548871) (lf 2023655) (lf 93462515236876) (lf 548871)) (node (lf 855771350710796430) (lf 900827138058944536) (lf 7674728336952530599984) (lf 855771350710796430)) (node (lf 11511308769138242404392) (lf 1134990677302951960) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 134704738771093) (lf 7527172407557188288576) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 92919001325703) (lf 3219847) (lf 7231916388498450808846) (lf 92919001325703)) (node (lf 31339370061863) (lf 112163272884270) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405471) (lf 7600923336363444011038) (lf 106115691405471) (lf 106115691405471)) (node (lf 1126020867216195738) (lf 14160461836) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 44531361898509) (lf 3457327) (lf 1071957877122252856) (lf 44531361898509)) (node (lf 33538393350181) (lf 1135020368882270286) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 9298086847040151207976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 1044951125180874820) (lf 15638241445) (lf 15638241445))) (node (node (lf 12282224791) (lf 3473761) (lf 8560081975002093977638) (lf 12282224791)) (node (lf 11289920815357025861650) (lf 8264961079325340647440) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405666967755) (lf 1008911876090232878) (lf 131405666967755) (lf 131405666967755)) (node (lf 138554170245292) (lf 8560081958509419560968) (lf 138554170245292) (lf 138554170245292)))) (node (node (node (lf 1597587) (lf 1121531563521933528) (lf 97860561813516) (lf 1597587)) (node (lf 123705863905425) (lf 878307491057238046) (lf 8560145035292481929272) (lf 123705863905425)) (node (lf 16711622809) (lf 9150449835259330035736) (lf 16711622809) (lf 16711622809)) (node (lf 2023641) (lf 9150593972437638709312) (lf 2023641) (lf 2023641))) (node (node (lf 1138699) (lf 3195149) (lf 7674701296663068655630) (lf 1138699)) (node (lf 89464347826477860678565896) (lf 1116999922186387510) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 4362575929) (lf 9150539910550412492830) (lf 4362575929) (lf 4362575929)) (node (lf 1810637) (lf 14161281084) (lf 1810637) (lf 1810637))) (node (node (lf 114910844559503) (lf 3391803) (lf 6494001601647080685604) (lf 114910844559503)) (node (lf 61026184060967) (lf 6862873421732043227152) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614601) (lf 7084369473998944649260) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 6124958618387998687240) (lf 16040911047) (lf 16040911047))) (node (node (lf 101715631349909) (lf 3457393) (lf 7674728331454972461094) (lf 101715631349909)) (node (lf 16443138197) (lf 7600959357463881646096) (lf 16443138197) (lf 16443138197)) (node (lf 5436465229) (lf 1117015860944044078) (lf 5436465229) (lf 5436465229)) (node (lf 909361) (lf 7674701293364533772296) (lf 909361) (lf 909361)))) (node (node (node (lf 11074183301) (lf 2056379) (lf 7674512145478718750734) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 900827139132686376) (lf 9003056057440805912656) (lf 88255274378863047984037892)) (node (lf 105015911276715) (lf 9150593950447406153752) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 9150539935839179931724) (lf 6510288921) (lf 6510288921))) (node (node (lf 9887797105876965343236) (lf 3375385) (lf 792714902304587796) (lf 9887797105876965343236)) (node (lf 128104447385737) (lf 900827140743299136) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630403) (lf 1008898681950552104) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 950363986388828202) (lf 942181) (lf 942181))) (node (node (lf 12013707411) (lf 3260741) (lf 7010555471708161441828) (lf 12013707411)) (node (lf 1450033) (lf 9297870661063897497616) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443753096) (lf 8265042159511796252716) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899561) (lf 801728703729385480) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1269907) (lf 3219847) (lf 828755793951522858) (lf 1269907)) (node (lf 93696104730989123407855638) (lf 9298113855443775946768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436416017) (lf 9150503894947532996662) (lf 5436416017) (lf 5436416017)) (node (lf 66528306159701) (lf 855761998686830604) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 13356032135) (lf 16510730430) (lf 6272640660667535507470) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 878307491996762156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1423205656265465914) (lf 837756396002197534) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 761931) (lf 950352988990685192) (lf 761931) (lf 761931))) (node (node (lf 87420906365067) (lf 3309861) (lf 855775199403425830) (lf 87420906365067)) (node (lf 90068884532266470469812234) (lf 1008916280780783688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7822338331541218279556) (lf 7379562412976084877352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1044951123972915250) (lf 1925315) (lf 1925315))) (node (node (lf 1220741) (lf 3457359) (lf 7674701308757696561188) (lf 1220741)) (node (lf 91880723694654925561987088) (lf 7822194185559232315408) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12248998395249496195084) (lf 837769590141796398) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1925291) (lf 7231871349203642138632) (lf 1925291) (lf 1925291))) (node (node (lf 10551960965571011592206) (lf 954852740864573456) (lf 7010564485504485965872) (lf 10551960965571011592206)) (node (lf 9076653869361651925142) (lf 8264898033328603856920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008921229187940496) (lf 7600959380553625829434) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712114405) (lf 801730896981164044) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 1106053) (lf 8121147497) (lf 1044928579017981964) (lf 1106053)) (node (lf 15100813471) (lf 1008895936929988632) (lf 9002947953457562779696) (lf 15100813471)) (node (lf 12416639129) (lf 8264961083723387158552) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 9298059838636526469184) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 92919001325701) (lf 3293443) (lf 6789203537927871021070) (lf 92919001325701)) (node (lf 57728185999399) (lf 123158389325870) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575583) (lf 9298023791147809767454) (lf 12953575583) (lf 12953575583)) (node (lf 8389402717) (lf 950352989393338382) (lf 8389402717) (lf 8389402717))) (node (node (lf 26939175837705) (lf 3309873) (lf 114359947362364) (lf 26939175837705)) (node (lf 11068316686594672508964) (lf 1135023667417153620) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 57729259986953) (lf 9298275998224501112872) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 738665108095467528) (lf 16443547845) (lf 16443547845))) (node (node (lf 31337759285257) (lf 3228003) (lf 828753594928267302) (lf 31337759285257)) (node (lf 12550824083) (lf 7822257235954015617040) (lf 12550824083) (lf 12550824083)) (node (lf 131405666967695) (lf 1117002666804314158) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960527) (lf 828737102253850632) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 1409359877) (lf 1121531562716496056) (lf 1044936275599491084) (lf 1409359877)) (node (lf 1335331) (lf 954870333990141982) (lf 1044939574134423612) (lf 1335331)) (node (lf 9150449853405433495704) (lf 9150485864056349065240) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1728663) (lf 8265060189303468556360) (lf 1728663) (lf 1728663))) (node (node (lf 80396297311661228071944203) (lf 3162383) (lf 8560226076996030562318) (lf 80396297311661228071944203)) (node (lf 128104447402149) (lf 900822190994817082) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691389105) (lf 9298275992726942973982) (lf 106115691389105) (lf 106115691389105)) (node (lf 778271) (lf 116009483075620) (lf 778271) (lf 778271))) (node (node (lf 114910844690577) (lf 3244349) (lf 7674593222366639472676) (lf 114910844690577)) (node (lf 34637770743847) (lf 7600743184681767469072) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912455598217) (lf 7084387488397454164012) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 639585917903945736) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 119307817394313) (lf 3195253) (lf 6567833617236861780010) (lf 119307817394313)) (node (lf 16443023509) (lf 9298059812248247402512) (lf 16443023509) (lf 16443023509)) (node (lf 44535523123217) (lf 7379535399074901999670) (lf 44535523123217) (lf 44535523123217)) (node (lf 7047094321) (lf 8781532959386884407304) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1006706695) (lf 8389566525) (lf 87970460172302) (lf 1006706695)) (node (lf 95119098552453) (lf 1116985077504344104) (lf 95119098552453) (lf 95119098552453)) (node (lf 138001528610987) (lf 7379454321087469649950) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272277) (lf 9298276018015710412876) (lf 15101272277) (lf 15101272277))) (node (node (lf 9887797121270329483268) (lf 3490073) (lf 936830091722719252) (lf 9887797121270329483268)) (node (lf 128105521160329) (lf 918841539252813888) (lf 128105521160329) (lf 128105521160329)) (node (lf 55531042054213) (lf 7084369471799921393704) (lf 55531042054213) (lf 55531042054213)) (node (lf 942187) (lf 1071972721200316458) (lf 942187) (lf 942187))) (node (node (lf 46730922074117) (lf 3375433) (lf 801730897652367396) (lf 46730922074117)) (node (lf 35737416622121) (lf 6862945479326081286160) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302214667) (lf 8265060173910305767468) (lf 5302214667) (lf 5302214667)) (node (lf 1117020816129425576) (lf 936836692550746120) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12550660251) (lf 734170311808974864) (lf 855777391849996330) (lf 12550660251)) (node (lf 101717107957911) (lf 711652307095502872) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858316945) (lf 9150539923744552026166) (lf 114912858316945) (lf 114912858316945)) (node (lf 13724936101522781798484) (lf 765693303332175884) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 40133852209159) (lf 8389599297) (lf 7010510423617259749390) (lf 40133852209159)) (node (lf 127005875314855) (lf 1008900885470511148) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244535) (lf 1134993975837835294) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 116007604027400) (lf 614427) (lf 614427))) (node (node (lf 113810124972175) (lf 3227943) (lf 828755800662409258) (lf 113810124972175)) (node (lf 837764100167843978) (lf 1135017070347386952) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1630279) (lf 9150449844055423057960) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 950367285863284792) (lf 1597603) (lf 1597603))) (node (node (lf 1237015) (lf 3473749) (lf 8560226089090658467876) (lf 1237015)) (node (lf 106114751733905) (lf 819734300642885648) (lf 106114751733905) (lf 106114751733905)) (node (lf 13758980293) (lf 1116992771199516718) (lf 13758980293) (lf 13758980293)) (node (lf 16846250155) (lf 6494019600652427411464) (lf 16846250155) (lf 16846250155))) (node (node (lf 86441664369572064459407374) (lf 1116982327450206224) (lf 7231952435987167510576) (lf 86441664369572064459407374)) (node (lf 1515577) (lf 7084324427007554584600) (lf 1515577) (lf 1515577)) (node (lf 1728707) (lf 9298059835337991585850) (lf 1728707) (lf 1728707)) (node (lf 16980549845) (lf 882795691481792524) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 1597573) (lf 8121032761) (lf 828759092217905164) (lf 1597573)) (node (lf 123708011454623) (lf 1116999920173121560) (lf 7231979458684443410482) (lf 123708011454623)) (node (lf 101717107875993) (lf 8264979098121896673304) (lf 101717107875993) (lf 101717107875993)) (node (lf 974937) (lf 9150503900445091135552) (lf 974937) (lf 974937))) (node (node (lf 110512261177481) (lf 3383707) (lf 7231952417295469838350) (lf 110512261177481)) (node (lf 57727649128485) (lf 138551552344110) (lf 57727649128485) (lf 57727649128485)) (node (lf 864796144299327646) (lf 7822338308443889827870) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305045) (lf 116008006680590) (lf 15101305045) (lf 15101305045))) (node (node (lf 10035389090457605750796) (lf 3277107) (lf 1044939577892864062) (lf 10035389090457605750796)) (node (lf 11879686309) (lf 1135030259721961539) (lf 11879686309) (lf 11879686309)) (node (lf 57729796874249) (lf 900814488306303020) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 74770817318920) (lf 7449944167) (lf 7449944167))) (node (node (lf 84628054252196339615170568) (lf 3178857) (lf 855775192826740774) (lf 84628054252196339615170568)) (node (lf 133602945163411) (lf 7379562399781945344016) (lf 133602945163411) (lf 133602945163411)) (node (lf 1071971074416656582) (lf 1117004865827602478) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13503516619794991923246) (lf 8781478916191355863048) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 2483134469) (lf 8255332411) (lf 127550328635404) (lf 2483134469)) (node (lf 417827) (lf 1116999920575774750) (lf 1044949469739221052) (lf 417827)) (node (lf 33539064487979) (lf 9150503878454858579992) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108004269683425430) (lf 8265096218100487585864) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 11476885643) (lf 3457297) (lf 9003056021156922195982) (lf 11476885643)) (node (lf 101716168335497) (lf 954870335869190202) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115624272048) (lf 7379472340983537303592) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709622460577) (lf 950360687585460262) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 936845490254913678) (lf 3162431) (lf 6789167521225479897124) (lf 936845490254913678)) (node (lf 61027123585067) (lf 9297843639466133225488) (lf 61027123585067) (lf 61027123585067)) (node (lf 119311039013001) (lf 9297996777246626889772) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121032745) (lf 8559928836122088685576) (lf 8121032745) (lf 8121032745))) (node (node (lf 7969822186296669536392) (lf 3252619) (lf 7231916403891613597738) (lf 7969822186296669536392)) (node (lf 134152365310100) (lf 9150503874056812068880) (lf 134152365310100) (lf 134152365310100)) (node (lf 53331750395977) (lf 7379562420672666271798) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 8781695088973470040072) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 9597689991) (lf 139105000128732) (lf 6125057700878335901710) (lf 9597689991)) (node (lf 15369347237) (lf 94568939110444) (lf 15369347237) (lf 15369347237)) (node (lf 1126004372998078618) (lf 774706000413687838) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272265) (lf 9298167932724164952142) (lf 15101272265) (lf 15101272265))) (node (node (lf 25840603766799) (lf 3440927) (lf 828752502127525924) (lf 25840603766799)) (node (lf 8560118005452542083208) (lf 1008911880586788928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681115941660810297348) (lf 9150404808059149271080) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 116010288382000) (lf 1990885) (lf 1990885))) (node (node (lf 1243039678253408260) (lf 3539273) (lf 7010591500505180471332) (lf 1243039678253408260)) (node (lf 4362477615) (lf 7822176171160722800656) (lf 4362477615) (lf 4362477615)) (node (lf 15772278987) (lf 9150512896649229615148) (lf 15772278987) (lf 15772278987)) (node (lf 1117020815994978472) (lf 738665109706276872) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14832378005) (lf 878294295977984016) (lf 1071950177185005610) (lf 14832378005)) (node (lf 135802505339063) (lf 8264852997332330070040) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 9298276005921082507318) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712114419) (lf 93469226123276) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 40133852274697) (lf 991329) (lf 6789167509130851991566) (lf 40133852274697)) (node (lf 1035920284480454790) (lf 1116987273641484332) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356211743) (lf 9150404802561591132190) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 116008006303756) (lf 2056413) (lf 2056413))) (node (node (lf 7600770206283894702214) (lf 3457321) (lf 801737501433020464) (lf 7600770206283894702214)) (node (lf 1053944578863022218) (lf 1008918479804039244) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302181895) (lf 9150485872852442087464) (lf 5302181895) (lf 5302181895)) (node (lf 7047258181) (lf 1098994319904112696) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080563207) (lf 3473751) (lf 7010528451209908797478) (lf 2080563207)) (node (lf 105564995944592) (lf 927820693310390288) (lf 105564995944592) (lf 105564995944592)) (node (lf 990906280989769924) (lf 927843783054671918) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15772262573) (lf 7674611221371986198536) (lf 15772262573) (lf 15772262573))) (node (node (lf 105014166282391) (lf 878288798956634136) (lf 855780690384879664) (lf 105014166282391)) (node (lf 31339772715033) (lf 9150359763266782461976) (lf 31339772715033) (lf 31339772715033)) (node (lf 64327672045637) (lf 8265069188806141919290) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 1098968476816801804) (lf 8121147447) (lf 8121147447)))))) (node (node (node (node (node (lf 155653) (lf 16712130743) (lf 792726996127137804) (lf 155653)) (node (lf 855771900802187414) (lf 878304192119652376) (lf 1098975073886765104) (lf 855771900802187414)) (node (lf 66524816023577) (lf 927825091356901400) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762974726248130400632852) (lf 9150593969139103825978) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 79791760605869319544422404) (lf 3162371) (lf 6789194530728616263694) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 107214866432046) (lf 31338833174565) (lf 31338833174565)) (node (lf 34638307647519) (lf 9297996769550045495326) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056395) (lf 116010288283660) (lf 2056395) (lf 2056395))) (node (node (lf 1187857) (lf 3309867) (lf 882806692772347960) (lf 1187857)) (node (lf 33538124898341) (lf 1117005968225271886) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503843527) (lf 9298077839840896450600) (lf 15503843527) (lf 15503843527)) (node (lf 1908965) (lf 134154579509308) (lf 1908965) (lf 1908965))) (node (node (lf 10671546515) (lf 3375457) (lf 7010555472807673069606) (lf 10671546515)) (node (lf 11289668611578869858322) (lf 7084369458605781860368) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100949364644900102929465358) (lf 918839882200645678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554170441932) (lf 7010555456314998652936) (lf 138554170441932) (lf 138554170441932)))) (node (node (node (lf 1204363) (lf 136905641238713) (lf 1044931877552914444) (lf 1204363)) (node (lf 15100813457) (lf 107212987285534) (lf 1044936275599523896) (lf 15100813457)) (node (lf 16711688377) (lf 7600923333064909127704) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038938879508502) (lf 8265096213702441074752) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 7379454317793297612932) (lf 3326217) (lf 936826793187835918) (lf 7379454317793297612932)) (node (lf 57728186064937) (lf 1008906383028650038) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356228145) (lf 9150512888952648220702) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353237) (lf 116009886548010) (lf 16980353237) (lf 16980353237))) (node (node (lf 114908697059465) (lf 3178809) (lf 1098992669026058320) (lf 114908697059465)) (node (lf 61026184060971) (lf 6198790635077291409424) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455614661) (lf 1116987273641312300) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1071931485486940168) (lf 15638257863) (lf 15638257863))) (node (node (lf 101715631349911) (lf 3342703) (lf 7674701309857208188966) (lf 101715631349911)) (node (lf 16443187379) (lf 9150449830861283524624) (lf 16443187379) (lf 16443187379)) (node (lf 1712209) (lf 1008922871206674478) (lf 1712209) (lf 1712209)) (node (lf 7449944145) (lf 1044909887320457224) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 10000343173) (lf 16980598971) (lf 1044949469739221004) (lf 10000343173)) (node (lf 1351717) (lf 878301994170105896) (lf 8560226103384309628990) (lf 1351717)) (node (lf 67623924949035) (lf 8265096191712208519192) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385241) (lf 7822347340931912024140) (lf 5973385241) (lf 5973385241))) (node (node (lf 42332338626565) (lf 3227925) (lf 6494019607249497178132) (lf 42332338626565)) (node (lf 128104984289445) (lf 1135009371618508858) (lf 128104984289445) (lf 128104984289445)) (node (lf 565315) (lf 819747494782418984) (lf 565315) (lf 565315)) (node (lf 123709555343520) (lf 950357389318963242) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 3422773267) (lf 3178821) (lf 8781415881189735350308) (lf 3422773267)) (node (lf 61027123585039) (lf 7822131135164449013776) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560226109437932765320) (lf 8265006130714777223212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915945) (lf 738678308946083848) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2080595979) (lf 3449251) (lf 801734196187250730) (lf 2080595979)) (node (lf 34638441930791) (lf 9298086833846011674640) (lf 34638441930791) (lf 34638441930791)) (node (lf 5436448785) (lf 9150485880549023481910) (lf 5436448785) (lf 5436448785)) (node (lf 16846315699) (lf 765690004797243404) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11208351879) (lf 16779231470) (lf 7674584203072756809742) (lf 11208351879)) (node (lf 56628540203047) (lf 864785690750451747) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723570860077) (lf 9150359766565317345310) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711884953) (lf 9298276029010826690656) (lf 16711884953) (lf 16711884953))) (node (node (lf 43433863667727) (lf 3195173) (lf 792724804620124198) (lf 43433863667727)) (node (lf 90067113590792198824411146) (lf 1135014321366990912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125908377247941) (lf 8264979106917989695528) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 1098994319367241776) (lf 1892547) (lf 1892547))) (node (node (lf 14295441557) (lf 3359055) (lf 1044925280483246116) (lf 14295441557)) (node (lf 4362477609) (lf 7084324422609508073488) (lf 4362477609) (lf 4362477609)) (node (lf 44535388872717) (lf 9150593961442522431532) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958123) (lf 6567788562548890320904) (lf 1958123) (lf 1958123))) (node (node (lf 14765211796) (lf 878307490117713936) (lf 8560172049193664806954) (lf 14765211796)) (node (lf 135802505322663) (lf 6715371531134182948888) (lf 135802505322663) (lf 135802505322663)) (node (lf 941365585509941392) (lf 8265006138411358617658) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104933028053) (lf 127554087092236) (lf 139104933028053) (lf 139104933028053))))) (node (node (node (node (lf 155659) (lf 2023607) (lf 855777391849848844) (lf 155659)) (node (lf 10805829785) (lf 918841536568459288) (lf 8560172052492199690288) (lf 10805829785)) (node (lf 11511308769138242289688) (lf 6863008534118911098904) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 134704470204565) (lf 7600959383852160712768) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 110512261111943) (lf 3227907) (lf 7674638246268285353998) (lf 110512261111943)) (node (lf 26940786663433) (lf 113262784528430) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575611) (lf 7822284265248361283614) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 127557509644300) (lf 1810525) (lf 1810525))) (node (node (lf 26939175854089) (lf 3522863) (lf 1098979474886524984) (lf 26939175854089)) (node (lf 26941055082509) (lf 1008922877850550356) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 9298113868637915480104) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 1099005866588143720) (lf 2007269) (lf 2007269))) (node (node (lf 12282159239) (lf 3514795) (lf 9002803832771928522790) (lf 12282159239)) (node (lf 12550856883) (lf 9150404794865009737744) (lf 12550856883) (lf 12550856883)) (node (lf 114912858300559) (lf 1116998268757737518) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135035764260307116) (lf 8781442887394336833544) (lf 1135035764260307116) (lf 1135035764260307116)))) (node (node (node (lf 7158066364012550996100) (lf 1121531563521933496) (lf 101159096745996) (lf 7158066364012550996100)) (node (lf 123708011454617) (lf 900827138461597726) (lf 7674728341350577111096) (lf 123708011454617)) (node (lf 136902151184553) (lf 9298023787849274884120) (lf 136902151184553) (lf 136902151184553)) (node (lf 1777815) (lf 9298167925027583557696) (lf 1777815) (lf 1777815))) (node (node (lf 1006739467) (lf 3244301) (lf 7674728318260832927758) (lf 1006739467)) (node (lf 97318121824421) (lf 1135014320695902262) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362575921) (lf 9298113863140357341214) (lf 4362575921) (lf 4362575921)) (node (lf 2072797) (lf 116012436684880) (lf 2072797) (lf 2072797))) (node (node (lf 97317584773257) (lf 3473723) (lf 6567788577942053109796) (lf 97317584773257)) (node (lf 34637904994319) (lf 7084234350616960499728) (lf 34637904994319) (lf 34637904994319)) (node (lf 128106595147913) (lf 8264961094718503436332) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 6272532570977943535624) (lf 16040911015) (lf 16040911015))) (node (node (lf 119307817394325) (lf 3482023) (lf 8560172046994641551398) (lf 119307817394325)) (node (lf 12416491669) (lf 7822320286348798918672) (lf 12416491669) (lf 12416491669)) (node (lf 44535523155985) (lf 1135030259721961518) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449747505) (lf 8560145008904202862600) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 13221666949) (lf 16846315707) (lf 765699907113009166) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 927848736896958504) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105015911276699) (lf 9298167903037351002136) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901705) (lf 9298113888429124780108) (lf 8120901705) (lf 8120901705))) (node (node (lf 81000834017446539126980612) (lf 3408153) (lf 7231916391796985692180) (lf 81000834017446539126980612)) (node (lf 101716705222793) (lf 918839882200645667) (lf 101716705222793) (lf 101716705222793)) (node (lf 1663171) (lf 1116985074618056744) (lf 1663171) (lf 1663171)) (node (lf 827427) (lf 950367284923760682) (lf 827427) (lf 827427))) (node (node (lf 12013723795) (lf 3293509) (lf 7674638258362913259556) (lf 12013723795)) (node (lf 35737416622125) (lf 6346436645261274316816) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663051) (lf 9150485875051465343020) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 828750301493657608) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1269899) (lf 3416479) (lf 7674674290458467172394) (lf 1269899)) (node (lf 93696104730989123407757334) (lf 9150593946049359642640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223377) (lf 9298077847537477845046) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867093) (lf 936826793187459084) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 7305658333200028598407) (lf 137455464202430) (lf 6567788565847425204238) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 900814494413422636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1423205656064114732) (lf 864777994169073694) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 761883) (lf 950356287525617672) (lf 761883) (lf 761883))) (node (node (lf 113809185431691) (lf 3326245) (lf 936839992696242214) (lf 113809185431691)) (node (lf 90068884532267569981440010) (lf 1117002669690388552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412634141899923931268) (lf 7527136365566029725736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1071972721737187378) (lf 1925283) (lf 1925283))) (node (node (lf 14295408773) (lf 3539279) (lf 8560145024297365651492) (lf 14295408773)) (node (lf 106114751766697) (lf 8264916043329066860560) (lf 106114751766697) (lf 106114751766697)) (node (lf 12249052440094493458444) (lf 864791188308672558) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846282987) (lf 7674593206973476683784) (lf 16846282987) (lf 16846282987))) (node (node (lf 10551960982613777399830) (lf 954870333050617872) (lf 7674647272159237783600) (lf 10551960982613777399830)) (node (lf 9076626847213796245654) (lf 9150341748868272947224) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 7822320309438543102010) (lf 1728595) (lf 1728595)) (node (lf 16712114389) (lf 828752495148040204) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 1138821) (lf 8121131113) (lf 1071950177184858124) (lf 1138821)) (node (lf 88521357598865) (lf 1008889885857701912) (lf 9003056039848619868208) (lf 88521357598865)) (node (lf 16711622839) (lf 9150404799263056248856) (lf 16711622839) (lf 16711622839)) (node (lf 9003002017000365523092) (lf 7600977398250670227520) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110512261111941) (lf 3318163) (lf 7010564466812788293646) (lf 110512261111941)) (node (lf 57727112241161) (lf 136350381572142) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819325111) (lf 8265042151815214858270) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 950356287928270862) (lf 6241820749) (lf 6241820749))) (node (node (lf 44531361882121) (lf 3162419) (lf 127554087092284) (lf 44531361882121)) (node (lf 97318390292645) (lf 1117015863829921888) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874309) (lf 819749693805674540) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 747672307484426248) (lf 16443547813) (lf 16443547813))) (node (node (lf 10330428896601853558792) (lf 3260771) (lf 7674674288259443916838) (lf 10330428896601853558792)) (node (lf 16308986035) (lf 8264979093723850162192) (lf 16308986035) (lf 16308986035)) (node (lf 131405532717255) (lf 1135017065582231598) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927759) (lf 7010591485112017682440) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 2483101701) (lf 1121530463204868280) (lf 104457765879820) (lf 2483101701)) (node (lf 303139) (lf 1008895937332641822) (lf 1071961172301299772) (lf 303139)) (node (lf 1531963) (lf 9298059816646293913624) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 9150503904843137646664) (lf 2023623) (lf 2023623))) (node (node (lf 10403045515) (lf 3293455) (lf 8781587005880947834894) (lf 10403045515)) (node (lf 101716705222823) (lf 900827140340645946) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691389089) (lf 774711497971826728) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 950352991003951142) (lf 1843297) (lf 1843297))) (node (node (lf 792721505079378056) (lf 3277117) (lf 8560036937906308562980) (lf 792721505079378056)) (node (lf 25841409253391) (lf 7822104113566684741648) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906181) (lf 7600896322462261133356) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 7010402333927667777544) (lf 1908841) (lf 1908841))) (node (node (lf 119309428072601) (lf 3228021) (lf 6789194546121779052586) (lf 119309428072601)) (node (lf 101167016476820) (lf 7600977371862391160848) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510223439) (lf 8264979114614571089974) (lf 6510223439) (lf 6510223439)) (node (lf 663601) (lf 8560226073697495678984) (lf 663601) (lf 663601)))) (node (node (node (lf 2617319431) (lf 8389369917) (lf 855771899660582926) (lf 2617319431)) (node (lf 11342749829) (lf 1116999921246863400) (lf 11342749829) (lf 11342749829)) (node (lf 138001260109995) (lf 8264898036627138740254) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 9150539936938691559502) (lf 14564368585) (lf 14564368585))) (node (node (lf 1171471) (lf 3522841) (lf 747687708834709540) (lf 1171471)) (node (lf 6789194545579406164104) (lf 927847087293972544) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 55531042086981) (lf 7379517376979811090472) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 1098994318964588586) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1243006692703223812) (lf 3408201) (lf 7010564478907416199204) (lf 1243006692703223812)) (node (lf 26941189333009) (lf 7084306408210998558736) (lf 26941189333009) (lf 26941189333009)) (node (lf 13893214411) (lf 9150503889449974857772) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 1044923083607834632) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12550627475) (lf 878285499884830736) (lf 882798990016872490) (lf 12550627475)) (node (lf 135802102669491) (lf 6862900447727854010392) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085573321) (lf 9298113876334496874550) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724936103172250566740) (lf 792714901499052044) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 13745036271621) (lf 1024097) (lf 7674593210272011567118) (lf 13745036271621)) (node (lf 127005875298439) (lf 1008913530458210348) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356244527) (lf 6863008537417445982238) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608356753915930) (lf 936823494854443016) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 113810124955787) (lf 3260711) (lf 93469226270762) (lf 113810124955787)) (node (lf 1053944578930204834) (lf 927853686511222860) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5302198343) (lf 9298023796645367906344) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 950373882933149752) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080579607) (lf 3539285) (lf 9002947946860493013028) (lf 2080579607)) (node (lf 864788446778294416) (lf 864770297587679248) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14027432133) (lf 1135007169977434158) (lf 14027432133) (lf 14027432133)) (node (lf 15772246187) (lf 6789167505832317108232) (lf 15772246187) (lf 15772246187))) (node (node (lf 88521357615247) (lf 1116999919636250640) (lf 7674674293757002055728) (lf 88521357615247)) (node (lf 35737953558569) (lf 7379472332187444281368) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990867) (lf 7822338323837052616762) (lf 1990867) (lf 1990867)) (node (lf 16443547861) (lf 936838887815544844) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1138823) (lf 113643491687329514818043960) (lf 96761050169356) (lf 1138823)) (node (lf 10805780625) (lf 1134996726496591896) (lf 7674701316454277955634) (lf 10805780625)) (node (lf 136901614297257) (lf 9150422813661565763608) (lf 136901614297257) (lf 136901614297257)) (node (lf 729111) (lf 9298077853035035983936) (lf 729111) (lf 729111))) (node (node (lf 110512261243017) (lf 3178761) (lf 7674674275065304383502) (lf 110512261243017)) (node (lf 31338833158153) (lf 837769597188259894) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 8265060166213724373022) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 936826793389326350) (lf 15101305037) (lf 15101305037))) (node (node (lf 10035389090457605750792) (lf 3359031) (lf 1098982773421408318) (lf 10035389090457605750792)) (node (lf 96768634470564) (lf 1135030264486920288) (lf 96768634470564) (lf 96768634470564)) (node (lf 99135754527527676485877828) (lf 918828887084220460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 855758700151930888) (lf 7047274535) (lf 7047274535))) (node (node (lf 10330573028832560988168) (lf 3211625) (lf 882796790993616934) (lf 10330573028832560988168)) (node (lf 133603213598867) (lf 7527136352371890192400) (lf 133603213598867) (lf 133603213598867)) (node (lf 936862535504150670) (lf 954876376337989678) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040943823) (lf 9002839845076273135624) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 4630618117) (lf 8255266875) (lf 130849266171916) (lf 4630618117)) (node (lf 1351843) (lf 1134996726899245086) (lf 1071971067906097212) (lf 1351843)) (node (lf 67624059232307) (lf 9298077831044803428376) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777753) (lf 9298113886230101524552) (lf 1777753) (lf 1777753))) (node (node (lf 13624500363) (lf 3490065) (lf 9003083042754686468110) (lf 13624500363)) (node (lf 128105521160359) (lf 1008908582051905594) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115624272032) (lf 7822194198753371848744) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709823844560) (lf 116009617293350) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 936845490254913672) (lf 3350935) (lf 765702100633337892) (lf 936845490254913672)) (node (lf 61026049810447) (lf 6198817656675055681552) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035209) (lf 7379562415175108132908) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 8781289765007005958152) (lf 7047028777) (lf 7047028777))) (node (node (lf 7969822190145161576584) (lf 3277175) (lf 7674638261661448142890) (lf 7969822190145161576584)) (node (lf 134152767963284) (lf 9298077826646756917264) (lf 134152767963284) (lf 134152767963284)) (node (lf 5436448841) (lf 8265006136212335362102) (lf 5436448841) (lf 5436448841)) (node (lf 7852679219) (lf 9003056017858387312648) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10134560903) (lf 16846348527) (lf 6272631653468280750094) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 107213926809644) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1126004372998013082) (lf 7084324430306089467934) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711950553) (lf 9298276019115222040654) (lf 16711950553) (lf 16711950553))) (node (node (lf 43432789811215) (lf 3473695) (lf 90170691387428) (lf 43432789811215)) (node (lf 8560118009301034123400) (lf 1008913531800387648) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681115943859833552900) (lf 9297978760649094119464) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 950367285326413872) (lf 1876163) (lf 1876163))) (node (node (lf 1220755) (lf 3375437) (lf 7674674287159932289060) (lf 1220755)) (node (lf 3288719377) (lf 8264898028930557345808) (lf 3288719377) (lf 3288719377)) (node (lf 13893197963) (lf 9298086849239174463532) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 7231862342004387381256) (lf 1925227) (lf 1925227))) (node (node (lf 10738679956) (lf 89619861717008) (lf 1098971775351881770) (lf 10738679956)) (node (lf 105015642841255) (lf 9150296712871999160344) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912724066449) (lf 7379562422871689527354) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576213) (lf 96767761055756) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 40134926016521) (lf 991297) (lf 765690006005432334) (lf 40134926016521)) (node (lf 8486322021408760414342) (lf 1116999921515298860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356146207) (lf 9297978755151535980574) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810587) (lf 14161281036) (lf 1810587) (lf 1810587))) (node (node (lf 927820697673220230) (lf 3162411) (lf 828759099197292592) (lf 927820697673220230)) (node (lf 1417261) (lf 1117004868713644108) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 9298059825442386935848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 116011630624828) (lf 7047258149) (lf 7047258149))) (node (node (lf 3691241495) (lf 3359067) (lf 7231889380094826070054) (lf 3691241495)) (node (lf 105564995911824) (lf 954842291477266448) (lf 105564995911824) (lf 105564995911824)) (node (lf 1695823) (lf 1008908577555300398) (lf 1695823) (lf 1695823)) (node (lf 16980418765) (lf 8560054936911655288840) (lf 16980418765) (lf 16980418765))) (node (node (lf 105014166282383) (lf 756694357796782104) (lf 882802288551755824) (lf 105014166282383)) (node (lf 66524279136297) (lf 9297933715856727310360) (lf 66524279136297) (lf 66524279136297)) (node (lf 64327672045589) (lf 9150512904345811009594) (lf 64327672045589) (lf 64327672045589)) (node (lf 13798705064518622167094) (lf 91263491948556) (lf 13798705064518622167094) (lf 13798705064518622167094)))))) (node (node (node (node (node (lf 90119) (lf 2023667) (lf 801734195516096524) (lf 90119)) (node (lf 855771900802187406) (lf 864780748853870616) (lf 7674701315354766327856) (lf 855771900802187406)) (node (lf 66524279021593) (lf 1008889885857529880) (lf 66524279021593) (lf 66524279021593)) (node (lf 102762974708232082422267924) (lf 9298167921729048674362) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 92918464454791) (lf 3187075) (lf 792711603769704462) (lf 92918464454791)) (node (lf 22542605918217) (lf 107215269134382) (lf 22542605918217) (lf 22542605918217)) (node (lf 11732417495893667069982) (lf 7379562407478526738462) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1663131) (lf 116010422517772) (lf 1663131) (lf 1663131))) (node (node (lf 9346855575561) (lf 3326251) (lf 936849888300892216) (lf 9346855575561)) (node (lf 24741897609229) (lf 1117005970372755534) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165191) (lf 8265069178910537269288) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 936853181668393022) (lf 16443580645) (lf 16443580645))) (node (node (lf 12282159251) (lf 3408225) (lf 7231916401692590342182) (lf 12282159251)) (node (lf 11289920815357227327522) (lf 7600878292670588829712) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100949364644900102929432590) (lf 927847081589604398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554170441900) (lf 7231916385199915925512) (lf 138554170441900) (lf 138554170441900)))) (node (node (node (lf 1335435) (lf 136905641107641) (lf 1071953475719790604) (lf 1335435)) (node (lf 15101075617) (lf 878304192522305566) (lf 1071957873766400056) (lf 15101075617)) (node (lf 12416524441) (lf 7822284261949826400280) (lf 12416524441) (lf 12416524441)) (node (lf 1777875) (lf 9150539929242110165056) (lf 1777875) (lf 1777875))) (node (node (lf 7379454317793767399558) (lf 3391755) (lf 1044913185855340558) (lf 7379454317793767399558)) (node (lf 57727649128457) (lf 1008913531129298998) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592313) (lf 9298086841542593069086) (lf 4362592313) (lf 4362592313)) (node (lf 1810645) (lf 116010289201200) (lf 1810645) (lf 1810645))) (node (node (lf 97317584773263) (lf 3211577) (lf 1099005863165591656) (lf 97317584773263)) (node (lf 34637904994343) (lf 684626311284719632) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595147973) (lf 1135001672419229740) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 720654014831771656) (lf 15638257831) (lf 15638257831))) (node (node (lf 101715094462601) (lf 3375473) (lf 8560145025396877279270) (lf 101715094462601)) (node (lf 12013838485) (lf 9298023783451228373008) (lf 12013838485) (lf 12013838485)) (node (lf 44535523156041) (lf 1117009263874179118) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449944113) (lf 1071931485487333384) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 11074084997) (lf 2056435) (lf 1071971067906097164) (lf 11074084997)) (node (lf 10773096719422698307588) (lf 837761900606865448) (lf 8560226106682844512324) (lf 10773096719422698307588)) (node (lf 94905178124558541550600218) (lf 9150539907251877609496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288969) (lf 8265069198701746569292) (lf 6510288969) (lf 6510288969))) (node (node (lf 42334217707533) (lf 3277077) (lf 765693304540315668) (lf 42334217707533)) (node (lf 101716168319113) (lf 1135014320964337722) (lf 101716168319113) (lf 101716168319113)) (node (lf 581699) (lf 864783491727212584) (lf 581699) (lf 581699)) (node (lf 843877) (lf 950360687853895722) (lf 843877) (lf 843877))) (node (node (lf 10134659219) (lf 3195205) (lf 6789194542823244169252) (lf 10134659219)) (node (lf 91277957943850287122169870) (lf 8264852992934283558928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262138234951729288) (lf 9150449846254446313516) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 765699906710355976) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3959676955) (lf 3539321) (lf 7010564482205951082538) (lf 3959676955)) (node (lf 65425170178103) (lf 8265096187314162008080) (lf 65425170178103) (lf 65425170178103)) (node (lf 6510223433) (lf 9298059833138968330294) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 792711602964119564) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355835527) (lf 16779231422) (lf 8560027918612425900046) (lf 13355835527)) (node (lf 88858040197222780681601030) (lf 864785697394393132) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1423172670715281452) (lf 9297933719155262193694) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 9150593986187708924056) (lf 116010825539640) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 81605370723237347941498886) (lf 3227941) (lf 828753601639153702) (lf 81605370723237347941498886)) (node (lf 90068884532267570048622626) (lf 918844288233209928) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 117111747289221) (lf 9150422822457658785832) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 950360688390766642) (lf 1892515) (lf 1892515))) (node (node (lf 10268876933) (lf 3408207) (lf 1071946878650122276) (lf 10268876933)) (node (lf 3288670225) (lf 7379472327789397770256) (lf 3288670225) (lf 3288670225)) (node (lf 51132458639373) (lf 9298167914032467279916) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056427) (lf 6789149491433807593480) (lf 2056427) (lf 2056427))) (node (node (lf 14765260948) (lf 900827137522073616) (lf 8560226092389193351210) (lf 14765260948)) (node (lf 7010591510958326464662) (lf 7084306412609045069848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229322190992) (lf 9150449853951027707962) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980582645) (lf 765702099425329164) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 548875) (lf 16577781943) (lf 882798990016725004) (lf 548875)) (node (lf 10805829777) (lf 927848735823216664) (lf 8560226095687728234544) (lf 10805829777)) (node (lf 12953526455) (lf 7084369463003828371480) (lf 12953526455) (lf 12953526455)) (node (lf 9003002018649834406084) (lf 8265042170506912530496) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 92918464454789) (lf 3252619) (lf 8560081961807954444302) (lf 92918464454789)) (node (lf 57727649128487) (lf 116559171977262) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691372703) (lf 8265006123018195828766) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 134154579509260) (lf 6510321749) (lf 6510321749))) (node (node (lf 44531361898505) (lf 3178801) (lf 104464342564924) (lf 44531361898505)) (node (lf 33538393350157) (lf 1117009266760155220) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259987013) (lf 9150593959243499175976) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876165) (lf 639585914816921608) (lf 1876165) (lf 1876165))) (node (node (lf 6715326495144419672198) (lf 3539297) (lf 6789203551122010554406) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 9297978747454954586128) (lf 12282388627) (lf 12282388627)) (node (lf 131405666967751) (lf 1135012667535654958) (lf 131405666967751) (lf 131405666967751)) (node (lf 138553767592108) (lf 7674647250169005228040) (lf 138553767592108) (lf 138553767592108)))) (node (node (node (lf 1089541) (lf 1121531563521802424) (lf 882806686598234124) (lf 1089541)) (node (lf 123708011454609) (lf 918841536971112478) (lf 8560172056890246201400) (lf 123708011454609)) (node (lf 136902151184537) (lf 7822320290746845429784) (lf 136902151184537) (lf 136902151184537)) (node (lf 1728711) (lf 9298276011418640646208) (lf 1728711) (lf 1728711))) (node (node (lf 2885787659) (lf 3260685) (lf 8560172033800502018062) (lf 2885787659)) (node (lf 101716168335525) (lf 864793393975787578) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362543153) (lf 9150593953745941037086) (lf 4362543153) (lf 4362543153)) (node (lf 794719) (lf 950352990869733412) (lf 794719) (lf 794719))) (node (node (lf 114909770817673) (lf 3178813) (lf 747687702123823140) (lf 114909770817673)) (node (lf 61027123601455) (lf 7379382255796850196496) (lf 61027123601455) (lf 61027123601455)) (node (lf 119311039013061) (lf 9150404810258172526636) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 6493893499862860808200) (lf 16577781927) (lf 16577781927))) (node (node (lf 101715094446217) (lf 3506545) (lf 8560226090190170095654) (lf 101715094446217)) (node (lf 16443187365) (lf 8265042144118633463824) (lf 16443187365) (lf 16443187365)) (node (lf 53331750412361) (lf 1135043453861691438) (lf 53331750412361) (lf 53331750412361)) (node (lf 860241) (lf 7674728314962298044424) (lf 860241) (lf 860241)))) (node (node (node (lf 13221798021) (lf 16846250171) (lf 792721504877281294) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 1008898686447255592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 138001528610995) (lf 9298275989428408090648) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973286937) (lf 9150593979034708475980) (lf 5973286937) (lf 5973286937))) (node (node (lf 9887797121270329483274) (lf 3424537) (lf 7674638249566820237332) (lf 9887797121270329483274)) (node (lf 128105521225897) (lf 918839888039215168) (lf 128105521225897) (lf 128105521225897)) (node (lf 1613893) (lf 1134999473395974184) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 950373881993625642) (lf 876647) (lf 876647))) (node (node (lf 1220629) (lf 3342661) (lf 8560081973902582349860) (lf 1220629)) (node (lf 26941189365777) (lf 756683905322778640) (lf 26941189365777) (lf 26941189365777)) (node (lf 5302231115) (lf 9298059827641410191404) (lf 5302231115) (lf 5302231115)) (node (lf 136904835670185) (lf 87970057519112) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1532059) (lf 3383707) (lf 8560118005998136262698) (lf 1532059)) (node (lf 105015777091763) (lf 9298167898639304491024) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 8265069186607118663734) (lf 114912858317001) (lf 114912858317001)) (node (lf 13724936103172250681444) (lf 1044913185854963724) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1122313) (lf 1024121) (lf 6789149494732342476814) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 900827139401121836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1423205656265465900) (lf 1008893184392413214) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 680011) (lf 950357387037261832) (lf 680011) (lf 680011))) (node (node (lf 87420906365063) (lf 3162407) (lf 1044926383753330726) (lf 87420906365063)) (node (lf 102815948431499) (lf 1117002671837872200) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412670170696942895236) (lf 7822284270745919422504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1098994319501459506) (lf 1990851) (lf 1990851))) (node (node (lf 1745045) (lf 3375445) (lf 7674728330355460833316) (lf 1745045)) (node (lf 97318390276241) (lf 9150359758868735950864) (lf 97318390276241) (lf 97318390276241)) (node (lf 12249052440094493409292) (lf 927841584031383598) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16040943819) (lf 8560036922513145774088) (lf 16040943819) (lf 16040943819))) (node (node (lf 10551960982613777399822) (lf 1008895936393117712) (lf 828759092486406192) (lf 10551960982613777399822)) (node (lf 9076653869361651826838) (lf 9297915701458217795608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696403) (lf 8265042167208377647162) (lf 696403) (lf 696403)) (node (lf 139104664461525) (lf 90163980304396) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 1204357) (lf 8121131065) (lf 1098971775351734284) (lf 1204357)) (node (lf 106113677910169) (lf 1008913529116033048) (lf 7010591508201761865778) (lf 106113677910169)) (node (lf 106115288719513) (lf 9297978751853001097240) (lf 106115288719513) (lf 106115288719513)) (node (lf 778329) (lf 7822338327135587500096) (lf 778329) (lf 778329))) (node (node (lf 92919001391241) (lf 3350935) (lf 828740400788733966) (lf 92919001391241)) (node (lf 31339370061861) (lf 136352529055790) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819325087) (lf 9150485867354883948574) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 950357387439915022) (lf 8389369941) (lf 8389369941))) (node (node (lf 44533509398541) (lf 3195187) (lf 130852622024764) (lf 44533509398541)) (node (lf 11879686315) (lf 1117015865977405536) (lf 11879686315) (lf 11879686315)) (node (lf 44535120437257) (lf 837764092583591980) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 765686706262343688) (lf 15369543845) (lf 15369543845))) (node (node (lf 10330573011789929414664) (lf 3309923) (lf 8560118003799113007142) (lf 10330573011789929414664)) (node (lf 102816619585683) (lf 9150422809263519252496) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717199) (lf 954875276826345518) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449927727) (lf 7674674271766769500168) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 4630585349) (lf 2056315) (lf 107756703416332) (lf 4630585349)) (node (lf 319523) (lf 1008913529518686238) (lf 936856480001851452) (lf 319523)) (node (lf 34638710399027) (lf 7822338305145354944536) (lf 34638710399027) (lf 34638710399027)) (node (lf 1630359) (lf 8265069196502723313736) (lf 1630359) (lf 1630359))) (node (node (lf 11476787339) (lf 3375377) (lf 9002947934765865107470) (lf 11476787339)) (node (lf 97318121824393) (lf 918841538850160698) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691323553) (lf 6862963506918730334248) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 950356289538883622) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 936836693155233928) (lf 3309885) (lf 6494019616045590200356) (lf 936836693155233928)) (node (lf 61026049810471) (lf 8264825971336519286800) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 8264979109117012951084) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258185) (lf 7231763262812585050120) (lf 7047258185) (lf 7047258185))) (node (node (lf 6789122479188201341064) (lf 3277173) (lf 792726996932493354) (lf 6789122479188201341064)) (node (lf 134152768077988) (lf 7822338300747308433424) (lf 134152768077988) (lf 134152768077988)) (node (lf 53331750412305) (lf 9150422830154240180278) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657385142991847472) (lf 8781587002582412951560) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 2617368583) (lf 16980599029) (lf 1044923084010487822) (lf 2617368583)) (node (lf 15369314469) (lf 1134999476013858856) (lf 15369314469) (lf 15369314469)) (node (lf 855786745484361882) (lf 9150341752166807830558) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885013) (lf 9298113889528636407886) (lf 16711885013) (lf 16711885013))) (node (node (lf 17043571204107) (lf 3359007) (lf 765702107344224292) (lf 17043571204107)) (node (lf 8560118009301034123428) (lf 927848738507571264) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 46734412128261) (lf 7822239234749645635624) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 950357389721616432) (lf 1892581) (lf 1892581))) (node (node (lf 10182981044251920580612) (lf 3424585) (lf 8560090981101837107236) (lf 10182981044251920580612)) (node (lf 3288719401) (lf 7379454313390888255504) (lf 3288719401) (lf 3288719401)) (node (lf 15772262603) (lf 9298077842039919706156) (lf 15772262603) (lf 15772262603)) (node (lf 9150634525732254580904) (lf 6125057697579801018376) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12550627467) (lf 878288798419763216) (lf 936842186350624810) (lf 12550627467)) (node (lf 105015777091751) (lf 7084261376612771282968) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858284177) (lf 9150593966940080570422) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104933028083) (lf 81367887151116) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 40133852209157) (lf 1024065) (lf 8560036925811680657422) (lf 40133852209157)) (node (lf 819747502366670982) (lf 1116987273641295907) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356244511) (lf 7084369466302363254814) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 950373879711924232) (lf 1810643) (lf 1810643))) (node (node (lf 113810124955783) (lf 3309863) (lf 855777398426681386) (lf 113810124955783)) (node (lf 1053936882281627786) (lf 954875282128011340) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 4899528711) (lf 7822320299542938452008) (lf 4899528711) (lf 4899528711)) (node (lf 1876069) (lf 1044951124375568440) (lf 1876069) (lf 1876069))) (node (node (lf 3691192343) (lf 3359063) (lf 6494019617145101828134) (lf 3691192343)) (node (lf 105564995944616) (lf 900799095143514128) (lf 105564995944616) (lf 105564995944616)) (node (lf 14832771277) (lf 864793387331960878) (lf 14832771277) (lf 14832771277)) (node (lf 16980467917) (lf 765686707470549000) (lf 16980467917) (lf 16980467917))) (node (node (lf 105014166282395) (lf 1134996725959720976) (lf 8560118009296671146032) (lf 105014166282395)) (node (lf 35737953558553) (lf 7822194189957278826520) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728659) (lf 9150503897146556252218) (lf 1728659) (lf 1728659)) (node (lf 9298276040563618513108) (lf 1044925280483049484) (lf 9298276040563618513108) (lf 9298276040563618513108))))) (node (node (node (node (lf 1204359) (lf 136905775554793) (lf 855780690384781324) (lf 1204359)) (node (lf 12953329817) (lf 1135014318682636312) (lf 8560145031993947045938) (lf 12953329817)) (node (lf 136901614297241) (lf 9297996766251510611992) (lf 136901614297241) (lf 136901614297241)) (node (lf 680007) (lf 8265069192104676802624) (lf 680007) (lf 680007))) (node (node (lf 6198790635083801870468) (lf 3211529) (lf 8560117990604973473806) (lf 6198790635083801870468)) (node (lf 57728185999397) (lf 878304194132918326) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356260921) (lf 9150503881753393463326) (lf 35738356260921) (lf 35738356260921)) (node (lf 16980386013) (lf 1044951121556996110) (lf 16980386013) (lf 16980386013))) (node (node (lf 10035389090457605734408) (lf 3408183) (lf 936856485370658884) (lf 10035389090457605734408)) (node (lf 26941189349415) (lf 1135043456478969976) (lf 26941189349415) (lf 26941189349415)) (node (lf 99135164195684672269221896) (lf 927836086473179180) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 882780298318807048) (lf 7449927719) (lf 7449927719))) (node (node (lf 10330573028832560971784) (lf 3260777) (lf 936839987327369254) (lf 10330573028832560971784)) (node (lf 8929061901273685835922) (lf 7600923328666862616592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071971074416656526) (lf 1008919572671741998) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911055) (lf 855758700152324104) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 2483200005) (lf 2072827) (lf 134148203708428) (lf 2483200005)) (node (lf 1368227) (lf 1135014319085289502) (lf 1071984262045827132) (lf 1368227)) (node (lf 33539064422427) (lf 8265069170114444247064) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288981) (lf 9150593976835685220424) (lf 6510288981) (lf 6510288981))) (node (node (lf 909820593553129611) (lf 3522833) (lf 792721505279934484) (lf 909820593553129611)) (node (lf 128104447402121) (lf 1008913531397734458) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115624206496) (lf 8264916056523206393896) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013430876934635680) (lf 950367284655325222) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1204243) (lf 3375425) (lf 7010528450110397169700) (lf 1204243)) (node (lf 34637770711055) (lf 6346391609265000529936) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906121) (lf 7527136367765052981292) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 6493920521460625080328) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7969822190145161560200) (lf 3375481) (lf 8560081977201117233194) (lf 7969822190145161560200)) (node (lf 1499191) (lf 7822347307946563190800) (lf 1499191) (lf 1499191)) (node (lf 44535388905489) (lf 9150449851752004452406) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 87970459795468) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208302727) (lf 16846348479) (lf 6789140487533087719438) (lf 11208302727)) (node (lf 1368103) (lf 819749701120606252) (lf 1368103) (lf 1368103)) (node (lf 1126002723126591642) (lf 7379472335485979164702) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272217) (lf 9150593983432754987092) (lf 15101272217) (lf 15101272217))) (node (node (lf 43433863553039) (lf 3490079) (lf 855774099891798052) (lf 43433863553039)) (node (lf 8560118009301034107016) (lf 1116998271643877440) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117111747322053) (lf 7084387486198430908456) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 936845485086998576) (lf 1876131) (lf 1876131))) (node (node (lf 14295408787) (lf 3391821) (lf 855774093315112996) (lf 14295408787)) (node (lf 26941055115281) (lf 9150341744470226436112) (lf 26941055115281) (lf 26941055115281)) (node (lf 8634004080183119200394) (lf 8265096202707324796972) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 7674584199774221926408) (lf 7449960491) (lf 7449960491))) (node (node (lf 120957017735316) (lf 107212047761424) (lf 7674701312056231444522) (lf 120957017735316)) (node (lf 100617327796375) (lf 9297870665461944008728) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085556881) (lf 7527136375461634375738) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549875) (lf 101165807632396) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 40134926082057) (lf 8120967233) (lf 7674611224670521081870) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 1135001675037114412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638576148527) (lf 7084387480700872769566) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728715) (lf 116009482878988) (lf 1728715) (lf 1728715))) (node (node (lf 927828394321764490) (lf 3195179) (lf 96767761154096) (lf 927828394321764490)) (node (lf 26941055131685) (lf 1117004870861127756) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893181639) (lf 7822338313941447966760) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 116012436029500) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671562903) (lf 3391835) (lf 8560054953404329705510) (lf 10671562903)) (node (lf 864788446778294416) (lf 1008885487811018768) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 61028331806735) (lf 1116994970222805038) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980418733) (lf 6567833598545164107784) (lf 16980418733) (lf 16980418733))) (node (node (lf 105014032031887) (lf 878294296514854936) (lf 936845484885508144) (lf 105014032031887)) (node (lf 66524279136281) (lf 819738698689396760) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327135043605) (lf 9298086856935755857978) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 936839987327189004) (lf 16712130803) (lf 16712130803)))))) (node (node (node (node (node (lf 155655) (lf 16577880247) (lf 828755793682972684) (lf 155655)) (node (lf 855771900802154638) (lf 878307490654584856) (lf 8560145030894435418160) (lf 855771900802154638)) (node (lf 11511056563710617518104) (lf 1116976278525034520) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 119311307415701) (lf 9298276008120105762874) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 110510650499207) (lf 3195139) (lf 7010555459613533536270) (lf 110510650499207)) (node (lf 57727112241189) (lf 109964249595950) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405495) (lf 7527136360068471586846) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 116010825220108) (lf 2056347) (lf 2056347))) (node (node (lf 26939175854093) (lf 3457325) (lf 1044936279357980728) (lf 26939175854093)) (node (lf 33538124898317) (lf 1135020366734786638) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503777927) (lf 9150512894450206359592) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 950373883335802942) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671546503) (lf 3440993) (lf 7674638259462424887334) (lf 10671546503)) (node (lf 11289920813158002606098) (lf 7822239221555506102288) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100949364644899552838074382) (lf 954868679756480558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 128658162942124) (lf 7674638242969750470664) (lf 128658162942124) (lf 128658162942124)))) (node (node (node (lf 1597579) (lf 136904835801273) (lf 1098975073886666764) (lf 1597579)) (node (lf 106113677861009) (lf 864780749256523806) (lf 7674701319752812838968) (lf 106113677861009)) (node (lf 16711622825) (lf 8265006119719660945432) (lf 16711622825) (lf 16711622825)) (node (lf 1777863) (lf 9298113881832055013440) (lf 1777863) (lf 1777863))) (node (node (lf 7379454317793767399556) (lf 3178765) (lf 1071934784022216718) (lf 7379454317793767399556)) (node (lf 57728185999369) (lf 1116992774085738550) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738222010417) (lf 8265096195010743402526) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980353229) (lf 116010826072120) (lf 16980353229) (lf 16980353229))) (node (node (lf 114909770817679) (lf 3277113) (lf 6272640672762163413028) (lf 114909770817679)) (node (lf 26941189316623) (lf 6715299469142098378768) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035271) (lf 6863008545114027376684) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 6051171642093026263048) (lf 16577847527) (lf 16577847527))) (node (node (lf 88520954912905) (lf 3408241) (lf 9002866883166711824422) (lf 88520954912905)) (node (lf 16443138213) (lf 7527172381168909221904) (lf 16443138213) (lf 16443138213)) (node (lf 53331750412365) (lf 1135023662652096558) (lf 53331750412365) (lf 53331750412365)) (node (lf 909393) (lf 7231979435594699227144) (lf 909393) (lf 909393)))) (node (node (node (lf 13221568645) (lf 2056427) (lf 1071984262045827084) (lf 13221568645)) (node (lf 10773348923201055662114) (lf 878304193193394216) (lf 9003056050843736145988) (lf 10773348923201055662114)) (node (lf 94905178124557991190806554) (lf 9298113859841822457880) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120967257) (lf 8265096220299510841420) (lf 8120967257) (lf 8120967257))) (node (node (lf 9887652990688889487364) (lf 3293461) (lf 6789194534027151147028) (lf 9887652990688889487364)) (node (lf 128105521160357) (lf 900825489529700416) (lf 128105521160357) (lf 128105521160357)) (node (lf 1614019) (lf 900812289283047464) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 116009885728810) (lf 876645) (lf 876645))) (node (node (lf 10403094675) (lf 3227973) (lf 792723698397610020) (lf 10403094675)) (node (lf 91277957943850287122137102) (lf 9150296708473952649232) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443769480) (lf 9298023798844391161900) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 792721504474628104) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302683) (lf 3187075) (lf 8560090984400371990570) (lf 1302683)) (node (lf 34638307680295) (lf 9150539902853831098384) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750363153) (lf 7822338321638029361206) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 78069352218636) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208417415) (lf 16779165886) (lf 8781388847497343172622) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 864785690951942188) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11658900736126696767532) (lf 819741997224280094) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 778333) (lf 950350789967396872) (lf 778333) (lf 778333))) (node (node (lf 81605370723245044522893318) (lf 3260709) (lf 91270203015206) (lf 81605370723245044522893318)) (node (lf 90068884478223274941366282) (lf 927851487487967304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172896167502018) (lf 9297996775047603634216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 116010422599730) (lf 1990891) (lf 1990891))) (node (node (lf 14295441557) (lf 3440975) (lf 1098968476816998436) (lf 14295441557)) (node (lf 4362477585) (lf 7600833256674315042832) (lf 4362477585) (lf 4362477585)) (node (lf 12249052440094493458500) (lf 9298276000423524368428) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1925323) (lf 747672308961034248) (lf 1925323) (lf 1925323))) (node (node (lf 1302559) (lf 927848735286345744) (lf 801737494722134064) (lf 1302559)) (node (lf 9076653869361651925158) (lf 7822176175558769311768) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008921229322158224) (lf 9298023806540972556346) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905641205973) (lf 792723697592205324) (lf 136905641205973) (lf 136905641205973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2039929) (lf 936842186350477324) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 954870333587488792) (lf 8781587024572645507120) (lf 12953329823)) (node (lf 12416639145) (lf 7822239225953552613400) (lf 12416639145) (lf 12416639145)) (node (lf 8117540287063797563540) (lf 9150485886046581620800) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 110510650499205) (lf 3285391) (lf 8781442890692871716878) (lf 110510650499205)) (node (lf 31338833174537) (lf 116561319460910) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575607) (lf 9150449838557864919070) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 950349690858405902) (lf 6510321741) (lf 6510321741))) (node (node (lf 44533509398543) (lf 3211569) (lf 107762877497404) (lf 44533509398543)) (node (lf 33538124849165) (lf 1117009268907638868) (lf 33538124849165) (lf 33538124849165)) (node (lf 40136939708425) (lf 9298167911833444024360) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876133) (lf 87970057125896) (lf 1876133) (lf 1876133))) (node (node (lf 1253401) (lf 3162467) (lf 8560090982201348735014) (lf 1253401)) (node (lf 16308953267) (lf 7084387473004291375120) (lf 16308953267) (lf 16308953267)) (node (lf 114912858267791) (lf 1008916274136809518) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 8560090965708674318344) (lf 1957999) (lf 1957999)))) (node (node (node (lf 872488965) (lf 9187586568371679461560) (lf 936849882931986444) (lf 872488965)) (node (lf 8265006124671624741008) (lf 927848736225869854) (lf 936853181466918972) (lf 8265006124671624741008)) (node (lf 136901614182553) (lf 8265042148516679974936) (lf 136901614182553) (lf 136901614182553)) (node (lf 2023635) (lf 7600977402648716738632) (lf 2023635) (lf 2023635))) (node (node (lf 2885804043) (lf 3293453) (lf 8781532962685419290638) (lf 2885804043)) (node (lf 92919941079177) (lf 878307492936286266) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806208975238779568176) (lf 9298167906335885885470) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778319) (lf 950356289404665892) (lf 778319) (lf 778319))) (node (node (lf 114910844559497) (lf 3195197) (lf 7010510435711887654948) (lf 114910844559497)) (node (lf 61026184060943) (lf 7526956208386795044880) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 9297978762848117375020) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 6789041405042750504968) (lf 15503777959) (lf 15503777959))) (node (node (lf 101715631349897) (lf 3178869) (lf 9002947947960004640806) (lf 101715631349897)) (node (lf 16443187349) (lf 9150485859658302554128) (lf 16443187349) (lf 16443187349)) (node (lf 5436465225) (lf 7084387493895012302902) (lf 5436465225) (lf 5436465225)) (node (lf 860209) (lf 8560172030501967134728) (lf 860209) (lf 860209)))) (node (node (node (lf 1105927) (lf 2072701) (lf 828750301896310798) (lf 1105927)) (node (lf 11611218085) (lf 1008913530189774888) (lf 11611218085) (lf 11611218085)) (node (lf 105015911211163) (lf 6346436652957855711262) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901657) (lf 9298167931624653324364) (lf 8120901657) (lf 8120901657))) (node (node (lf 9887797121270128132100) (lf 3473689) (lf 8560081965106489327636) (lf 9887797121270128132100)) (node (lf 128104984289417) (lf 918839882200670272) (lf 128104984289417) (lf 128104984289417)) (node (lf 46734412161093) (lf 6863008542915004121128) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 1044951123436044330) (lf 942183) (lf 942183))) (node (node (lf 46730922074131) (lf 3293511) (lf 9002803831672416895012) (lf 46730922074131)) (node (lf 3288719405) (lf 6715371526736136437776) (lf 3288719405) (lf 3288719405)) (node (lf 7181279307) (lf 7822338316140471222316) (lf 7181279307) (lf 7181279307)) (node (lf 1117020816129425608) (lf 855771899257929736) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10671579275) (lf 3342721) (lf 8781478934883053535274) (lf 10671579275)) (node (lf 101717107957927) (lf 9298275985030361579536) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 9298086854736732602422) (lf 123709085573325) (lf 123709085573325)) (node (lf 13724918087124272316500) (lf 1071934784021839884) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 22541129293831) (lf 8389599329) (lf 747675607495917582) (lf 22541129293831)) (node (lf 100616656707719) (lf 954870334929666092) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564735) (lf 1116979577059917854) (lf 1564735) (lf 1564735)) (node (lf 679963) (lf 950360685572194312) (lf 679963) (lf 679963))) (node (node (lf 113809185431687) (lf 3211559) (lf 792727003643379754) (lf 113809185431687)) (node (lf 129205167038635) (lf 1135017068199903304) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670172895966150788) (lf 8265006128515753967656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 116010825252920) (lf 1990819) (lf 1990819))) (node (node (lf 14295408773) (lf 3391829) (lf 8560172045895129923620) (lf 14295408773)) (node (lf 106114751766673) (lf 9297933711458680799248) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432139) (lf 1008906378532012078) (lf 14027432139) (lf 14027432139)) (node (lf 16040943787) (lf 9002758780282980319240) (lf 16040943787) (lf 16040943787))) (node (node (lf 10551960982613777367054) (lf 1008913528579162128) (lf 7010591507102250238000) (lf 10551960982613777367054)) (node (lf 9076653868811560468630) (lf 774702701878804504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 9150485882748046737466) (lf 1745107) (lf 1745107)) (node (lf 16980549861) (lf 855774093314916364) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1335429) (lf 66528306077753) (lf 801737494051029004) (lf 1335429)) (node (lf 106113677910161) (lf 1116982327987077144) (lf 1044932977064640562) (lf 106113677910161)) (node (lf 136902151184567) (lf 7084387477402337886232) (lf 136902151184567) (lf 136902151184567)) (node (lf 729159) (lf 8265060184905422045248) (lf 729159) (lf 729159))) (node (node (lf 110511187435657) (lf 3547567) (lf 7010591488410552565774) (lf 110511187435657)) (node (lf 26940786647049) (lf 138549404860462) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819292319) (lf 9298059819944828796958) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 950360685974847502) (lf 8389369933) (lf 8389369933))) (node (node (lf 44533509398537) (lf 3227955) (lf 936853186835775550) (lf 44533509398537)) (node (lf 11611234469) (lf 1135030262339436640) (lf 11611234469) (lf 11611234469)) (node (lf 57729259970569) (lf 864785690750468140) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 792708304429219848) (lf 1892455) (lf 1892455))) (node (node (lf 10330573028832560988180) (lf 3342691) (lf 9002839861568947552294) (lf 10330573028832560988180)) (node (lf 133603213631667) (lf 9297996761853464100880) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532684431) (lf 1008918473160097838) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 8560117987306438590472) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1409392645) (lf 8389615675) (lf 114354578489356) (lf 1409392645)) (node (lf 352291) (lf 1116982328389730334) (lf 1044942872669356092) (lf 352291)) (node (lf 34638710399019) (lf 8265060162915189489688) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023575) (lf 9150512912042392404040) (lf 2023575) (lf 2023575))) (node (node (lf 13624270987) (lf 3440913) (lf 8781695092272004923406) (lf 13624270987)) (node (lf 128104984289447) (lf 927848738104918074) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115288670369) (lf 7084324435803647606824) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890896033) (lf 950357389050527782) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 936845489248256136) (lf 3326269) (lf 6567806592340562624548) (lf 936845489248256136)) (node (lf 34637770743823) (lf 9150269686876188377104) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107668971721) (lf 9150422824656682041388) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032777) (lf 7674485120582419595272) (lf 8121032777) (lf 8121032777))) (node (node (lf 7969822190145161576596) (lf 3309941) (lf 7010555475006696325162) (lf 7969822190145161576596)) (node (lf 134152768077972) (lf 8265060158517142978576) (lf 134152768077972) (lf 134152768077972)) (node (lf 5436465169) (lf 9297996782744185028662) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 9002947931467330224136) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2617434119) (lf 16980549853) (lf 1071944681774759950) (lf 2617434119)) (node (lf 11611185285) (lf 1135014319756378152) (lf 11611185285) (lf 11611185285)) (node (lf 1126004372998078634) (lf 9297915704756752678942) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368537) (lf 9150593980134220103758) (lf 14564368537) (lf 14564368537))) (node (node (lf 17043571204103) (lf 3408159) (lf 792723705108496420) (lf 17043571204103)) (node (lf 8560081976655523119240) (lf 954870336271843392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681079912863791333380) (lf 8264961092519480180776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 950360688256548912) (lf 1925349) (lf 1925349))) (node (node (lf 1243039678052057092) (lf 3457353) (lf 828752495416639524) (lf 1243039678052057092)) (node (lf 35737416622097) (lf 7600815242275805528080) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980235) (lf 8265069181109560524844) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 6493992579054663139336) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10805797013) (lf 756694357259911184) (lf 1044928579018129450) (lf 10805797013)) (node (lf 105015777091735) (lf 7600770210677578252312) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573265) (lf 9298167919530025418806) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905641320661) (lf 90170691190796) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 22541666230281) (lf 8389402689) (lf 6494019603950962294798) (lf 22541666230281)) (node (lf 1035927981128999074) (lf 1116987276527599660) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356211759) (lf 8264961087021922041886) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810635) (lf 936823495659749384) (lf 1810635) (lf 1810635))) (node (node (lf 711647915559436422) (lf 3326247) (lf 1044928582776586282) (lf 711647915559436422)) (node (lf 8633913990596238000266) (lf 954875284275494988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6912860231) (lf 8265042157312772997160) (lf 6912860231) (lf 6912860231)) (node (lf 7852597349) (lf 1071972722139840568) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080563219) (lf 3424599) (lf 765703200144965670) (lf 2080563219)) (node (lf 97318323159184) (lf 918813493921431568) (lf 97318323159184) (lf 97318323159184)) (node (lf 14832738501) (lf 900822184887795758) (lf 14832738501) (lf 14832738501)) (node (lf 16980467885) (lf 7231889363602151653384) (lf 16980467885) (lf 16980467885))) (node (node (lf 88521357582479) (lf 1135014318145765392) (lf 8781478938181588418608) (lf 88521357582479)) (node (lf 66524816023607) (lf 8264916047727113371672) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 9298077849736501100602) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1071946878649925644) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335431) (lf 136905775456441) (lf 882802288551657484) (lf 1335431)) (node (lf 15100813465) (lf 878294296917508126) (lf 8560172053591711318066) (lf 15100813465)) (node (lf 12953526441) (lf 7379562404179991855128) (lf 12953526441) (lf 12953526441)) (node (lf 974919) (lf 9150512907644345892928) (lf 974919) (lf 974919))) (node (node (lf 7379382255801213173892) (lf 3227913) (lf 855761998687207438) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 878307492667850806) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356260913) (lf 9298077834343338311710) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843421) (lf 1098994317085540366) (lf 1843421) (lf 1843421))) (node (node (lf 88520417992841) (lf 3424567) (lf 1044942876427747396) (lf 88520417992841)) (node (lf 34637904994347) (lf 1135043458626453624) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485877768) (lf 954857684640055340) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 936823494652559368) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122774184073) (lf 3342697) (lf 1044926379994873894) (lf 84122774184073)) (node (lf 12416606373) (lf 7822284257551779889168) (lf 12416606373) (lf 12416606373)) (node (lf 1071971074416623758) (lf 1117005965339246638) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 131407344877774) (lf 882780298319200264) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 4630683653) (lf 16980599027) (lf 936853181466918924) (lf 4630683653)) (node (lf 1400995) (lf 92369915854888) (lf 7674728344649111994430) (lf 1400995)) (node (lf 67624059232299) (lf 9150512885654113337368) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385289) (lf 9298167929425630068808) (lf 5973385289) (lf 5973385289))) (node (node (lf 24740152582155) (lf 3178773) (lf 936836693356052500) (lf 24740152582155)) (node (lf 101716705222821) (lf 1116994973108994106) (lf 101716705222821) (lf 101716705222821)) (node (lf 869299194036617376) (lf 9150359772062875484200) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709823844512) (lf 950373881725190182) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 3422724115) (lf 3506497) (lf 7674611236765148987428) (lf 3422724115)) (node (lf 61027123585063) (lf 711647909048991760) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769540) (lf 7600923344060025405484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 7674512142180183867400) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1269787) (lf 3408249) (lf 8781442906086034505770) (lf 1269787)) (node (lf 34638441930803) (lf 8265069165716397735952) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510223437) (lf 9298023804341949300790) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 738668406630367244) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355786375) (lf 16846282943) (lf 738668408241160206) (lf 13355786375)) (node (lf 30239724216359) (lf 837764099630121004) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738222026797) (lf 7600833264370896437278) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711885001) (lf 9298167936022699835476) (lf 16711885001) (lf 16711885001))) (node (node (lf 43432789794827) (lf 3522847) (lf 936838893184614436) (lf 43432789794827)) (node (lf 1400875) (lf 1116999922857476160) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 7379535391378320605224) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 950373882396278832) (lf 1925351) (lf 1925351))) (node (node (lf 10268876933) (lf 3457357) (lf 882795691481989156) (lf 10268876933)) (node (lf 4362477613) (lf 9297915697060171284496) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 9150539918246993887276) (lf 1679437) (lf 1679437)) (node (lf 8255266859) (lf 8560027915313891016712) (lf 8255266859) (lf 8255266859))) (node (node (lf 120957017735316) (lf 878304191582781456) (lf 8560145027595900534826) (lf 120957017735316)) (node (lf 135801968418983) (lf 6346436649659320827928) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085524113) (lf 7600923351756606799930) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662549) (lf 10737909772) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 79790579942186610048679940) (lf 794689) (lf 8560054940210190172174) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 1135014320024813612) (lf 1384489) (lf 1384489)) (node (lf 34638576148511) (lf 8264979101420431556638) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 116009617113100) (lf 2056403) (lf 2056403))) (node (node (lf 927828394321764486) (lf 3244331) (lf 1044931881311469616) (lf 927828394321764486)) (node (lf 33538393350187) (lf 954876383787122766) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503794375) (lf 8265060171711282511912) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 127557509644348) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268893319) (lf 3440987) (lf 6789194543922755797030) (lf 10268893319)) (node (lf 1466419) (lf 1116971880478523408) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 1135009369000722478) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15369609389) (lf 6789194527430081380360) (lf 15369609389) (lf 15369609389))) (node (node (lf 105014031999119) (lf 107212584632344) (lf 1044931877553012784) (lf 105014031999119)) (node (lf 35737953443865) (lf 864774695634190360) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726248130400632900) (lf 9150539925943575281722) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2040055) (lf 1044926379994693644) (lf 2040055) (lf 2040055)))))))
set_option maxRecDepth 524288 in
private def p41493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26c444489250812126c1ba52eba5be3cfc18c92c91f5a17f401f92cd0e124b9e9738f1ea5d3271c47d52e79f421bf42618f952572214440a87d3136626d4446888f1262252423684db060e157c7bc87690f0d4b9611a92df1e7e0c649668f95027e1eec1e08387122622144d792e525923eb437e85fd102a1f3a972c319259a3e541e082350f764b7c79f813f070e245444488ef12262214491827f05863ecc40b8549081201547a8849b1e6e4b8e0928378a5bf0c6411d80490e1e096c16183a507623ecc7d08f8d1f6e1bdc42892dea5c323bc4e48914800f08e4003804f070e0ef413d52df8f7608e418c92cd1f2a09fc15582c31ed63ecc1e088170f9a26bc44288ed1226152496ec007070d4b6e13c92d980360bd296bc62b07d94b5693981e2915f260445752d38ca64b463528610a59f22ac4a3c9b9128d4b3615f823b25923eb49668013005a012479f839f075a3e347db8fa1047204fc3dd85fd02ae22fc4428913071210cc21c82f11ef14b3615f92cb84761c3c12d52c98476013438a825aa58702b478f52c1875a3eda95fc379256f12d47a852a59372239294ec1251ea126463b980bb05ed226644689910da51e3679b8fb5016a1dbc17a47898d32194435e459f8f121b5c3c640ff844a088c108821f0d3e1aec31386290cb2196c328859f01fe3ed43d487a11f0e3ecc3ac82cd257239dc7078ba3191e30a494e92c302e6034c08d88b5113223540f7846f10d103fe2cf869f0d76196c32c82250446084410f92c10d3e1aec328865b0cb21ebc7c380ff256e4a9443a8849107a217c7038cb108ea3ea2952c6830d3e2b7c94e83790af21dfc34381e3009613b294ece2515be4a9470c40ff8d3e1aec328865b0cb203fc94e8adf1c1e38649528e24a53b1ebc94e8f86a54b133c7d6870d09cd4a7634f86bb0c5221941bc837b05f60c5418c827f25723de478f8f5d056608dc01c86fb1ed6492c38d88e1110a23b458e8f37254e03f4952929d009e073413583bd09312c7611b8055066609a207fc7af1f0e1a7c35d865b0c524afc43a886508de0de43c08b1d1b5a2f3c6268cb101b205cc07f52bf8d3e1aec32d8c8f185205cc95f52c39e6e4a2c06d8e1ea57f1a7c35d865b191e2e8c56e862910ca11bc6c580d901ff3cdc07f80fc8b3f1a7c35d86510cb61964112822310f621b42cf92c3253e3ecc3d787371f0e4afc70852c39f6a1ea43d08f871f661c0c3ac874f059a1b847ca88151f6e1fd495fc78106f1167e34f86bb0ca2196c32c8629044a088c108859f257e3ed43d487a11f0e3ecc38187590e9e0b3436f8f950f0620547db885510c54afe43d92c3253e3ecc39b8b991c16321406d92bf1e6d4b0e436887b256e1cdc7d9871f0e9e20f43838e271c36133c7d6459f8d3e1aec32d8659044a3da42cf92b70e6e4b067d9929f8e3e4aba7b4c6290c4e4a7a2cfc69f0d76084411182250c4e196432d86510b3e3cdc953887b0c5239dc73a85950d1206fc3ce886525824a94961846f00c60d6c7b4811b03da4b1e45a92c5939a23522cfc86d10f6034c2cf879d25864b0406c8c91190a1cdc7d99259a4b22162960cb9917364b045cf52c39b02360c6c392c18e6e133c7d98fad0e0e1d3a07fc79b1e6e1a7c35d8e771f5207bc42f929d11aa4a9c0e68899254a0be445a8063252a0d2408d40fd81fa006c07f52bfa54e03f295bd2b710f620f495ec86d1c214ade7078875107a39025d4cba90b9216ec95b4ba9a57a4adc2d48ba8a57b170c2db8e2e97c710041fb840317c54aee1fd840518191296252922709424882252c4a5095248ba95ccfa109523e5295bcbb30b5e2e9a95ac0530e3609a2959ccbf0e76352a958c2db05a61c243a752af8e061d3a956c591025203f2955c0bb0d114aa63df87050fe93e6e40c88131f354a9e31280b3016e1a22952c69f01ee0404951c2230bae1b02950c0b50ed20be27b4c22304223da45a0529f8d72218c3418598a53b16442ca885f0d764a6e3128688a5330bfc21c8d14a5234a44628873919294a5e4d58956a52b3dac7c3831d1ef14a4e32c85df0d7903b60768532a5231cec39b8c548eb31d6436a8756a51f17bc3288638a51b0a341408f5e9f63196c35f4f6980221964010865109d2189400d810301fa016434f801f18d632146438c8b0b7a133c7d68f690b223ec419a83291eee3e1418a81bca517173c944c5530b3514ce0e382008a4b14cc2928638a50f1dbc3cf52859db618e2941c449073a1b9c17c52818ee20bd28c2d18506660c9c8dc5185a30a0c848bd47c18c721a243e088470de549fe22e927d909a212c37945498e3609aa2a1c5490c4e150a93dc4c70c161c4427752798dee204c39f4bd781b22f5a93bc76d0ed61a2293ac66103712f5e5e880dd17ad49ce0e481cb005549c64e5896ea4df073c05e526d8ab6168242ec63910ba1a22935c4fd0aa617342cd526989fa167a933c84910cd49962ec92638d361aea930cf611efe0a447c4525f8ede0be292ec6ab03c9496e0cd845791aa273446441bd85e20bd40e687710ee61a220dac1bd0c5606d222ac4570d0e115292cc7050e9d495e3ba92558ef61bca929c7770efa1bca333c1d1040518562f686150cce180a928c1c70405493e0bd81eaa49b08dc19c843705c9492e11982489fe33fc401c80331e393fc67f8802f1eb5) (q (ReplayFast.packedGroup 6 0x2462960c1fb1ea1246636582ad1ed608d41d683ab1f6e3cfc3dd813f0711002636582ad1ed615247c3823b00120c9c1948f371f6a02d43b7824f05e9002600492c0911f07fc07b40098d960ab47b58915111223bc11a827f058e3ecc38d826900aa3cdc05a80091232223c4c9823b0dee1eec369875b062e0bd2940c5490fa71f4c7c349b1936227244cd48c78ca61842449c5770ae21a22365c5491f0e1b2c3e9cf1f061a3e82365cfa1118e3edc36587d3005a01347d680491e7e21444494913938e244a449c5fd0dfa3e549408893027e26da940c7bb136f0e7c7c648d38336225e44b88d291271f440ab8893136d1f4e3e98f3f0d963e547d088c71f6e08ec387825b062e0e7c7bc92ff1f1a08dc21c87bb027e0e249408917137223fa3e9c6cb07563e52365cfa1118e3edc2a48f87094e3c7c3e986c70d961bf47d692c9062e3de497f80ad05ce23ec442892d1f423edc4cec85108d91f4e7d088c71f6e21443e948ad80ca18e23e9c70f1e3e15247c38fa1094e231c7db899d0fa64b2c18b83a51ef24bfc79f8237015a00dc236892d126224cc442888d111e23ec4d988ad05ce033c368855f0fa217dc2fe8fad262b131c27747d38a923e1c7d084a7118e3edc02680491f5a3cfc2fe846d126222344d988150fa526761f888c71f1a26749658049076d267611c85491f0e3e8425383171ef24bfc4ce5313908a1f12988c71f0ea54c3e40a87cca61b1c7c3a844db8986136c3e8894992924c2e4d089b4933b10e4940899d08cd4b96446893108d9231e7d092e5062e231a984c06304f14c1e4e4890ea60b3ed479b80b524bd4c0e13a827700361b7c17c530184ee4be63928fb2918f4b9438985491f0e08ec12d83b1075a0e9c0098f3f1f2a3e34253823926021194496888525f2244c7b583c1118d4c0611d843305e14b962a48f871ef208dc97f83ad074e3e547c68fa11e3e129c21c92e4a5ff3de42a48f87252a0c8497f80631e6d4bfe7bc85491f0e08ec94a832304f21cac7da4997938e23b2478c88d11e122563698895132d4bf626480650b2e1ca428452fb8f064bde3b292ed8ece1a22940c54925023e1a975cf791f0e4a5418f83db1f514b7e379802b04e61bcc015880d25b7062c1f652819e3e02b418082e2935f23bc3e7c9c911f9152618c823b0a920aac96d8f79135e3ea43e7825b002209d41ed8f8d25024b3621c8fa0a5030c642a492db1ef20aac4d78fa904761f3c12d801104f21cac7da875d04ea0f6c7c68f1f015a0ef497d92df1e7e231c48b8fa1111a0c1c47f82e8935f152497d92f725011f3e96f8f3f0e263edc18c854905564b24384854325d64b347ca8fb3102e1bd436a92db1ef24bec7d6803f098608ec13b8279009e018c79b80af25da4bd47d483db1f1a04fc3dd800f0f9e26bc44152ed877a4b7c79f87131f6e0c642a482ab25921c242a192eb259a3e547d988170dea4bec9408fa907b64bb296dc2ab04764be412d86d50dae4b6a97dc2ab063208ec11b82391ef23e3497c825b0daa1b5c13b838b05e54be6008801304f21b7c17a52f785560c6411d843325ea3de417982f10dae004c12d52f5886e3e82976cf8d0f76231c3e78913135f271c4d75281a5be3cfc18c854905564b247d692811f6e17f437e92cd1f2a3e8424e870f10a211a4498888d13661f4c40788171f664b9e3928750a503152415592df1e7e0c649668f9504761c4c12d8013074e3c7c7c68fa1027e10d41df849d0706244c442892d08ca0c1c7bc892f8ed20bd22a4c5491f41231e09f83828f1b0cc43c68f788a9324bc7d488c71f6e152421a83a71f19152618c892f25da3de44638fb725023dac18c92cd1f2a24bc7d483c3118e3edc389823525be3cfc11d8013016a096c79b827f05860e9c02a8fb31f1a152409f92e6a5e7223c48c528184760bc494083a725e3073422c478d867e0cf43c652ed86324b347ca892f1f5212747b58235066210dc9728f1ea5cf4b841c152e5815a0c1c23282e3133b4ba4496492f9f42231c7db8713063208ec73a892f133a3de41838f1e925f0c6496688c71f6e4ae4389823b1cea24bc7bc899d8ed21e1417982f510ae215422792aa925f4adc7b5831912863cdc1998d16918f3dac96f8f3f06324b3411d88c7125e3ecc16187092592096c7d6802d0bfa4b9a497cfa110a20c649668f95102e1bdc96f8f3f05221c6c497873f0a164bac3e989b5111e25244d9888d12624b947c687c7133a4bb2977c4c7009a1c5427552ed86321c3c3c387630f423ed24ced2df1e7e157c4ce8fad098600fc26d499d86324b3411d84c7009a1c5427686a1133a1b9c3e188590f094bae2fb85fd1f5a4b8e263804d0e2a13b2497c319259a3e5440b86f725ca3e3411d899b111224bc4d887cd0f6e267294ec44924bd26767d083bd1e3e4ae4234846d08660c1c1ce8f7900461da417b48c79ed64b7c79f8319259a3e54463827f05863ecc37b88170e364a742fb85fd1f5a131c026871509da142c39f899d111e249c95c8408a53b3dac46382c31f660c649668f95102e1bdc13f8fa1257210244928889136221443e94943a5c63d42463d2df1e7e0c649668f9525923eb426186fd007e17f49758fb3102e4bb43e9884f118e23b4442894309b6157c2cf48c79f2a0a4411a854900aa3cdc94e83769127224c46352ed8522) (ReplayFast.packedGroup 6 0x1400580ad02ae3de42fb85fd0ede3eb47da84ef0e3a005413583bd07391f2606780ad0ed23de2006c3a11e7e39dc0048f5d04660e8c7db86ff007a093447389a1118a23944dc88ab11c627244cd88e1138e263c02b824104fe0b34159840f1f663dac1ce871b002a00a409e81570bee17f47d6888d0dae1d6c27784ed0abe142c067873f001a1f24369488d8bfa3eb42fb871b00123d7411986ff007a093447289b91156238c4e4899b111a033c2af84e90a1649e273bc3a31f6e0e8479f8fa100ae4b3473b82cd25c1223605480ad111939de1d08f3f1f420e8c7db92cd00123d7411986ff007a093447389a1136a39dc970c8131f654b363db80091eba08cc37f803d049a26de47389a1136a26da961c0ad019d39de3db86e10db200247ae86ff0ea2203c4dbc8510f991f467d684c30bfa136202bcf8700123d7402b82811ed609fc1e7824105324c02365c9b911ca093202bcf8700ae1b2c1e782410fa226da4cece7705c91f4621980091eba018c79b8fa10fa2238447289c7137223ec49892c31ef20c84057899ca58700247ae830925c139de47f89b911ca091a365c057079e3e1c12080091eba08cc48e8e770e324b3417c8f7925861b843db87bf04fa09dc7db804f00c60aec37f8f371f66107c05782471f4223844e388fb1162263c4ce86cb086e3ed47d48499262f1e7c0f3857b01cd4b0e12083cf073a00744dbc27504fa0aec39589b71f651c6612086df0dce09f400e839c8d971d7438c86caa53b3ed47d4924d8eba493273bc3cf1ce70904739491d84822474739c01b004609f4370839c923b090448e827d003a018c1ce8f370dce0c84446491d8dbe1cac17c8fb506463de202bcf8704823dac02b8327252a0ca41928f371f6a3ea405a929c80af3e1c02b89c711c23e843e8c0091eba0c2421e83a31f6d17ee0048f5d00723c7a21ec2330dfe091a02bcf6b1f0e0fc41bf824100123d7411988ed11f60e841d18f3f1f423edc1849317263a3de497a843f086e10f442880091eba08cc01e824511ce26844da86ff1cee39cc96182e70d9a1b443b0826704d21f343e880570ff217ec1e48673123a272c4be531d8ed200247ae82331f0e3e84184803d048a23944dc88ab1e3e4c6c79b80b505f14c6e0558107018d4c5e0048f5d04663e1c1848f3f007a091447289b912623dac21992f525c23de297ac8fb11da0b9417186cd000a09a2970c43308923ea424f8464a59b00247ae82fb05fa0bdc7bc527b91ca26e44988464933b08cc17e82e2911b0be47bc46c9815a00247ae80390466238436482e70d8e0932364c8e100123d7401c8fa9046623fc4468917133a3dac12682450d921bfc1418fb71f2a3e8421b83a31f1a0f1c1c2499d91c200247ae80391f5226747d9927b25023e3294cc7050ea54a06392823d00123d741198e75049a091437a86ff0e0209fc7db8fad0ea21d4c40e852507ba019c13d527b933a3ecc39288e100123d7401c82330882093412286c90dea1bfc13f83851f6e0efc7ca88230ea1267647080091eba00e448cc2330df60932419c04b24f520ae415862910651b2e173800d0da515263b18784801300242a48f870d960ac448ac7af1f65074e0ea81d30055222679b872b110b018c13e4009910a0e7c7c6931b111223fc4468917110a00242a4929512324a62444cf6b0d9622141638fb30e3600242a492951ef24a0413f92cd046e0b9417186d1000a002c13492e1071122160048549252a3dac7bc823725021b2c13f8f95133a22147c683c104ce23bc44488fd122a3e8421c93170da20b92442c6cb04fe00247bc82371ed6152494a899d1f2a4c8c7d483c304ce23b4442892d1f0e128c94083a725ea4c72991c3a70d96152416d870926461d8c98d878510be4c843c353239f6a15243d48f86a5bb08dc47688fb04d2001417348a9939222a24cec6cb049e3e844ce85490d9a3e5400492951ef208dc9408f87094e4b7417292f51f52345c2478d12a5bb15247c38f95094e26743658f6b00124a547bc823704fe23ec47e88851112248c477840904ca001496e8f8d074e20547db499d8012152494a86cd1ef208dc940899d110a23ec96182e6a6431a9c42c499d9f2a3dac1e08f8d1f420e9c7db892d0a923e1c2539281133924662198918a5bb00242a492951ed63de411b92810d9609fc36686cf0e360b9c7d988fd11fe0b1c444888d1f2a23bc48b83c125ba099298fc92d08c9220e441800ea53300247bc85491f0e0e7c7d092991f1900260048f950a923e1c98f84a71f414c7e98d92810a923e1c11d931f1f524c8c7b59321003602d478f81371e6e041c5b08b63065e3ed43b7872b05e6121c13e5323a63e3ea498d80091f2a08ec99183c11f1a1124178931f1f5200247ca932307823e3422483bd263608ec011839d0dce0bca991d31b250215247c39323016a3c7c09b8f37020e0c9c5b05323a63e3ea498d92810a923e1c11d82f105ea1dbc7da83291a2e121c689531fa64202d498f5321a63608ec497531f9e3e4c6c94085491f0e04dc79b810706562d8298ecfa11f6e2144233531b849e1b2a98cc1d308b14c5e11a83c107094bfe47689c7121a0da2004d2ff0ede002297fc6cb058e3ecc2a48f87136f1e947da400980121b2c127843304760bca443c887001d002600489b6a5971c3c3c240098012))) (q (ReplayFast.packedGroup 6 0x3edc365875b0f3e217c2ca86c50d111b2e07f800d0012093416c82fb1ed63e547ae82830bf623844e382eb1f6a039c0c788e31392249495c840b102a3edc38287bf080e0ef438f88fb048208cc78f80ad0ec60ba4379843300520e72362c70510ae1e0c35092a885d71d7496e424d85f63e840068f9500123d7407f8f6b050617ec47189c9124a039c0c7824d066a3ed4254840b101e205440c8fb71f661c14986424d80123d747ca8283264e4ae495b8cc481ff00347ca80091eba3e8417d82410466093407f829d1f661c9497c92811e6e3ea405783370d8903fe073818f05f617ec47088e3138e272447d892501fe09040048f5d04664a7413b801d00c61b84395839d1e6e3ed421980af0eba0cec175424d80123d747d082fb046609fc1b685fb11c2271c47d824d0e561b2c7da8f370d931d7419d80af05cd0936073818f1f4209fc17d80091eba17ec47189c9124a03fc47089c7116223ec15b8fb306d60904119827d003a013c03180691e6e02bc1268fa90d920cec7da843d08660ba43ad879f0b36154c47e443d801a0024120839d0f7e0eec7cd843c8d9302bc0048f5d04660b8c17384330eb61d7424c93171f690936057846f066e1b2207fc00d1f2a0ef41ed8407093a3ea2073c24101fe3dac07392f91f66018c12683151ef20bec0068f9500123d747d0929d06da1b2c13e83bd07b63ea424e931c8d97018c94e824d0bf623844e388fb0dc209c43958fb50eba49347d4932900461b2a994c24100123d74119839d08660ba405486caa53b09342fd88e1138e23ec120827904ea1cac1ed929ca5f31c9415b9308849b00347ca824100123d7413f829d25f209e2073c0ff1ed6093418a8f7904823cdc073833706763ea47da83db0e564a0413e827f00d21e7c2cd85531f4223f617d800d1f2a17ec47289b9126212a479f846c81cf0c547bc80af01fe3dac12682fb048200247ae82331f4223f436483db0bf623844e388fb11620b9c171875d08663ed4395879f250209f42bd836b009e039c0f384988bf700247ae82330bf51b2617d80091eba08cc36448fd801a3e540048f5d1f4203fc7b583151ef20bec119827f053a3ecc39292810d933ea4362c43705c623ec4e386c91e3d03fe18a8f7905f600347ca80091eba0a0c99380ff1e6e015e02a8333046623f413486c50d9a091c02b92e091fb08cc47688ef138e272447088fd048e1b1c970532780123d7414182fb04663ea41e18fa1027a271c47085fb8bf60912972d2e511c926de030863881ff4adc7a8812503f603fc117493391ce119c3dbc9a1126510f60a4824100123d741ce87b70f7e3edc7d086ff136e10f2992c44b03fa1262991cb5b10e62d7a98ec2330df62064123840911c62724492424d849a3c7a970c0af06660b9a96ec3350e3a4b72940c24107b609da126c75b062a3de417d80091eba08cc01c80ad0ec63e847da824d11c2271c47d82e905ce493421983351f523dac1ed8718849b0bec0068f9500123d74119824d048a1bec1418fb325023daa966c65f0e9a20ba941c24107b60e7494186e1003609f2960c0b505e949e6385894b8d5621623e8c6a310b104f647688fb02791d5e39185408d974b0407b4057a5d22382006c00d0d96073402b46cb9092003202bc057048200247ae8e750eae157c4498fad1e3e1c0402087d1111a1b2a48cc981129522360048f5d061e3e82365c0091eba08cc06786cb11551f4605480ad1ef20c544974757801a10cc02b80091eba08cc3ab82fb062a3e8422d8f791e3e12c401c80ad111a0ba43ad86c70da21d747da89191f661f4447289b9126211ac79fc84f0f061c2c4288fb6923300247ae803900ae0b34381871f06f61e0c3a88103109e203c41180c71f6e22ac4dc89b30f9922360048f5d007208cc47f89b911ca0e8c4464757801a00247ae875708923e847d48f1f061e00e47d0800d0866167c48c884f11ca26e4250893108cd39de4cb88e09233015c0048f5d04661f447d982cd0e061e1c36f8751104622367db86ff04991f4600489191eb91f26119824c8eaf3de478f859f00123d7401c8fa1060639d442787570f0e1d9c35586888eaf003421980091eba08cc37a824d09df23944dc893108d50f4e27f854687a30a1c7b5400d80123d747d0800d04db0c3c78f413d866210dc17282e30d9a0014136400d9cee00247ae823307463edc37f83a11e7e00f412688e91302252c47389a1118a23944dc88ab048239d478f800d111a3dac3ab82871f660f441ce8015005204f40a581570bee17f47d683d30e0e13b429287210de50f4e36b87c90abe13ba1e8c0091eba0e8c7db86ff07423cfc01e8e7508260f441e987590a1614943e8488d84820f3c1ce801d04e91d5e78f800d07423cfc73b80091eba08cc1d18fb70dfe00f412688e5137222ac47089c711da015c120888d24f24b3438b871b0e3a3ecc7da928705f2156c01180b50b360e7427e84130ead4b3612080091eba08cc17c8023016a0e7479b83bd00aa09aa93ccf1f1f4200247ae82331ef202b40638103259a4bd421b9278a59b3de419892799f52266e258837a911b3c7c1d08f3f1cee00247ae823307463edc37f803d049a239c4d088c511ca26e445588e1138e23ec476875b0f92157c44687691ef20b9c19a87631f69223637486d700123d7401e82410466) (q (ReplayFast.packedGroup 6 0x21d44a58cc0a5bb20f496e532984461afa073c76301cd4c9e41e8858a62f115c0cb530f82e62672053c5010c7102960528011014d4c1e41e93058d3a2162980c71f25eb1c0c3a952eb8e660fc441852dd90ea330296cc0790a393e563f28cc11f2a21d465b52838fb21fa43794f959f2a4a0c1078c4ea507249465a8f950d62493410e8221197a2f7c5a58173257e23544e689830b961b24439868d25054afe0e286b103d632ce2408cb29f2b3e543f2887319814ade33181b6a53b27344c1529591aa07aa246c48d0312080a076c18701d94a0e65d87e3198103a60e780e9040149ee10f869f03bd24e632185ed127124fe4c5893ea49b196c7cd4fb5813a15127cdc22512dd0f7e24983de9f2b32f479fc69f1f6126d627e8546933b1ac423a81c503d525be34f86be92a714844a1c96f127b272c4a949398c06065c465c96f1396232a492c8490ffe24762458864922b25bc4e588d691fb196c44648fb8e3e218a476c0db023523962f787e724ee1bca468c7d50fc21bca458c98b11b9223634e86be911323544e6893c910b060440583e88fa71ffc3e1c7eb0f1b195441646c98c921ad2124c0410491128e32986a50c1d121635084dd0c1d10f604088ed138e226a205c72f0e5a18e21efc849065b202c432432b8dd61b7c02e8278827b262c46840ff8e061d42073c7030f0d00360068f9500123d740738f87052a03fc16983df027a4a5418d8cb2827b04f42058f36827b03fc7b5800d1f2a039c7c383271e3e12b419640ff81fe0f7c09e88e7134226d447089c711f6039c7c3800d1f2a09040048f5d04660cac7d483db123a1c64739843d05f23cdc7bc80af0d920b9c7da86c70da21cac13e8277003a01a416e879f073a1c0c2cd87bf0aa63edc3c1884f261d0cae07f83df027a238c4e4890f001a3e540048f5d01ce3e1c14a824109460cac1de891d06d23c7c0838f37087b018c13682dd04e90f7e07387d2865b00347ca80091eba039c7c3829506590cae1ef80e71f0e0cac7bc831f001a3e5425180091eba0bf414a813d11c62724487836911c2271c49c848503ce1e34031843c8f1b040c0738f8701ee10f679b81071e3d0f7e0738f8706563de418f800d00123d7417e80ff027a23844e388fb08de0904119801b004e02a473982e707be1d6c3ae8fb50e5609e416e87030de61f0c432432b801a3e540738f87094600247ae82950656102c79b8f1f065b0c2c083813d065a0da2205c0ff04824a82196d30711c50cae07f80e71f0e0904196832b260903fe0068f9500123d740738f87086603fc7d484a31f420c2493d813c84db1c94442413d801a3e540048f5d01ce3e1c14a85fa81ff10cc0068f9500123d740738f87052a08cc2248f7905fa17ec47089c711f603fc7da83230eba0b9207fc00d1f2a00247ae8fa101ce3e1c7bc82fd094e0a542fd88e5137224c4233884f11c2271c47d813d063603fa09ec0e71f0e00247ae8f7905fa090411982e905ca02bc94a92eb111103fe0738f870eb61e14381891481cf00247ae8f1f0072102c09e80e7001a08cc07f8433089222347bc8245015a238447289c7137223ec455893105d21d6c136855f0196040c95f426d9f423cfc95c846681ff3e84136840b0bf623844e388ed0f1a3de40048f5d01fe3dac02b8f37027a039c7a884b5128503fe1208fa104da102c2fd88e1138e23b43c68f7911623ed409e83db01fe10f2458c13d08161d7496e8f6b01fe1e847d9478d881604f4073824100123d7411982f105e6008c05a86e70ede0e749418f371f6a0ef47b5834100aa0992362c0b90d11127638f82d8887b3ecc395827d003a10f2205c13d001a3e540048f5d05060a747b580ff1f65099e3858858827b04f44468f1e827b04f41c58267093604f4219849d04fe102a24ec267093604f4219878d08173e8493d85fa8787197c31c42679f52039c0068f95048200247ae826708163e8424e8d29196e0f0c362478d801a3e5412080091eba0a0c362c29d26023daa205c38b0279099e09e84331f52039c12080091eba08cc13f82671ef2102c7b5878d0d8a4bd2205c27f056e00247ae8fb30df6099c7bc813d01ce0e2c2198fa9048200247ae8233081609f43958fb50eba0ce44ce440b9f5200347ca80631e6e0cdc68b849d1f41099e09e8fa901ce00347ca824108a63e8424e838b1a520f0c7b58d17049a3ed443583430e5a102a126c72b0ede4b6413e413d9f5209347d0827f048209b42fd88e1138e23ec0068f95093a002409e82d91f66039c7ae86cb1ef210dc9268d151f6a0cdc3958f3700c609f41de931c827b09fc15b8f6b1f420904073878d001a3e541e180091eba08cc13685fb11c2271c476813d04ce3de438e8fb50ede0bca126cfa901ce00347ca824100123d744588283053a09347b58fb31ef24be479b83371f4209b421b8d1491633ea407388b11ef23e841368437196922c607382410d971da417946c5938e23842fd424d81ce00347ca8241001209347ae440b910a3cda126c28305e63dac36f824c84db00241368f5c85d71c0c39282b70ea10936178801b04f103fe12083db0e4a0adc13b40e781ce0c547bc40e7801a3e540048f5d01ce063c17d8e7501fe3dac141932700ae17ec79b88e111c6271c4e48925049a0dac16c82eb1f6a1c7c95c840708160ef44078815264a) (ReplayFast.packedGroup 6 0x13ee4c084fa9167260445948a1930222823fdc9a10ff5249e4d08926918b26844624979938e25e2441c9c711051fee4dd87fa8da7264c3694979931e1b4a4bbc9950da519ce4bf8672929f25ec33948a592fa19ca311c9790c45222e4bb862289f7253c27d40b1914a02c2007c88b001d4ed638d826b846a09aa9d9c17b03d71ac40f5539d8c921ad635686b4a627198c9d944a38bde128a136c23d04d94b0611f92c0a61308f498452a1847e4a8297cc72b250d497e11f925e89cf131c27344ed898e13b23e2c5f30f89096e11d825a84f708f413d427d847a09f2178c23f05e109e611e827884ef08f413b4275847a09d2309c5ef0c25183e2f7860e8abb132c2ae44e9898e13a2275c4c709d51426264850885f308fc17c42f3847e0bca17bc23f05ed0bd611f82f49ebb00247ae4f8d801a3e321cec2410739257632c895ca4cb083c9ad4991907a4e0a4b1c8052625255e11e92f8925f08fc4c848d58cb24992306d3ed17e218346a2864f169621b439c8d47107a24bc5b1837d00ee0d949fc869f0cb21afc35d821118b605cc46a492f8d3e088c94993290d8234ec31486510b46175c2ee807d10c6350469f8d3d0f1e133c35784f30a9a15fc9d485208c1b2fc434f865b0d7e084462d817316964ca45b180770d760df41b288d51a76029439d8f890c1a0fc41fc8d29276a200c41687050ea6233636f87848c1b2d2c34f865b26522d8c1b28bf100ee0df435d86bf0422316c0b988d5014a39ac69d873b1f1219342d193ef125e23344678823138626ac45b89570236148406d84cd1a7e18342e7939c91ab1ac42d192650ba634f469f854d01b6046c45a89cd11aa258c0f481ef0b060714237878f24ce34c29fcc0a50eb23e229f7c21127de066a9fbc0470af14fd6399882aa7e74a0c41553f18ffe20c29f7c17318b5184632a86a50bde05b430853eda7ba350c9f088731a8d4fae27f8638a7d319e434381e2a7cf1aa40ee53e583d219c42c053e389fa17542a346118fd6184295fc1750d931924356819b257e1b229f0c6ab264f1f9499353df825a02929eed3d51a854f6e0ba83ca91f7202447d53d9907a4eaa9ebc86f1a8d4dd635285ef02da4dd29eac8791a894f4e27e8638a7a314ac31c495d8d36176435e493d927a25729e7c7090ea54f364a1851aa79705f433353c99a8e21bc6a153c790524f1639987b4a7871ac40b981eaa7831f9441653bf9f2a066a9dec841107e1bca4aac9c312a94eee37988d10ffa20a249fc64d0335237646e893f095d4ee69d4851a96cb01f45b249179372245a9dbcf9503254ed640187e5082620b29d9c803083a20c29d8c7e5085220aa9d7c0e31a2d4eb64058498a1c7097c87141678cae059a9d5c49706594ea69c589508c0317b430053a78ec64dba9d2c4f30a3d24264d58909068d4e8e9c588b4a68f19549a353a18ffe20b29cfc4cf0a354e7669e84cf1a814e3e1da938f076d4e6e46c9399923e0f2a448c00f130222420b3c7f102cd4e5e38186f2a72b05cc0cb539380ee066a9c8c5ed029a180a9c7c04904b5493e3588483249d250694b88ce823b047445ec94111794e367ca88b6a71727344b1538990862fce3f28858925f2d2c0528f7f00ee01ec5f9419d847e24ba0c9c19d0c36064a9a3c5ef268d12162f78484935326ac4d453878c5618dc4165385850a3dfa9c1c7ff10c9231e2f786a30fe2231a9a3c7e3268d059e2f786a302cd49868c482a724c1242e4a0890aa703097c1e5537f935624229bec5ef02cd05be0ad8169005505760b7815ca6f7074410443e78aa61a221f2c3e50c6e0f9a9bcc80b26c94dde33c867b08b14dd63f88610a6e306042088161036d4b4e2c880fc998349cc0ee4cbf907a32f6405848f10c932e62f792d29253272c4944cb78bda133c2ff491b939a246a627c65d0d7d2f7e0b081cd26cd2d2e6278cbf169621b46604b4b996e313c65f86ab26e232f411286c1111a18a432c865d19722f7c41e885910c61c2c3b187590f0e1cdc2ee8b4b014a4dce03c8f5292eb27344ba8622a6e3313c43c8cbea6df201440486f2a67f083c99f536d90b24dae3b1870b0f0d4cfe99f84910c6e2192968c5ef25a14da60b093678d56077a4b4c9ab12d132de6278cbf10f632da9b2c83d10c94d8e03c819a8fa31fc43e85361884206d29afc5530b314d76248884926962192333c4950ccd059e0b38610a6b7071c24653598be61a229abc7250ea54d5641f8858a6a718840ca535180f206529a7c4cf22394d3632285c70d694d2e31b93498912199a9a3c6a30c21237e4a088dea6831a1c42c52dd8792247e4e1891ea57f261c7cac9c3119932ee40087fd0de505760ae802a996b1aac659c84310b126ce4dc89b2989f3e543ff92dd196e249465a9341105a18ac33186550cb6197c5ef8cbb197a32e434686ad0b8a32cc3648983139a23541078c4f02e64afa659c6ad268a32cc62781c502e607ac94e86c899674d146598c4ea68b1244101868710c94cf60ba847f26794d0e107933ea52b1ab40e286b5130627340b9848125294d0696e8423196d4cfe2489250a53b4a7446a533d8c921ab40e2931703d54cee42388450de54c4e2f99312a6730cec90053379092125443553358bde1a8430853338bde1842998c6a9265f17442a98578a65b1c0c3c2532b8bde183296ecf9525ba)))) (q (q (ReplayFast.packedGroup 6 0x448e32d86baa13342649ee511d93064b140f450999a8601c430685c50b6634ec69f80990cbe1d349f14cc1899e18042b3895f12e1038643185890d1101c607093ed0bbe34ec6608d450e6e175c69f84f317e219342ee8d3d00e24264891911d0d26133c9e68600a24733047a850999ea21a7484c511d9a8242fe328888ca13305340f24f51a132351249ec51b127a159a660d3ed0ff7196c268c69f2651070e78e81ea8307060c01540e180e203843c48d41263642fc9818d4503861a7434d8d471a7a1f2c8918833223a133c1e2cd3b0cb21b0a0e1c0710d8203860e18071217e038496d41c381c235045f892b500e218345328a69029a06447a88085011a1a9466040e19a862fc4324931b01c24ad434686b5130a49c43fd40e19a863514070931b0d1a2fc432492b507e201c43068f510d6a02644c289871a7649c44aa8f950c0606543e38621078903866a28d430d1a2fc432486b50c1a01b498d898524e218040708d3d13064e2c962807109a2070c62d531b8bee4ad4038860d17e22994534814d03223d44042808d013249cc69d93e726354d3634e86c0a63b1e5c2c2531b9a7a13a49a753038cb61b0a95ac071256a4b8634f86c0a5b705b46a052bf8ce2160295acd43256a4f5295dc72b04f913464c18985271649c430084cd01c201d469e8d3b0d524cc42bc84d1026a34fc2a580d30b014ad6038860d084e441294ac4270c1940be8178612a51b20f4433509990da351a816d2a5048925de44889769e3b11bc9bc49cf91960652486c26f25b517ee34c86510d7501c60388d410bf61ee6352816d0fe24d040f14793910622fa038cbf1041a316c0b982231a8601c46a2864f0d1a1ad44c38f950f721e4c0ca47b997e201c46a2864f0446350c34686b5130a49c43dc81910ff7205430147b997e201c46a2864f0446350c34686b5130e3e541068c5b02e6065c3c9c14d0f261aac0f181cd1a62267c68b47939a864f5c6a246d3907a218a2fdc0711a8a088c9e444f58a9a15fa26ac6331061134627884f31a7e03c494443c5a7ea147a070c4cd099e01d469d40df8ade1a2203ac74d0a8501c6306827f17e2299c531820d0446316c6a181730c9217ec093812d026218446a080710d1a4e743648983130e0fc4962938b12aa3e540ca814f02a201d469e86d301be34ec2678f851e3a3cd427a851c81bf197c3a685450c6620bc3f2859e80eb040c5338a630abe176c2e88d3b1a7e13cc4d580e101c6037c44188a7121a03241b48f1680e32fc4324860d14ce298c6a0868d273a260c4c2898724e23e542688d3d0da60f1469d807100ea133c3008191029e109c8f89099256a40b21e2d38b258a17b45f881730d62203c081860d04fe299c531850b0baa197c3a685451a7e13c42a689ab12ea15fc02880df139e1804301819709a613543dc83c48da7183421386d305ba1d343c8c70709cd1b4e12a8253262913465f8868d273a261c7ca898524e2260c9c592c50bda19240b986b1101e040c5338a630abe176c2e88d3b1a7e01c403a84f3135625d407180df251a1804301819709a21ee41e2857f0ce221cc0f58d4708de26421e2c7930f221b4c3fd8977078a22440e093c2a51b183413f8bf114ce298c0c8814f1106109c453890d01920da480c45fba51a18445f882231a8619241068c5b02e618345338a631a821a349ce86c9130e0fc44aa8f95032a05340a781510bf634f494a811f011a026409584e91a76133c28e9209208242ac27ac4f5256b4c6c055800f11554a560068009076517ee081827f14ca29a42af86a90bf6021404692d48bf717ec78f88e9115e0342946c2231a86083462d861117e219243068d410d1a4e744c18985258a4e2c938928d1a76070c69e84cf0c0217fc0a681910f8e109c915902fa5de0eea0e1cbf1251a34ec03a807102e6040c2af81c30c02133428793311a7e4ebc4d541c397e205cc3068a6714c606440a78427205e0344455800f038602ac0f4528d80da2fc40b981030c1a09fc5338a630a16197c3a693e30a8e150c69f84f1099a26ac30080df01c2273e018814f0102221c44e49cd8d321afa4e5c3f9257d272602180470c1d271e0c589c380be18e2271c4e326552706385870d105218cc29f49bb9a8e21cc6a14185830a00aa4dcc5670afe4e2c4ad48e58fae23924d5c6af27c9268e3b1878689b71bf426d49a1853a4c72003c23d000d06f611f81bc933f192494a46ad8d5a4d32124c70104911b2e11e86ca932b08fc9814993847e1b2a4c7c23525c1093611f824c8803100495d498b85164a324c0c293256907b635881ec84cb08d4132438784720e1a1c2c23907090e2611c8388870708e41c14269846a09a2173c23705cd0b8e11b82e285d308dc17442e5846e0b9226bc4c309ad136626184d88c0b17b430242478466091a2c0c6af0b01180e2f686028bff17b42ff41f18d6207c20f4c6b103d107be35881ee8b0f1abc2c345858d5e16122bfc6af0afd160e3578582849708cc12542458466091245dc98b1175003e4dc800e918726e4461489f9372227a443c9c9110d25164e489449183272446048e39392238a4afc9ab12bd241e4d58906917326ac45c48f9935623e2445c9c3111525fe4e189c0914b272c45240b1939602c24a7c9cd129d24ee49d89ce92fb24ec4d1497b9276267a4a6c93b1299) (q (ReplayFast.packedGroup 6 0x359443c868d041e08846b38c6516de24942e5943ea88721cc4368a7317ee29c4a118d63041e1ffc4928c61106234d40b9874d0e821d1c0e28b4b285601dc695847f07f2496c9d9544187be50fe69c899f1a4950f6405879d285550e60099438a877212422c54398d524b524ddc0db1376160aa1bc74d106150d63a68b4aa86707a40df81e2a863083c631542f81b607a2a16c6a90d1150ae247933b10c950a61108b6ca84f004413d4bf5a84e2fd43248d5ca84f190c31e8bf6a84b508443c886d1ac9508e1108b6aa843108c6b1941f90e6359aa0ecd6110e63572a0dc077139550663e493ed929a23aa038d3ed00e219744b78071043e4fb2a0bc79d0f361bcaa0ac70d09d5504e43188650f1e11bc2c2896b11be07b25b1cb6303d1504638884e6a81f2124435540d8c66151aa00c4fd0b314ffe044817f1a814ff62a6894ea7eb1ff43e244f589e613d29f1c0ef00554ea699893678e1a13b29a9c06304f94aa694e86b4a24320f4875c7ff10c5437e04a81baa17f189c31a81b89a8b1d243794d438aa616826a0c663085e06e269fc715262934f689090eb050e437a69dc3b325520eea4c4c96913112fc65f8860298b718045f8d271130a1ad25b1c6210b01273623f81c5276526ee33881e88aff13f42f243c58ca22732039c05d05a901c64dd807100e62fc4324864f1a8623f46a24071a7da01c403990bf137501c66a0807313764fb447e8d4526ce34ec39b8bf100e22d8c03c83c50d5615fc3438c5b1a7a133c34993dd0f8e216262dcbf10afe071c62d81730d0e06fc03989bb27da23f46a293671a761cdc0388b6300f20f1435593e30c521b042e788651a7e11bc27981eb0a3e4a5c46d457f80e626ec9f688fd1a8a4d9c69d873717e201c45b18079078a1aac9a989531a7a4f8c31286290d82173c41e88631a7e1a243c784f30a96147c9d4857e92a7133c34989530c014f8e039888d13754d9e03989bb0d56221a9a9c9bb00e605349b34f1d8d5607821e2c5a300e601c45b185cb0b920f146a14d4782e6036c0ca8d319f2a4f5a694c69f03c1345e31b820294cf197c9f849bb9a8e26ec9fa4a6589e6036c53293d6939f273c30149bb80e63cfc4dd4a6592aa147a531c5210a3e17f49a948878cb21afa306c3af03bd110e310819a838709c440687308163011c04f407380e63504a008d1714ca1ae49ba407394ca08440e1862f281a34f45f893e31a8a193ca008d1714ca1adc2d1807116c6316c0b993ef1a6207140398d3f0ba634ec03c84cf0e6e14844a88959258a225c0f593031e3a34a2039cc5b14ca345c35b9401281a070c317807127de34c40e28bf102e61ac43fb8d3d0d2617b49f18d450c9e168c5b1860d04fe299c531854d01b607a446b88d911b622947ca891f111625a441a84f709f2160c3c787971016219c694846f07fa4c0c1e583c9032e01cc134813f088623bc44380c10161070e5328211281a34f43498bf127c6351432794011a2e29942d1807116c6316c0b993fd1a7e174c69d8079099e1cdc29093dd12a225643e392c5112e32d49818d311a5207140e153fd9a7a1a4c2f6854d01b64ff4698884327a94ff635881c503d2235c45293fb906a4f529f1d40d2802345c53286b90d6e4f8c6a087e326564ff442c53e3a81a34f4532869327fe34ec26787ff27c54fbe0e6884327f54f8e5f8807116c601e43218d170d72168c9f187330a424f744ac87c7112e20b41f893eea81b345c53285a300e22d8c5f885d90b9e34ec69f80790c9a13cca068d450e6e147c4a892c5271626ac1088c5aa81b29941088d1714ca176469d85cf1a7e13cc5f8864d00e22d8c03c94010b46316c0b980db27ae25547ca851f27de1ccc1f8940b8fca20aaa00cd4728024fd2a04c059013d26ae0b980db1355500653282112801501e24a9402a80b1fac213882ca807212443254019a2e299462d94011a7e173c2cf40e1839a2124070540197e205cca008d3b0c9a01c45b180791a2e299435c85a309e6036c9eb87ff12aa3e5428f92eb033550066a393f527ff18343a68d1714ca1ae43ff8a68a7ab2194431846f0f1e07bc2c1929592d2236a053c061014d29a6213883094cb345c038822f038e26ec35593d50bce17a42a993ff1a8a2994312883d0d112996355860d14ca29a494a87e5105620b43a187490c5e4ef434453fb90b21a2438587670f0d4f564dd8d4327f64f529ffc8791a854ff6420870d0f0d4fee306874d0fca4a5441553918f8e4e429f1d2951061064e4658192a79b201c1c787c49a2f2fc49f693cd0d3a448c6a2864f00e22d8c68b8d3d0b8617ec35d8d410cb21a4c69d80790e6e133c9ee8521102a4fec4ac4d1797e24fb41088c5b02e64f3434e807116c6235435d8d3b0c5220f49f180790b92219423781ef11b622e408d835b1a2d188e31192970a3d4fee44b93eea7f3010c04f53cd9a8e4f349fac86d1a894f9637087f4a7c7036468b53dd8a42250e4a185fea7af23644b389aaa79b4fb49e4c69f22454ebe3299374a4ef49dc2ca855ca69f13f42cd5329a77a216298dc5570af14c0e0ba83fd03354b6e2798580a56b011c27450998e161e127a8c5550d1101c603885a321324ad49a6909900e24b6c69e85bb1a7616a469f860d0cb202649f1874d1ea106160c58184a5b7426403885a30d361b0495ac2232131) (ReplayFast.packedGroup 6 0x48d4917804108821f24470891304ee0e141e3919c80071b44363843908ce24c495289170f92000c1c44933a48a48e48b880410e021f24a7b8932a443107c1b584b8a40b10d423386fb0082434649892a50f912686a8282fb093648141b5827721a248848b4922723460f044d0522184721104a8188ff12024a943db8467246a48848b0829d0491434624d83af096e445c220950311fe240495287b708ce434491a9161007e1be43e45205893612e420f95070f5e4812a83c4412a0e119c49692e905ca0c7c1988277230d541e3d791fcaa0b0c641d684b8aa070ba417280ad06623ff2a80c879157953fe43c8aa8a9fb21e451c54fb804e4dba5f8c63d17e12aee43c8abaa9f3206481554f7a9ee110421a91d6a9ef48c421c91dea9eb085410154f3939a4a7631e929ca94b0dbca5254f18ec60dc43c380ff0f3e475c2e887ad23a953be2e786baa9db08ac44654eb8ec653a617d8786a9cf3f641818fd6a9cb458481b830b23f9538e43c8aa4a9c31dbc17954df852644a2a6ecac115523f9454a54db90f235baa6cc8791b65535e43c8d2aa9ab29c443c8a76a9a7005c00c936ea6a71cac9a954d18b9616fc59754cf841e52d2a66c583299719a435a466d90ce21a4404933a81eb19b444540f381ea03cc01554c98dc61ba43cf54c78dae1e7aa62c27d10121cac43554c3839a078aa60c45508b2075417a494191b625a446c86b129811486327873700f2066c4a08520a983036c279888b0cda1602a5fc1cd03c152f633c867b08b552ee205827c890b194c24254b98ece1572a5bc6df0e9d079624884bc82d71a940b581e4a96b071c0f0544fa89e0f22a59c70305ad52c69b7886883b7076c33d81e48c0b171c302491d909224729f3c1c727cd52be21c90eea95b074410254ab8a0a03bc2cd54a986e252929f6d3ed09ad529e0e381dea94b088425e52558ec64952a51c873189952862c885e4a93f15342c1549da6de2192a3dc17528f5060e0c38182a91f1a6ca47549b8c82192c61654999a2e1afca4bc6290c564d12a4ad2a10635345e33d86790922345ca49c49110c952464aa88130a351b0e32c85df0d85188e35784f30c45523e2ee86c0a9171b9c3c354479162248298bd25b13994716a2381f0a38307340ef4d4789e6351a89ac84710d53f9e95288aa9fcb11f417091c485fb3f9417e8fe7236a0c3c80142fd85fa0c2c18490089fcf0c0c182901a9fcb3f948a38fe7060e44d27f2d1c11fca0c3489d51c186020bfc7f64cc1828a0632323d203204e0c1c8e045118c8e522a286c5ed0a1a25b44b9927112ea225c4df81990a22206a4e2c173262e4f0a30ac04b2629181603c86c88a1f1a4c2a68cc08a1b17b430a86050a1e0664464889712ea2714286450f8a1e145c4ba89bd1035351e03c8d46a91b05ec0ba8bdaa91719043278c428a4f14dc2938638a9131c8c3908638a90f5214a4186470c9e192c61754858c7a190c31f8c2ea90731143248e5ca9031c04972d2e5048d51fe0ba8196a8fb133c300547b82e631e23e7c7cf121d41367de8f2502224132a3cc1cd28754a7694e8d14a8ef153407193d496cb01dc5b254758e4a09f2a39c9251a6951c622b89cca8df004c04f47e18cb61f82a36c077023551ae05a802aa8d3166c9435467907a1ffc42c88630d4e268aa32c35b0235518e2c885e6a8c31dbc17a5459886a119a965c7692595514ea0f9458a88f4a542c25393880a4e4aa20c6ab271150c6a2286ab107a1c2c0e6848b24ce116c9b28763047e18bc9b7942989961a22a12c7130fe91436286881aa8471fa44154d158d1a1ad2510c071044a28825fac83d09664db443347e1907a1ffc4c8886309664e8441887e10faa1c7ca1f4a2180e22fd45108d1528a550863a193bc9a2b2884a12807127c23454a0ec8791abd34563468879285250c46a586ad253a511a510d42500e228845398bf714e23594a118d49041e088403c85c918c221b4a108d631a2a1ffc695848f28c212e443288690c56211c1f6872b28564a0c1bb87491055349e20b94609a2b249469a89cd11b622e46908d1386b6036408d4a21a84a2fd40388a210cca5074439868d17f635342e2820f0442249435a8c6516de260c962944102e63454693899f1a253456a2d89cd1a292886a128bf500e25074439941f0d1a2fec6a685c5041e249435a8a2118ca34e44c18d2f258a2732a30c8032742123c418886510d21fa4a2fc71f267529be31b820894db105c52dc86510d24e844188847108a1c7c38286f29443123c4058925082e20c4416886510d21c7c38288470ea612e415b83e504824a0c52d8a6d14de288453085c528bb1a344cf545b8906515e06c81eea8974cec431542580e25094a2b8bf528a6197c43c944aa8af509432f945728b335944368d62a8af509432f941f90f2507aa2ac1c5289b12040f6542597ea01c4a12944d28a72fdca11820f18c205cc5388a73197e51149d38d2b0f8e11bc259848b096a348469a80d906b607bc46c88db12fe247c9bf87e51ac60ff43fc881b23da51461e487a1289f10e41a2544d90f22fd4a2287e5289750a46af94310b961a349549446a8931d143a586f2a88f32fc53d8a771a5a4e9c237848b2766071469b53a7a88a20f43859365274e219aa22c83d1295510e385943f8ec61bcaa12cbf500e25094a0e944317f6))) (q (ReplayFast.packedGroup 6 0xc9401e9365197e10cc4788fb5229253141e348f18db61b749d34441907a219c3b18325007a0dfc9b28809197e434422083c704ee531420f91291f6911061bf883d10ce00f43b190d108aa4d944048805132245f469b87870fde216434e9126878f24cc8bc843522ed0efe4048276864b00f49b288090c5e20f443389910ec60c94381874f01fe3ed43c3841f0d4e12ec25c83710f3e154c93592050d110c9641e88670ec60efc1e3803d06fe4d944048805132232fc192841f225243443c3845511e2110421a94f7239220645538aa924a90c9641e88670ec60efc1e3803d06fe4d944048805132232fc2338325097612e41da90d10fde11543c388f1088210d4a7b913b29e24302478ca9b153a4952192d365007a20f4433876308ce0efc1e3837f0c52264465f832521a212dc22a888d11e253dc8d548f1878e2fd4220843522760a1c4788cd8864b0efc1e38991197e0c94a188a4317eb2fd46674a43a6ca20f4433803d077e1d8c23384351486330e143828d228d2fd639c8db4948712f41df83c7007a4d944048805107a219c4c88cbf1482290c66c925517ea1a74478c87919ad0c9601e883d0fa223c49b288670ec6119c192914d23fe0c3c8114325807a20f43e888f126ca219c3b18467077e0f1c1928cc322c60c347fa4cc3997e0a0466143bf807a4d94404883d10ce26441df87632336456425c841f08ce03fc9189207061245aa8acc3bf233620f44338763007a0dfc9b288090c5e18a44c88cbf21a24564a698fb50f0e45ec353841f06e212ec3cf855329de1a248ef874f24d648160f991a4a3bf0dfc22a94f724520f048d5d4d91b694566381870f22b1466e41e88670ec61f4401e837f109e126c47890d123561c0c387870d2336477a8d5d365107a219c3b18fb506fe115401e8809100a18bc4c8849b0f0e1a9c42c87f122fa53dc07f874f083e0dc425d879f1442154c93582150d12469605980f6a2fb297c5309254a2f703fc12d9159a3be45ac1819230a29308fc3b794fb05ed449e43c8d3491e3126c25e84b9084228821dfc3bf007a4d9441e88670ec623c4893837108ce2d2c148828722b212dc86e512f844a2232478c83d10ce0dfc01e83bf0ec643444789365224e0dc4233915d227a0c1c7f75127a6ca202441e8867077e1d8c3cf837f007a18a41bb841f097644a43c386a729de08749b2883d10ce0efc01e8377083e12ec4c8933f224d44a612a87ef0769449e40487630f3e0dfc40286330c5e18a441e8cbf288a1aac9ba87ef0f0e3ed42a98689037e075c0e583b301ee08ec935859b282e521c2d1912f224e44a4a7e512f962a1cdc5745129a7864ecc5005127a58a260c68a8879161d4346a6094e0a1830a1c121883d10ce1d8c01e837f26ca202440286330c5e18a44c884b707660ed43f788570f0e534c7da9059043a0534399883d197e4cfc0eb82250d12224c265854524aa4a444fd8a4114a2293452283fd267941660d3809c9f6b007c010936e91e323c44d0d1d1060a40ca478c30f0606402a1dfc03d06fe20f443393650972107c3b184671f6a2d2ca6094e1077e46dc8a4830323f10efe1df913d05fe4572233c70f29a6096a1dfc309061640ca01ed365101220143198629107a219c4c88cbf109e126c17d86ab10b21d8c3be87810fe2534c98a9505244203fc1df823f062a494c25e84b9084200f423383c711e226847dac287051a45224d0c02114a61cdc1108fb5149123c6903916b24624904140948088cf53fc1128aa4807b32fc9b28805101220f435592211342264407f88592a0a1df43c087f110ce1d8ca69931505f6213c24d803d234a46ac8cf913300821c048689458807b20f43558859077e0c5425c83af26ca20244028cbf24422684a8282fb109e126c01e87af225100f601e88e70f6e11b43d79180807b1bec3e48247007a00e414c8fd2877f32fc9b28805101220f435592211342264407f88592a0a1df43c087f110ce1d8ca69931505f6213c24d83bf08ce45f48bc9177224e48148bd446786fe115417d884f08ce23c489e91d10df60a1c97248f1878e416421a913b050e2904521925288cf0dfc22a91df29ee43021dfc37f08aa32fc9b28805101220f435592211342264407f88592a0a1df43c087f110ce1d8ca69931505f6213c24d8467077e23c489787ad2337466c8b548f18f5a23c2499c43908824662001c6fb000523c68d5919f126644ca233c37f08aa26843b182fb109e23c423394f720b2466c1e391ab1266467a8cdd231248224ce380800288cf1bec001893311c24ba44898467088246641438057213e41862c8879e88cf119c36883850712002c171879f0b2241841e3828700ae427a830d199066e41ba499c6fb0f92091c02082872335119e17482e5015e1e7c2c8909f066241ba001c43908ce000c498892d254a4ba43e4800105d123c64d0876305f6213c913843908ce23c4498892d122e4ba417482e5001602bc1c1879f0b2224cc8305227a2ba44b4897c44121830f1c82cca9b153a494a4d0c23d04f6008492948f18da21b3421c8467126224b448b88f125d20e241c2800b05c61e7c13b8591126644bc830825f163924ce1e3833720b10efe910950505f6126c49989a10da2489c8b091690872119c498891707120e1409f83bf21820ebc8ad52278da21b1c17d849b0006) (q (ReplayFast.packedGroup 6 0x4e3c161882aa9c70bec3c25185884612ea535c6f3064a2c5421184c0864b132c2648027004221ec43c886d15b62c6c01e8491091628d417c8a9114d654f419294e30f2e2c042d0859901ee049c09484c094d721e443d8adb10da2c6c01e8a91004232fc13e8491146a203c26584c90f1e5324a7180d301b2166c4f785d10baa2be43a78ae9230a12c41b88a6aa30b2a4441e84c7230a133c3e88b0aa9c721e443d8adb10da2c6c01e848b157a124451a81c5197e538c0bd8a9108de07c446d937f2a7e0c94a9d84c0864b21e44368b1b10f62b6c01e8491146a32fca71817b09162af40e2846f03e2236448f87f91522203c1f8841f0796097c192553f86920d141a382e104be29cc1b58a4eaa7b132c26480d301c61684580553b952228d40138021096612d4110821d13de03dc50a80d906b60ff4841553995a2133c56b5537849e0ed2a9ac0eb0ab6166aa99d12b0f0654c63b28862aa5f1a64307460b8c1613b26a2c7431a8954b638f876b0de554ae32d87ff14b554a632e888caa4f1a7c6274b67aa4e347406c8b66aa4f038c06d8b60aa4b15cc977552399e233b43e58cf2aa4314d42bc551f8022004c0804a97952e2a64379551d8ede4b02652c0dd1949546e120823f08b954663e286f2930308d44c04e779cee092aa8bc05d013954561698b4aaa27049407e551187aa23fe3928276913f227c47f42659cee0992a87c1c52785543638482c92a17011412d550991d2228403f55078102541645088e8aa071b7c3c3427b8e4a09eaa80c05d04f553fe3958276a9fb018c13a54fb9b0a036c5b954f180ba09e2a6fc05d04e9537602e94d98e4a09e2a6ac10500a201fa9e0c4232781534e4cb921ca98339dc90e54a98dfe1eec3e654a5925a2144235548782c208baa40c3ab03c5516613c80210de54e9e4168cf0a67f33cc4398ceea59f014c8f452b380ba1cac13c525580a609aa914c10301f9489e3ae82e6a43b01541a091e8a43301740155215883e0b528f4c71d04d1477e3bc86f2a38f02d492f51c38762078a68ac63d1a29466e05783210f9f1f3c1b4518f82c2076a8c6c72b261145f601c8244a2f71ce41aa83fb23e945e63318830a2d7197c33180a2833f067c66040c98076135c96780c8a2b301a4031859aa2ab1da418a92c0a0c31d8c3959060a2a700e4925494d8a624bba3e7c7cf05cd228e4a688a2a2a308740ed51498cba08ac0db51378c6e218c432872b07c209f2717c5bf1c5d44be2d485af1c6138be2d985c51c5d44ae3b18782a24f195435187e32655434629a8707008e13b2860c7030e1620a20a3c147016600aa7f4c6a903c53f963a4882e9ec31da438783170f0d2a9e096857894d72c545528a4f1522297639c83fb04be465201ec6ab0079294e1aa825f231100f601e821d14a3108425d493382c6183a192ca5310f2293a01ec03d107a216419293a726ca20243198629132250c48978867267e131c00c84cb0dd2009c36d80210f0e541491080ff12660dbc04e879f01ee15142f4859a92671ba4013843785f20c6a01ec83d064a4e9c9b286db10ce1e0401e9431229100f63c0883d064a4e9c9b2885900321b6c01e86370c52264465f849b086e096c1d387d1075a0ec422a84bb097244bc16081b91442537443c8aa5157a3f9454844378f020c949d39365005200f44028cbf086e24cca18839c886f0c949d3899114f64d94314912f10f229ca192c03d26ca18a412086dd002e08ec11f86eb086e0c944998a410f0e29442b986ba94831a8c3539314864b2464a5282fb26ca20244c8836b01fe0c9248cc23f04760c6a21bc23f047610dc48c836f0635246648c94a9132229dc01e9365101203fc5a587391ec1246611f8241047600f44994437a6ca20244c8843701fe10dc11f82410dd608ec11886dd007a4d94404899104fe48844998a4122a648640208701049223a448c87870abe135c52cc50b0e9d29464c894d4948308fc120845514be32fc52e847d14b110de11f824108aa08ec01e8a41244229448aa9217243a471c181843714bd294637586dd0f0e08fc11d8241007a26444998a770e6e29ac46a887914e1290611f823b048200f44998325807a3d8411f823b064a0d245208a4586362d2a520c23b047a090414c828d22550c9601e8f61047e090422a823b047a2904553913722a2454c8958331064a2a02520c23f0482115465f8a41148a3fa44c88a51048200f49b2862923d2206490a8879096e22345264fe988fa28fa553cf61002e08f4120801f050e2a9c14e809d084246327b0c23f0482115411e918f242e48748e3843706622a027aacf6105320a341528f549ec33fa414f82871ec13fa6a6f8f569ec7453c187902697eb3d4c876828521c12aee5a5873925652a9e553829f050e3d8a553d18f050a3e3a54dc0430145290e2cd879e926724cc52191c3061e4012521c303060a40a2499d13722a20c1c7f448f191e24584182903691e30c1c1818ff288834754807830f227d0f1e1dd814982920e72192d153086e44da123c287048d00f601e883d10ce1d8c192823f28620bdc01393a6864b0dfc22a8991107a219c9b28809007a0c9431483c715821b6c3b187870f3e1a9ca779500878f51141bf8455132220f4433936510121d8c19284410c521fbc42b936f157e53ac3cf94ef15750c9641e88670ec6) (ReplayFast.packedGroup 6 0xbe2b01d22d256a3e5ab00c70d09cd57fe11284c0abfb23ec07f538da71a046aafdc1cb1e3957e636b86df0ea157de3859184abeb14ec3ac55f381320b6a1e3c3c70769522e13a827700ce102a96fc0bb05f115b636c948a872b09041ca92de8ad315a4334856cabe318a431583eaab6b122cada86be99ab01dc7a94c0f981e10141fe8cd4888f071441b8446abdf0734424845aabdb1c343b38782abd71b7c3c14c0f97ce0fec60755e98c5218ac1f455e780b20272af2c6d70dce1fd2af1c4b110c9574eaec95d2abc305cca174cb98d4a0eb465c55df86b635baaeec3611711576e4058868abb31b643738782abaf118c60c45018a02151a9f1c0eb27c5568e176845a997332e4ad155d5a58a4c0aae9c70b0fe951c6a388d0eaba314142d05471a8e24e4aae7c6a50d11573606d93d4ab97122c25e46138d4a184aae4c48b24cd571e11081daab8b1204a8755c39b8a01e45c655c1891e12e2039d45b049e01cc04f55bf891612eaadec0d3269d56ee3418862a8af05cca2b55b9891612e22bfc5450afe150aadbc0db282556d63149402a6c308740b09360ab671c3430a55b189fa54d2ad7c05d014104764c685c1023956b62ce85a109fa17a2ad5c70b226b44ac89a8782a6672124955845aa05f40bc99955a98bd21662817c653205d569ea0b940eab4b05848a855a3a5de184aad0c23b0765567e06c81ecab3b49cc78e559b85c21112accc2550775565e1b1836716bd5656ac384e8ab271cdc39c8b54ab231e5ca4f558f8022004c07b49b58cb2174c4da558d8a9a036c0f492950b01183e34f86510c1d562e3289374ab13253c4d2558782d2076aac2c1cb03c1560e207824f05a5560626485f10c7155fe07f87032a05409e81385fd1fa555f6120823d07d543268fd92030bfa4322abdc5c30b7e16a45df55798bda1a4c45249439286146aabbc5bb0e6e254aabac3bb07661efc1ce5573947628f4015534f8baa4d3aaacc6590ba61af2a9dc69f0ca205b4999547d8d2651f20a2c187028a00aaa2cc23d28b14e4e3279392a4ef19dc93b49538c7e254a4e0c7031381520e3279558a30b1da48c2545b883e54ea1dfc80b077d44be2d9912ea0b3010c82c4bf18d1a2fc2123c6fb048d50162889482a60705eca2d52a38c9e4c0a27dc6552809131626284fa8e231a7c951460b8e22182aab8c71f01fd53be34d94eea9eb05f4a7a513780ce44da0cfc05b033d526e327949aaadf1aa498d556d8cb64e82124c23304911b2e18a86caaad70c544c94c5b8c7a1a3462d556382fa558aab4c69f2ab954be328952ea9db087ca9354998cba53b210cc2192931448e34e912281db083407655678726258a3f0c7e111f9559611583c4aac708549a455618bde1a94aafc68924ef02dc93b555d84464a4a4dcc54d1371556e1dd83b30f7e1fd2aacc7f907fa206aaabc1d110861a9c344420183a20802a32c07928c9555626386a50c1f05b43075553aaa621dc4378adeaaa72b8c43e8b1ea267088489995518dd21bb437886e30db629aa899c6e90db644cca478786aa9f02642f0554d8d5652faaa5c6a903c155261109132aa8b1aac9a0d34103c150ee0e6848b287524ce35289328d33194434c932aaa7b131c26486e30db619642ef853f0a8202643a8513386de13027aac42d0ffe45e2588c2c104b5262e332863891e33d54588898b22660a5c7b6444191e21102364c0770d9141ae06c8fc495e7113c3444ae5901654f22dcc6ab099617c483545ad8b5a169c2dc8ae68b5b2bcc2d68ae49267195c4995543907a132c2f894f38d5645360e38688812f131c26480970cc21502588cf551f124534142918894d71bcc1928a6b10e621fc58894f327c22b7aa79c6f30f7253ca9c7c2c3271d53ce9f0803d0922122c2378cbf15522c3c5608a3902f6550c2d994f31609550e0e28ae8a9e7131c2e585bf13e64cc457e4b11963e2b8c3ff84230f862c44a79862b0cc6197c50e8af10b8a550c9a18a3caa871a344929543158953ce5888925158a108c3ff85f100521324010863927421f1caa08a3d29e655140c69547891e12eaaa2c68d0c7a54fc55589cd11ae4b1493889830c061ad40a685c50b9606d4578809713ed53ce51e8b110d1a249456294f3143a08844fb85cb2a87267c54b54f3844e54fc4fb8aab0b9653caaa0c491041e12eaa9fc6630be21324401953d830218e294ec42d0cc64e82574d29d03d529ae3798ae914d54ab6355906aa30b0c543c3506b908607343444ae9864a2c548358b1b10ea2b6c10e8adb15d2083c51a4ae995b62ba411089ee95d3079c50a8adb124a2af43ff8423098e00642f880290992009c0108103230a54f4527809d06ca2ba432f85410c72063424784b910d24ab454880d909023cca574ca4f15d21d4c39d8f89096a3eac2408a90aa7b1ffc211953d0e9a027c3c2824f24420dac247827d05a554f621188310cbe027c3c2953b849e0dac16e518580f201dc5748a4f0cbe50da835c32527c22c52535c6f3064a2c545358adb10ea4f8458d50698fca198c21493a094d71bcc5358325162a108c01484bb124a123c1ce4a6b8de60c9458a89250de60c9458a8a6b230a1bcc55e8325162a108c013802115220be4a9d8a7306de0dac4f78a4f28b2123c2488aa5146a03dc12f80d920de41a421c906aaa770beca7187e5076a))))) (q (q (q (ReplayFast.packedGroup 6 0x252a06ac0d51105135631384d4832b306c83481730c920652834cdef00f2306a46fc8792d66086c10e88df2a3641a4b9ac87f1745546e0e688df1086546cb59821d0d5221e42dc877b0eea4dbc431878f2e5a5b3c834973390fe387ab90c0db01b2367ab72c47908f635c246fd6b3043a086c43988df10fe2e9246fc87f2dc9160e06d88df0b055b9643996b310f2086c10e97211092073435496e52e6638841f385ef1c4e34544c192c51b1a4c0c1ef8dbeae671ffc42497310f1e5cb2b98c84921d50d5e23d835701b20d1ab97c1612985242648488daae5b219423780db0b6a5b1430d861727aa19c48e2572b856e0dea2c0c4f30b015ca62da92beae4f07347f4572590fe389ab91c87f1c415c8643f970eae3f038cb62571d8e561e7ab8dc80110615c666a282dc99eb2d6403c8cf4872f1d044184395872e0e52b8bc5cb17815c567e5811121155c4e5ae807919f15c463cd879d11a15c3642494290af21c34b6156b390fe5acab78c0e32de15ace43c970d04421aa40e688492852530cb59951b029a5c4c65a877b27121f1c3ba936f1c4a2fc443185b32e22387ab89c8492e1e1ffc875940308de5c44b89887318555c4e0b9864910e63884b848d8cae231aa4a618169039a2124a8d96b328524cc42a9879b27521e7426f96c2ae1f21cc716570d839a1aa435981e7045e2124245891d2b92116c31788090ede1a242a9879eae1721cc5e755d5abaa3452ae8c5532ba15c262d980e30f2e53340f756af8b8a5abab83c5d1026d5c16348868d1cc1566620f9598adf701dcb7d57038b96506ab80c65526695bfe35496fdacaa06524e5c07d13955bee1fc819aadf3008401384c901ee166a95fd38b258a036c0f781ed0c424afab7bc17303dd5bd60b481e2ade71c3c1278786adbf1094b6f566181b25982ad8c5d52b615bc623d81eeaddf12046d756ed8aae02f2a14c5f128515bae5e4944d1b4d5ba60d382daa84b50941d956e78b8a172c5cc56e58b962e92ad0c2412b415b8e26f8578adc3154c2ce56df813649d2b6ec0e317855af62a985cd2d795b6e935874eadb318cc03556d786b603648454db181b626ee4dd86210b0935de6bb93031b615b5606c9464ada70d9403d8f88a7ef4fdc0f1544d838a5132b68c5530b9a5002b67c5530f3a5b0ab66c8051012495aa65c0790235160646d92c512d2260ca658580ad970fc49ca55d5abaa260ab5dc4812d755b260f696c7868a4dfc46d4bfd838a2734a8781ed01b22ff2b62c86310ca1e3c23794cd03da19ac33886b51312160ab61c6f324fa4d62b60c66b0d695afe405848f10d12d8e06d8b62ad7b1aa426e8578ad770d341708344ad73152c9ea56b782da1212a66c8db258a25a44c194cca89b0364a2656b58d4a5ace0b694c2ad6358c42bc4fb39f6645c414291acad5f16cc70556ad839a546a92cd5692d59100e47d925887ef0fdc2018c10ad5b1774aa5868526cd182e025860a9ad311e46b456ab8c4e166ab54c17b08f207bab53c88d0c524d92b52c28b259d5676ac3959cad47090411f8454ad431c3498a569f8bb604eab4ec16d24b95a6e1ef8de2a95752ac0e9538182f6120c9c0539b8e1a1c2c995524f82f6120c927825f2735237e4b588df03d15a462d784f301c65a42b4cc70d0f09350e3c78d429bd317142d98de8ad2f4dbc31c53f78d521a149fb9272ad2b1a140f056938dd61e12b48c4810f2e471298ec4f326395a3e0b9925b03d126de03289b6ad1b076cac381e102da1a142bc877f09d95a2e0b9817b18295a26019824a97772f245d884cf17754d9e9b38578ad0f0d641b38b80ad0b189c94556838bba1e22b40d2c7023536866d080db1701591eb2381ecacff0d5c08d4d6988f635a23e4c7010f9159f603180f6aceb133cb3a84f58b4a13d2b3dc65d0d7959e69c589baaceb5884b3a5677899e59d632086930bfd5996b328688ace71a940b181e2ace320349f5565f81b61534b2f566f906632d2b36c7330afd503e4058493281d59ae35594c2acd312644324c0381b2300ab33c7ef0fba1bca601c0db1805594e47d874ea73f16ec9cf456b8b860314b29856aa5571964955565f83de4a54b2f566590924ccc22d96638ee61572b30c3570231220e06b8882acbf16ac2c0565d8c5e218ab2dc69f044652fab2cc6d50f3d595e32c84fd0ba61502b2ac14d03c5594e08c8961917a2582b28c8b5023534c62798d30ac534ef4b14564f81b222e4a3248a991522272b26c22303b5592e2078498ac9320d4433456b8b8603142b55647a58e0462b22cf690d75590ea0b88628c3b1ac430e56419016218a30ec54d01b616acac681e90c3a58fe45288d6ac7b175ca5552ab8ba61aea0ded2ab037958ee04c92aeac731534abc443d9302014c21e436386b20d8c664563787761c2caad563581b607a494a949eac67202443556318d0a078ab17c89111e958b62d480e32b2158ae2d480e303e24a54ac8562990b21f6c9295627a4be4b7cb12c1cb0d11588e04c8546ac4325a44b8561f82761644099561d84fa140c39585a0ac371b6c3718750abd71b54af556198db61b8c3a75617a9121d3a136c2d304da0b72b0ac07b0b7a1cf44a956138dba1b943a85611862a167ab07c05901ed58365f3807b1665582e20f83712bfd582620f836b098134fe0268d3eac0f133c88f56058ed2) (q (ReplayFast.packedGroup 6 0xbca71dc1c7041a3c720aac79302a938069c592c516c537fe2e494648b8f171ca654df18b824aa498143fb8ff20fec9c04deb901621aa3f3c3df10160be43b8886289c716d4b9484e313061f9a6d8c21124a1366e42488629b27112492f4d7982065b9c2e48e0c9aef346c4368d252a52223441e869d078a1b0ca4d86290d82347c68c88630b46175c39b84cf0f1e347427a84f327711dce3b982f497fb50941db4a97a53a3d5443288690f7e1c14a9643e983160fa20f6c1c508ea07b2546c8731b1926ee4398dbe91cb1d1c3a0933a8fcf07bc0f6861b2d8116069c592c51b61138e46d94cd12d2185c2c244df81b64b149c592bf08de21a43c789ba832b040c46f86b303ce1aa40c78173045e06543ff84df107a32fc4c8885921d611bc25984b50fc61e3c3b1972d09c61e743f385cb0b011f9e2a9926b0b9a5be44688605803e009407b4581831e1acc0f38103045e065426f883d21d6237c0b987ff197e264423784b3096a1aa442c87e30ec61e3cb9684e30f3a126c3c08a210faa1dec2c088db258a22e49bf89831a2a181406c834d2d76046c03c8dea8c0b2a345354581831e065435981e7020608bc26f8cbf132211bc32493c317fa19ac47286b489c7040c35981e701fa1e7c38f88310cbe179c2e584e3258a260c68a96d71b35138e0f78bfd01b235e226fc18f0d66079c081822f032a1ffc0b985810aa6138c93596d10b9a5af432f80d30f3a5be426f886508de123c25981ef10622364962874d1f2a260c2e58649273a34543488d0b2df6374a26fc67f014e03dc012956f09be4cea271c5cb03ce040c359818f045e06542c087ff0aa605cc3548605038a1f9c237848f0966543c57488db258a22e44c1939d0d222a5c431867f0d0e35dc6f8865509c620c46c987230b42195441894891fd201846604d778c22369a54bc6050fce11bca8792c513064e7434888db26fe22e446c8f9502e6071457486b303ce040c0c7822f032a160424d86a90f1e1e6c3ce8a970db2138c3bf8d7714422b0e06c96ba952f1e743cd8a972daa2bc45778e3b20d21bca54bca9720d2369a3f3c60502061acc0c781950b021ffc354886510d22114423879d0fce4e7468a86911586236c45c8d771b26138c6f8d6d51c75364e42388452daa2bbc5354d77952e138c6d34ac3ab8a5bac2718a968fcf06543ff88650c0a05cc4c192c52b8a1aa434386490fce01e44398d928fcf261c7ca96fc89c71f9c271460583ce040c359818f045e05cc32488df0d521814237848f15861ad44c18987258a3e549e18d77037e01e4b7e4ac382e619ac34881eb1afe37c4549d64f11b523960b9864911be260c4c392c51f2a4f0c6bb81bf00f25bfa302c1e702061acc0c7822f032a16043ff88df0d5221944348687108a211c3ce86050d221a345618ac51c02239499d84e38caa138a0cac5cb031e50cc41e86b303ce040c11786a9007a1dec3ba92d70aa64694431878f0f0211bc24d817311be21e40ca926b2d7a034c51081ef11b64b149bf89831a2a37fcb5d8da4832b063c96b9433107a1acc0f38103045e1aa401e877b0eea154c8d288630f3a11bc42c8879032a543c46d88b90fba29ac54996d515d506560c792d7286620f435981e7020608bc354803d0ef61dd42a991a510c61e7442c88df10f22b0455f81950de61a343ed8dfea34b18a431b862f0c663ed4430885d234a168296bc18f286620f435981e7020608bc3c0803d08de05cc46f88792e4207bc46d937f25ae218c3c7972d1ab237ecb5d8d9ea5af21e4a1986b30eea1dec404880525ae2c0c53552d7831e2014404887928661acc0f38103045e05cc01e846f0eea1dec3249709152629aa93bc5a92b210c9636d83249ce71a1493b49c18cbe270272ac5712bd937f631f947c9b9f1dcc96f471987b61124739871905f11436326850c94c7193453145218b921482287c5af0a1d35b635593ee928316c44a04d098c7e4f72540c80b2855273e32189ce864b1b8c1924605a73a263445e817311be34243028a810de62ac6381942295032ac4b6a8a808c0b0fc421586050d92337a684cab32daa2a0a2c0d4330ffe079c3598103045e19240b98d6d11b24b147ca89830b02197c6fe8e55091e12cc418874d1a121a442e5939c9a133424b7d8dce9cab197c3ff886910ca211c3cf8741084620c26fec65f258a260c3ff80db0b6a5334b6286b50f1e2114423869110d212cc41887470e821e5c54b45819ada4b144c194330c9216042e586b51a2a1a443088e548b034b144c180db0b6a1604a6686b50d221e5c6c94d6da8661ffc0f386b3020608bc0b988df1bfa0714a2689cd2a1e07a423780db10d221944238d6d0f3e105c38f872b25ae20c2b3cd6990af137f62e5967910e637f2b3cc17301b607a40f7866b08de4e7443489830f1e59e2a19c64902e621e4a1981c52e025accb5e926b2e0a034c0f496b7a58a260c2e586b4ad675c04a19810310f25accb5b85b52e2d5ade9628983273a5adcb8256b382e65acab80d43310f2172cb8088db258a22e44c1939d0d223904b6a8dacae035134b65c8731b595ace0e2972103d150ce46f86ad90f221cc703419582e6237c35488791bde1ab44c18987258a3e540ca814d286603646be551b8a061682834c6550c921f5c3fe9701105a0534b6545818b8e036c2c04883a7d2) (ReplayFast.packedGroup 6 0x12f2b19c225078957f63159746abcb1a1433d85db09c215e2ad1c6a9297d5676120823d07c92c760e88849092a116a1c3c00b000a0f041c386cf04d5263e38e875d066a5baa366c99725d22c74366898eab370b343a95527a3ae467c19990a4aa27544c89882931f65544e121829f1f655316a6290b0a15f42dc85785171e75531679b8517215547868f085171ef151de28b916c9fe300d47f8546784ee53fcb1945878e061e0a07ac8db12d2236435884f301c603d42c3541986a64b7a9e5c8792e1d24be49787690d8a0bda9b5c0710fca108c55894669e8f11e423a8db4819f3f9c0674d7797460d6c6c54d2186b63632639cfdb020a3d1a634c6e70739319e6908c6918e611cc6334c6988e211dc6344d6b838e28a451392729ad305fc4e14d2188ea35a2466c6d511993476af290989a371bfcb444d199aea31ac23f8d6a8a6726ac2998498935706040be849892a3254469041bd839a11440de4951935625446928c5990ea01c24a8c9511a462fbe3f2930696c31934a3f49ab92a24934691495192a2089468f4951aa4e2fbc68d895d0d363464326948f0d7e1b045b0865b0b46173c03c8d231a3a1cdc27993a512a24b149c589ab18b2086468fc87b00e1346e68d952717de3cfc6918d7716c2170c9b58d250d3a0f144438d1f1a321cdc03c8953029a49729b5cf3f10da348a9a2c3df0ee25384431525b8e42522429284ed0caa1d621e1c7530ea2200c1e151c580ee190c92d950ea0d321b46d54d17802a0e72684c29b051e44b2616c71f0ec629aa0a4c48b197e0522607c0412832135a5e4c83d2bf92f1e34381e0978b3d647ba83051e312ef61b5945b05aa0174a624bb58056074cad14bab891e202c31c8b9f8cfe21925c8c5bd170f133c6844b7b89e616c406d91c496d3084c9e54b598de61d4493e87d907264fd20d9c1fb2a25068e0d981a30c712d0e0d6804305960484af34b33907a1aac0e38211111a1894314862b10c6557c29949e9841a03b4ace4203966627a45cf848b13d22e7c01e8bbd179105160e8820320d205a40a281e1016a52f2599cb33178a1a7c5bd89e9173e2ccc5e2822513d22e7c5998bc516d22e1c9108b5904322d0c5c88481189e1afc7d888870d821894314862b178e2eac61680a52e761cf47d54b8796662f144f48b9f04322d0c5c88c4f038a2da42478b87176a3ec4b048bc716b2303c3fc924e976b27a45cf8b33044a2f125b4cb33178a27a45cf8f9b16d2345c5da4b69977a2da45e44d1796662f143148bbd1792157c983936b0da52ef65de886d178d2ef65998bc513d249345cf4b3390e621e45e493e1178d08561078d17299d06de248821502fa53d410393450c5206da4f5c83708c6566a4f4c9e910fe2f124f4d74b10f62f1c89185a30cb65acc5a1947708ea53b4599950f11b626a40b98b69176a07144f589e9107a1ffc875878f16f60d64b1593c72e222ef2ba6c427049e351416a5477972251dcba5c875179151deb598b4307be2e1c0bd884313d627a443d8bc7224643ac3ff85a316f632d45b4870b0faa2ed4a0b947717793d467a886f2ad675d245e3974b0422071c34f8b69111a1894314862b2d6614caba5c87117915d1e34f97468313125c0c457498d3e196cba3c2110d7d5d162f98638ae8717cca0b52b782fa058421492b6831306246d856cd90b220ac416872127795b1e0ba83fd032d2da63c08b6916f65d145c882e12d9a5384b638b9f06965d0c5e3837910fe2f1489188fd0b9e08445de80fd1686038c83b5745ae8651045e35743ad8e21ec5cf56c796f65b343c789eb13d25b14a189445197e00f43bd8b4317222e1c237878116d20b841a787dd282e2ef407196c713015b364f489eb2d9a1b4a8a6c83d0d561b4c433862f1016453424c4a6f94de21aa9c4c69d27115d0632d87ff105158363ff886899eb1c949844c2d985a33d403e8077175530b6b068c2cae7f1c1c276573d80d209e2b9dc5270eb15ce636f8752ae6f2b6c58d887116295306a6097371b5221c46c4573790ee21bc6c554c19b5a36ac43e8d8c84975304125572d8036004c0505717a1fa0a0487357018036004c04e56ff904e14dc3ac54cb806a532c04048a38782228ab7ec28304955bae134800505cd51fe1fa947eadaf05ec0f753638c9a4d8a047c13b027207840ed808f010e051ab41c68f0b824e7292cd68324b15b16248803cad83083429956bd838e0822627c22b189d5aee7a387af1ea5064e0c98dfca31f086c8c756b3907a557c4314153827e054ab4cd64f0afe17a2b32c4ff0a89593e32f865b0bd157b62ac85a0ab8b5334677887b1a195646af580fea99b21e4a66550590e632c2a66c8731a21532ea828248a93721b4657547d996221cc656546590da375aa19c0b505f150ae16e82d500ba09f2451c9971226495436783868377228c26b41b7837606dc02c8043028d3c2e77a88151e1526060e2817b08fe07c24a2c223078923be028802f020a020237cc6f91302135c4a288eea84b04447a654239092599230dc61b0c42147a9bec20f2845195e32b937ca847071c352816d03bd4fbe69088791a454f760e394288c4701ec31153b9881a12ea536c48f1016195453652df84be0d1a96bc69f0d7514162cc859d0a0a03da94ec6631059494605580caa34b017415780a2a0d3071c10247718ee2))) (q (ReplayFast.packedGroup 6 0x29cc53886290c6e18bc319880b10122014695847f10f601c401e93ef10c21f446ae925717ee5112113c22721bd2fde630817b1aa258ac6ab86930c8229cc53887c72cce215c97b87670b32168406980b303e2235c46c927112fe247c30185ff2cee0fec0a684cd1a922d2cb6f85d517ee583cb3694829a4713ec6b2943100e221eca208d6289f7213ca29887309f524fe0108029031a560227dc7ff127e213c1a884fb0f1a348c5b58f2f2ee201c451089089e5f0d4427d93a10cbe35243ff878d270e20ac49f8bf712a2213c5a5807d2ee201c45108925292e34d463084811e5e0fe4aa38d2a9e5f2d2c1a88f2f0e4a09dc13c848f00ba3e4a797c95106a23cbc12f8d2b091e0fb2797d19710a24642691c84f12a224fc5fb835109f620ac9d0865f1a923cbc08187ff0f1a5dc41bb80711442249425f8d231a693cbe5398a710e9210c4bb88d2328e601c227dc84f12a224fc5fb84fb16d65dc40388a7314e21ffc1a8835b1e5e352432f8c5f106221943a0874d091e2d2c13b83771a56097c1fc917e9e5f213c4a8893f17ee13ec5b58f2f2ee201c44928d3514e629c43ff8d2310ca211c7cc8d570f3a4a0a7ccc5c912a21e3c27980dd0b0a25ac45e8dfe9ee701e427980dd0b62046c9d185849e5f13ec5b5893f17ee25445398a710ffe213c1a8960d21d6366c69a8c5f1a92348e237977100e217242488c61038a5b5496393c298bf1ffc32f88e5106131667cc8f7306763cba484c371098113ee27d86df109e426227dc95114e629c43ff884f09f62d2c3f487d926765dc4875886500e20d543c7941708de124424789251aae31846958d3501c6097c484898089f7213cbb58371093624fc3ff8351098213ec5104a778c7e180a49fc84f2ee2569403844779a123d9a218c7ff2c1a517c432442980fa24fa1a8d607086229dc1f897790cb6348c211842918b25d1c32d974f16960dd463286b312a201c4697847704be2fec1a887ff230612646cd878f0cb64f2426885a32ece2dbc6ad80772ca13166218842318b12cf65b38b3d01ba317abbfd181210a0ccc8da574fa9fe5d3ca455779ac0e10c4211976baee201c2bb4c7290b2e1e7ab44c1c51389581e9f08430a9af0f54a7f5447809613a2691c41308612d960ba96fa8863348c2188a7716962d9439c8d62a1c74e04a2393029a4721e4bb48d2d29ae2d94b448a771696507c3d7803d040e348c25890e2a9af10c4bb54b6588622d94bb548b1924222c44c04b658862514cbb4843116ca29dc5a5803d09624fbc5e4820714a52d96a6b8d2c840f09dca7f88090da5081610382050c6e1a1ca494431aed229dc5b2849b29da10c25b2d68914ee2d2c03894ed0d3e3e6c44386c12efe5bfc55d9607291e0294bbc8b652f0b21b45fd577997f22d965b28f52ac0f0f146af869f110e5e0c55d86c129da2d2caca960710da2fe46a9807d2ef1357e6af886d1ac15e0e6a5886d1a99581eb038d54af0334b44368d2eaeff5a24bbed3072ef70ebc0ed57798b46254cbb7c14d03b55db62678faead135a24bb6822500e15db6b44976914ee126c10f8430ad135a24bb7976d2ed65dde259803caedf5dbc038821d17f221bc5fb576d97f65db410e8070aeeb1704a0d5689ad12063c53b9769086212cc01e941ead13063c53b9769086212dc2598b4b07e25a24110820f1ac634ac5b58c610c9e05d43fc96fb27de232448d938097231a4c5c85769881a347cbb4841117f15da6bbb8a77081a01c45a583f10f72357c321977918c605ccbba8d3708ea4c3c8e288d916da3e540cd807d1a9655a4bb457758d565dd465a5779a7b25ddab28c0db0b025942bbbca7b081a01c2b47c8cb03314f9e03b81c52d1d29ee43a887b1acd29de2138a77083e347a53bca77083e01c443a8d6694ef107c038887b27ce4d9441e88670ec6202453b8a7b2cce252abb8c87510fe35929f3c41f084e5dc4207807110f64f9abbac3af29854e3603c938d26c54f9e34f807110ea359c98383af29861264599821127cd5dce9d1811aaee3109cbb5d76b00e15dbe43b88711ac55db66b2887d1acd5d9e0ba85d30bae35345b7936311924b1498197668d6b1a3c35a576b90f65da643f8d62aecf5d1c63253578ec64262451c13f114539de029871b052609aa134ce7704d1069602d81a50139346e15b93568d9f1bfc28b829f1a36239c475930b12f61f34367873e9623011458857658c6620a286ad76521aa0c3c8795765860e0c1486d57638756076a87bd0f7060e444a885d761221620648925761902a204c883575f860243cabaecfdf05fe3f62badc2fb0b3d5d66373878aaeaf142c04f5755844623f2b9dc65f1006106ca1b48b7ae7637f20c1c1830c71186e2e48d1301b222d445b92c512aa186c0f752999006198c989929910595d4e3ff93a122421f5441887631a895d4627985b10b095d3e33f90ea9d6b3b5c76a83c11d695d2e41f93ccae7725b49c584f4ae231ffca0156618ffe501a109c6a30d1108060be82130401195e3f58656ab3f22249639660a55351342e092a8977b093c5de488988f6567a257c4af11124c3a976c6ab039a4bb2b87c07926c612b408d52b784164adaa10c7e512962ac4a10882aadd71aaca5a476d82da4b422aec76d0ab95ace0b983ff2389590e211865f0ffe4e8441887e90fb22394b215689844a) (q (ReplayFast.packedGroup 6 0x1dc03d8c00846b08d438e889494ff3d64145912c94fb0b4ca3a82dc94f72a4c9814403907a100a53ac7dd2e95299611293b894b7123c405841718be21924a8c20d2a95250634f95b49213133c96c466f81e25b021a8c0790c9605cc53288190d8503d64a0888b0cde50ba04ac64d26a1000e52d8003012a29ec03840958006296c07a809506a22db4116948f0b3d0d4652d809501ea08646318a7f09360d4434d8c4f14ea2fe42e78d590d8623546a546c381b605cc2e48d3126c50d46001859e844f18a47cd409581ea1acc4a88095036b19647cd4095800603d410c8a7d012a2d9c06c8a7f14b65e0c0da978502e64d8c46788b91bfd06d652d80032f0603d453f83510456313cab2869b1abe2cf42678b6a812b000c52d80f506a208b4a4786c3078a2cf4bc18d5f099e2424bc2865d189e19e40da875911f60dc404a8227226e4ac20dac35101ea08b4a4786c3078a06d462786790cba29fc52d922d15760dc404a8227226e0b6a0dad447256a06d2484ca5b000603d411686c32f060f146af948f167a133c53f835112122d2c3ac8abb00fa580a484c0f5045a0d444844b6ba20650442738707221529fe07a822514fd2d9e4368b6e94ff03d410c800314b61acc5b38c6316d618a432c865d123a5e0c5fc8d37038a29fc4a88481036e1c445b641b782e603640db81f094ff296c5b380f516d619745fc80030cb25e0c10c8c6314fe0d2435983511ab216bc5c88d2d07f22d2c1b88b6d12a201e43cb9650972318ac3148cbd091e576c1f688472e392dae7cd80f496cf000c52d835116ce551cbc04b6781ea000c1fe94ed2f092cf64368d54952f18a44314a7f81ea08941a884c094fb21b46324a798ec659644d14a7581ea17ec51086c08703193403c8a64800703d4359838100e2254410c9431107a1a744278a5b06a23e6c11294452bfe18a432c86c1069255ac36985a30ec61c2c3c789a30bba173c07e83770f3e076c13f88fb0e560ea41d882d900da000c53a952708da24c49528b3d1f9a45f48324a75903229e45b696511ab1000e07e8a7514f22d9c83c9091212a000c82e4a7998c61cdc62e4a75a32a427419991cc870320f407a869d070213441118629291e4db4369438181ea0e0430bc2112dd50e0652d887b16da318c1c08a7d1a950e0652d8a7f1ab2036c07a94ed17f205cc53a8a79107a23546a9854d0b560d9c9ea862f0fee202c6b68d2d1e8e34dc1fa96a9257e597c0e288d91192185c27c96472c56160c48f96fb018603041e583c923d20e04b174a7f81ea1a7452d8a7d2556352a53ec36714b603d4a768bf90d66172453e8d37261e236c45c96d512a129f652d80f529da2fe40b986b307be34b41fa938d01b22542539c23d04760b5252dca5b14e603d41a887e52ad929ce03880f50cb65d1c539887518c929ce1a880f52ada196c3ff88310e661f1c03894ed2792134453e94ef0ba629cc43a8bfb16de353403c8b910fd6358253ec0f529da196c26893c90b460d443ff883110ea2fec5b78d5b02e60d9c06d84df116a232408d970f00ee50d46a64a7783f603f2539c8751aa9250e31f84cf0b4a13cc4a14a6180f22e4252fc5fb0d321c1c297875294b7493407a48858d2a29da2b6d0ed053a434a14ac29523e6464c140915a852b0a548a5828922610a561418295230d13ee11084c0897f4e3c1da448d907e4c842b641b7a58e37fa07ac0f510f206dc24680712d8a12fc9b58c62897f03d443c81b7091a01c427d84bf27c24fba27dccbf27c234b225fc48d14e606dc03880f510f25114385817b007a11bca18863d2e1212fc5308a5f1a6e34cc89087d5282d12fea2287c702f600f4237868d0c7a07144e68ae911ae16fc2e592710bfe13349f08d591aa64cc45b6448d90fe03d2102c20d093106de07a8a7309f65dac53e8a7f06a2507c3ff81b716de08146328491042e525c52d4205840a507c53e8a7f0b6617146ad96431a990816a0f89251a721ffc53e8a7f0d1a17dc1a88d1513064b144e68d2f091e21943438d25091a2a5c44241b7a83e249469c868d0bee172c0db8c651a2a260c962944d1a4906de3ff849b14fa29fc1a88491036e524c5fd8a2118be4e7410284bf1a9a26340698349117a171a246c49b17f628844cf848d18c929ce27d8a731ac22dac3088d6696d721e407a4a7381ea4f84a2287f1283929c63478df081eb13ec6b280f527c2358a07ac4fb1aca03d4b628d1e94bb52444b34149ac5616a4310941281eb13ec6b293e109f6359441e8bf710ca11bc4318d6318c20d4443d8071197e4fbc6958f2f01ea35440a48b4b29fe2f2452e40f589f6359441e887b00e21f446ae8641197e34ac3fc817b0f1e348c69a81c514e629c41a886a70ef621643b187dd2cce505c616872b1aae038c0f888d911b603d448f937f135235241fd8b4b1f262dac1ad85b70f6a0d1440c83c9087242527c9c3712be53cbe6b184fb1aca20f443d80710fa235743208cbf1a561fe4630817b27de2fdc432846f10c61e3c6918d35038a29cc538835101a64d4c0f888d9123e0fec5a581491aa21a9c3bd88590fba505c6168d5701fa03d41b895f31a91052627d8d65197e34ac0bd883d10ca11bc4318d231a6a07145398a7106a2157cb158d570f3a1e6cb3389a30ada56640a4912897ef358c6918d3518c2071427d8d65107a) (ReplayFast.packedGroup 6 0x191427a938b128108a639d93a482fb1a6c2bc409782fa161456082291472025c10695a28453025c2c28ac12b46025c0be85851582088c46f8b148403212426585f1039a50b204bc58102fa16145608097162a08045b48a38840305f4114850d0b0a2b0454a82010dd2009c371802103ce04043cf8b00812f1614560817d0b022bf4263809716d224cc5878d1513064e2c2da420181a6038c1008a388b032bf42c28ac102fa596c58a858104421a2a2c0ca190b0a2b042c0868b8b72554a2c0c50d0c921ad44c1938b0b4e161456085810b6b28e4286962d15291606244934b295a034c2c0878f266d05f60be8585158216b642489e682fb27cc286817d01ba2a520bec027004203ec0be45818b722c7c348939d13064e2c2d6417d8b0228e44f9817d14322c5428685b50b0a2b042dc8b1f0d224e744c1938b0d161e3c2d6d49f15fa1aa442485ac8d170744424849514dd16060be850d0b0a2b0458a89f3143207342da884928521a2c9ce89830b025ca43c7940f1552120c54a417d93e61614560850d098e05f451c80db29da2c542da8933161e34544c192c50b02204c55496a92b4a2b7a409c78f281d05f62c28ac102fa07440138021092a28022c2c585102625145788b092d8a28e2584c58510262bc44a2850d0d562c1458a82252932221c50c8aed02e6292c54a4b058dd21bb437886e30db61acc5354af1aaa253b44a28225102616142868019004e008450c8af112ba2bb410c8a39291e27cc04f80f900f2036c7924af18dd21b6c3c14a49845a0f1250ec22d291d27e63e58b0a93cb05cc8e248139a3e2514112869f110e27e458288131032279420f87370e7229224f2c1e70a1a131c00c8027004244cc88180f9013e413c7a580db0a2e2792409c945160a16144fc82250d3e221cb0c881303ce14340138021224a5dec89980f920aa036c07189dc90271a7c1128887003200843e388132ec2107c0518f53268221b450e8af100fa295a582d5a51289287e4378a3c83cb083c0f249f9928a2c1410c89f910da28f24fcc585128a2c14112869f0a1a00640138021293227e44438a2b2c321cdc50f960b13aa03e404f80791e7203745114a1f844a1a7c4438a2b0e6e52644fc80190042287c051840500fa5df47cb4b05960a21e451a4b05928a4d0c31b8491299221a2580c79720ad2bfe34f888695cf19845724ab78bce4d9a4a2c9450b0a10cc26586e90dc61e7c8a68875153f21ec58f461382da184a545c64f080a4f9a517c07d1f5d283e03e8f52928b283c4f18585098e1ba437686f10dc61b6c5178a6b2a7a58645648223128a523ca9c911e94970714b484a2f941e278c2c28adf0dd21cdc564953d0649283e2c28adf0a1a283ca768a07145e132c34e85f1107a1a240df85b7003200846b580db02e60d440f48ac911b2236c46a897f12d22b442a6949f260e4f543d087c71016520c54f4a2f945e2b7a518c6512aa928be4368ae2941f161468f8ade941707140b9958c9413197c2159436940303ec10449d3838a57824a0c9830d6916162c29550906b131c00c8029004e008451891272ae51616a7689410b0a4934ba48a288b0b2504286858513a6448c2d1924d140e20d4baa89e2906b131c8938ad70d2605cc2a681c50c3a160c41a878f21d5274e9268ae3038a281c41b86970c3a1fec4f1461d82e618722c2c1c51282143450080db13a6493450381730b6e50bc46d8969117223542c24a0193a6196c34d924d156e278a4e9d24d15a1161656484f300f216143d4811a928314342638a2f1516292c23a81c52aa2196c43a8ae71542287450091272246200c4a08a0f0b4605c44ce88d709a2274c06d8aff1412282a57fc1c50d5e15349fd9578941323545048b7b0f1e4482573ca8b2aa253b41de865b15ab1ffc49f4ab78bba1aea550d4ed2aa12a2e43f8a2f256e5d2450a4a6590ea2872525c87f146a28bca7689f8945f28bcba49550941b1ffc5068c64945f21d437486ed0de21b8c36d8a2f14d51ad62d386b4945f292c98788db117223647ca850d031e196c9e484d10b464f844fb87ff01b628bc49f8af12e76295cacb946c94974f8451e4a2f82e6036cb874a0d932207e447e49e78d3e0734a144941900631923aac8430b5914362868ad50eaa21ec58247558a1a2b549f08875161116b60e894288a1b14342d69431161116b62d68b050eaa21bc58047558a1a1cf611289408a1b279c58485ad160a21bc580850d043228ba286c9e7161216b458284c70c1e2bfc3e586ed0db61fd434f822514ca2a840bd86b10ff200a41ce80190dc60084a768a0d110e0ff4573850d029a2ff420f8a4b0eaa028c39e807d1f75279e2d68b0514ca2a843fc8ab71a462c04a4c869d141a0ff40ba8219007a28bc545846f038a543c927822511b2292c4438f952c162b9c9b189e69a471acc2d68b051a3f1ba41924a6594ca32fc5844a6594ca2c042d6886f160929962478a6498cb196cac045ad8b5a4f845844c63892212ea2d6d24d10e62c0204bc5a3012e16b2630c67f0c7131763b492c0980341fc40c9078870305cc1c04bfb8d3a1aea5fcd2f726592fde25c84c1023e2e460fd960e96df167c3b187850daa1c345b6d3310f3d2dae87b8fe296cf18fcb478dfc967b041c7874abb875a20a2549cf451e9210e47a64895912a2f8403c8cc6912b)))) (q (q (ReplayFast.packedGroup 6 0x93c3128f690b2a217c95386892c1e59f40e6964b05b12b6eac781b915e6583a56ace11099e389a562c01d004603da382c4b5024a06cc0fd8ac515b61c1424c8ad50d06590256ac7030932075c0ec8161045e3da456a867f2c812b56a778ad48e0b2b6c56281d703662124382845d07522bc42a98559196a161a578c84903ae0764578470583f6049405a80f700c2019425a837905de112442496ad03662b140ec81d728522b6c1bd8af90cfa217411781ab2d2e0b34382485d80c201947b4885c95f32124578c6890c5e366a56dcac503ae076425a8125036607ec2ca885f0d12189456d9486958b12d4092837b059a0b3c0fd8ac50c4a19d4318867f037208bc57c8af109312be60fd84b5024a2b14312837b059a0b3c31881b9045e18bc33a8adb1b352b1657c8ac5096a04941bd82cd059e07ec11790bf03661d243a693ff1a82481407b89ab1fd202dc2f4966b22561662562c1fb096a049457c822f06f60b341678ac50e9649d431b89ab2e4e59aca994ac5958a2be494f8125096a5c9c2f481fb045e0dec16682cf217e06cc2cc867729852b1625a812506f60b3416781fb15f208bc85f81b3253e2b1433b86a92b512b1694f81fb024a563c25a8af9275a06cc5798ac51fd217a4add850495f306cc57c865b0cb24a7c7b44b018d3e530a57cc1fb024a563c34f8af301ee018403284b5036618e49d681cd10bb21742c586ba95e7006c012802725a92bc6b208adba5a61aea56ac689107a4bea562c4b503f61a1c0e68ab9ac821262554c50b28292a6601982448e0b1c14a9b4a9590be1a22547c69b0d3a44aa4d7c75d066a26ba544c75d066a02b44d7d2cf135e0b9a228c45115e52a1e017811301012a1615a92b29447409c80f4a0d9b420364b6e49ffa82e44824eec0972aa22774544817d8b9e131c265817c93bb277454c8aa92aa2277454c8875249a2a124eec9dd2aa2025c263869d107a50a40df89ff0ffe4484891865b141a449c4c88c650f1e168c2eb85d314462a3c2378171150e1a4c31f81eb099e235c46d9271135217fc3e3956d278e5ddc54e49ffaaa2277437186db152a2ae45478ac517f61964543874f0b7627fa562c9dd152a2ae45479551012e1b8c36d85a30ba62a1c3a789ff8e6e133c4ff4ab9aaa21a7441e9429098e2ace0eb952e93ff5544263924510f61ae47cd8a8493bb554404b84c70032008455988fd0d3a2234a948a952ab2194420186c113fe2a1c54785d70e6e133c4ee809f156b01e47d74ab395322aa479f9550955f1cdc7a94aa990da2a5254eca9d150a0d6c4f14a9d86b20d9c4ee4a9198ce346237cc0350df1169e02085a6950700bca6a42e585fe0b92537c64f2d8d292605a8b9092871a4c4a14a478d1e5dd2514c80b2689138e06d84e290271a6c40946b5804e1ad2512c3172595287e3b1932c94070884ac34a0180da3fc24fcc0452349279e15d95108d17132c34549df8cfa39ca05dc0bb2cc51dce05d877293131e6cb67407386d601ca4a2c76f2c4d2506354968c8ad70d842b5450f8c7e143a499d43d2d7d204e11192588eab075499946b5804a50e2345d6f9012d199e0b68cb88c8b200439291788b5b1aa435293148b4f1c049f682488b0b16142d3914b051a45c22d3c287050248322c2d1ad230e0a64898450d8a1a161493082a305423db22c2c50d1eca45fc15291948a1b14342c2828b051a3e5a2c2c50d1efe0a4c8fa450d85120a441478f888a13534459a85c3186d0d46285850885cb0c8c3ae843905c90c963338637266d08ae24480f1295908264fc8b1a8403093c69d4097aaa216b404b41d18c521b4a04bc0970b0a074443d8aae83a307440f38097101e16142868027004208240a6822b1566586432585af0e6e554419280f913be036c6a3820120a90c96559864b045a2924a478ab90a1e2ad2115c0970dd206d41924209812e1ba4192858503a2025c407850d098e0064a978ab90d3e53b47cd8225140619643608ab32c32168c39b911f06a2133c4ef9259156908061158a0283a3025c2c285a703a22af4100869f27ba1914557883d04111916100858503a2169c10c8abc8b4f08042d385b5841e4d722d3c5a703a216e404b880f2e6d169e10095fd040212546d8420990e22b120e8c201012e203c2c2850d098e132c2f884c9004e008443e8645155e554c0e8955710861d5424a940710ce2b4435186290c6e1e3c2d38667041203ec08f85b5024e1502322c09710de161432296c51589191624481d1004e00849ae9407042e18dc5004201812e080451a8585144a287c51a943110fa28a2100c585144a08042dc8a3c840308045148871012d08062c2873d1449025e3228585012e1a2c5124097840216b435a8097040216149268aae8d6b080404b85850a1a1ad4409953f1406196c49984d113bd24ce40180db0b6e0d9c26f88b5023601dc03c8a472e762aca409c3df0d6b08042c286b50b5a2a7235ac6b50b0a1a2c54146b580421b8c13e80270c8a040423c849b012e080432d85850a1a1bb401480e30d160e7424c909320e20f0412f9097148e10bc56a468b8b5a08063228b05012e16142868abd0d16124c5488a35154a05ec4928adb04022be4b7888db12d258b2345cb050b0a2af4b8880968c8b2c1404b85850c8a5d2455e4645acc2025a2dacac915ae13d44c48d148b03) (q (ReplayFast.packedGroup 6 0x14a838af2800b00140dc8ec51cd219fc31786b6818f21742328ecd1cd21064748810d00a206e4762800505f619fc31780c71d961454a6586b7850a3acc4f38864818f06e47628005018e3b04166875910463b4c37f84191d2239a401987071a36566c759871f050a092c7684419818e3b045108005018e3b0435b81b908323b1235bc0c711663b02232c0c71d8206e47628705000a031c76081b91d8a0b341bd80c708ca3b0220cc2cd06f500167348ecf000a146458d8ecc800b3b3c20c8ecd000a1e847684419883239a40898e80800b3b3c7348033053e2bcc47488a1000a3a444778e80800b3b3c20c8103000a18b431285912942179c2b98544883339a4019829f15e623a445088af018e3b04002885d05f606e476284191d9a1e8476886b7010201440298e911d660acc8c646b78a163a0435b855f019602ac748812928c51ade28584650bd1106628c808100a2014c7488eb3056646343d18ed0818f031c76684190f563b4220cc0c71d9a10643d88ece883339a40638ecd022e00cc14b8af311d222842f7871f0d9e08f400b8eb300a6020428585152e7e3b2a063ce6900660a5c57988e3121e239c98584190a162c6c76786b70e3e031c748810b0f6e3acc11e86ce8f6f217417d832706d23b3c38f81b91d8a4abc367880f1046090443a8ed329523b0a063c4190d6e142c0028591018e179a35bce6908322c6c767850b00660a5c57988e1132e06e47628b1f1da110667348033052e2bcc47488a1071e3a4474081110102014c75990610f523b42002ce6908321edc35b8ecf16360012063c1271d45001620c8e6900663b0414b8af311d22284457885d05f63a040888081000a031a35bcec100660a5c57988e9114223844cb81b91d8a2da41c78e910d6e3b445848eb3057633d235bc29700662bcc47488a1071e3a440dc8ec516f63acc02986b701012dee15d918c96d3142c76081b91d8a2da4768871f25ea109c9574b6980660a5c57988e1132e06e47628b1f96123acc15d872525e92c2619496a48f6f19d431286ba883339a40dc8ec516121edc13f82cd05663b3c759805300662bcc47488a10cfe18bc33a86250d763a0458d80810832219258dc5ef0a16145c76585732c012c2633a8625096e1afa3dbc7b706f52bce42e82fb04892a0e38f86ce8f6f19d431287b694430494751485d90ba3b1a37cc5170df122ce0dc8ec50cfe18bcaf1485d80060c3c74047b78d7e04c435d4705896e3a8a367c5f30be21c0ca1f46b782223a020dcc1b90b1f3b0476383090486109618d800283733b1c0dc8eb3047a17cc2f884251da21cac5428e690ec61bcc381870b0e1a3b3c7698ecb102e2144367457d8ec61e7a232c1311d4510963c783e38cfe59721c7c051021602021c3c51719f106e61c782830bde0f8c47488a103721c0437f86fb1d963b4c76790d11d0239a401c80530832020403f850b0322182c75041b99d020f8c473892705063b1c2be8ed303720ef42548815081106e62128283071e0f8c47488e1132e244c47381b91d96010476382430bea17cc457830f070e3b0c1ce84330f6e11922bec24305060e3c1f188e1132e244c47488af03723b2c02084251d8e0c3c1c3857d1d85119625484648afb1a0433a83a903c50e1e1e0857d1d420e1c06381030d0217bc33a81e102c2163c18d8ec1094e28822c7c1ab096a3a441bd8055059e4ed4767457d8d0219d4b2a442587c606e4765804111d22284457838f050609741f88e6900a610640408ea31cd2145476684190082090c2f78ec7061e109409881ab04063a442679250884b0c6ca8a41b991d22284457838f050617bc740803903723b1c18784251cd2014c20c80810a1613a42af80d0884b17bc8688ecf084a1eb476644258bde14c42b984e88833041420c41b9871e0a0c023804b1cd23a84029819103722a0c20cc1111d223a8c0d58ec087c70a0c740917d061e3b1a1c7c62f173d06e6142803303225424b7e40e58afa487447a88b301c906ce9638d12835707ec09281b3096a0e3c969858b035612644248d9b0c6e18bc0dc92050d121adc11781d907c65b7c1bd43e38d6e1aa42f441b983f612d40d58125071e4b4c24c8d9b0c5e18dc31488490366162c02c83e3045e073434481d903720494117842506f50f8e0fd84b5035604941c792d30932366c31781b30d6e073442e41c38bde573a0d5c12503f60e3c9699641096a04941bd81b3071e163c0fd812525a60f8438281c3035608ec12a933a87c3008401380f6835706cc1c7858f0e0a2c6c0d58b0905b20f841f18c6083572c6c38281fb024a0e3c33c958f096a1ae4117841903560b64579967c96370e3c0fd81252b1e12d40d98059163606c40fd8125036612d4ac7838f00b22c6c33f858f15c92c6e11785d3013d2c2e31f8cb696130f5c1ec8c60960b02d4b3e4af98d524d9a578caf10b8616fc5d64af1974e172c7184adb8c6621842cc450590f632521c7c12503f6563c25a81b315e208bc0b0838f0cf21a0c42f8af30a090e3e1c7842513350e3e345838f2d5a07340b08adb06f20decb93824f15f12b6e43186290c6e18cc56d86770b312be61dd879d0f365584b3392832c6d0e3e0b08499275a26ac55c84110f3a1e6cabe837906f6093c1dd83b3071e1c2c3794af18e0a06cc25a812503f61a7c1bc837b0d76) (ReplayFast.packedGroup 6 0x23f45f0889519950f9616f8344839f0f9439583e881f7016407e80fb039e53d4b804a5594aa12ec248848f10f2332466b8c5307fa036488294a1209d29562e585c319fd22561a48aff014a1d6410c95bf2a8e12ec237889514aa01e46698c5119be4c0c0ba83fd0ff2036446c88db2202441c48f937f28a129567a588191ea522566638895155d275e1b7836b16460dac1b789d716b609849268b5d2a8e2bfc5a787592b260ff488349d786de27644eb820293b305b40ed49d786d60dbc52a8b3b169a1a344ec8b5113ae267a4ecc36f06d655344928b5f10de2d724ebc5c516aa16cc5ab89d913ae21e4b218b5c94ab098463149358e6e33ea1f4c27704f2202c1f4488b90e63332131c88b04c63432445c03d299a13164368d0e84c30dbc1b582fb04c1098e01e94cc84c3103421084b107e234c443c886d007a098452a8a5704ee53fc36a86df2961098624d803d17da2d7c6878ccd19b605d432783c504321fe46858c570bda1ac424180d926064434874905311b211b4130826301fa3e5444589350af64d8c2624d31881a108421183f119962d745f58cd902ea00f4a668d0d0432315498188d91f2a2bfc9b18cf883bb108420f80a482df1a0c42f85a081db0e4c3e240e9841a071c07680e902de0772350c6a10caa4caa697c86f19b134b6b418173223911c67a38c7908e23202692c2f50ee60bcc0ea868898cf50c41794a9198ce2a44692847d090631f2692d6ef18e92f8e5438be31a4934ae179875505e934961ff83f31825348eb338cd1a77a252a28ec42b1a8a20aa221c64d12aa3e54221851c950f2a1c5f28be317d52a1e5438cd107fa33c2543c3f517c63362454c70f06322c442b9831925c64b2416185468197032c4548a869a331b54a814b1f8faa1f1221ec02f08792a365468b1f1b1133d611f8d932a312da64d487b494832da46c4887b1b511c1e32a86388a4b1c7c430885f0e0e14940ff888f2b1e02cc3448893148244aa292c7070a4a18e43a7865509da5804ac781fd112532e61eb8638996f18e4447c061111d2e7e94193a096f71c24161875096d321e443f8d8a96971a9c2bc4b1f90ea36aa58dcb1b10f621b46c64b1b9b1621d46d64b098cbe1502546c87f15191446a0285110c7a190c6244af390e63122510c47d18d91e563ca8f66939721b470c49998b8a272a491c879196124462e58b8c8f2b1e548cf490fa9ee485a474c33306764682471d18106824802459c31b115f0bf4001485d8e1e52ca20ed6790b3d060642288470cfe060420e86632626317c6a2948925311ede7c0829323fd1e5614f912c8e37109c7f246cf835e02922f8c3170005119611f85f30be211922c7c23f0be617c43b4870f0de511963b4939686d30fc440c8f0a84f7006c92f426b8e2e142c39f425987aa53f212bc5f30be2510a0dcc257000501c61919226800f069c7544005800a3ab43408675290206e4003826b1d823b1412c80710512537475940718d0219d40f180051d5a08ec12c8a831da206e40028ead000e01140388e8104d63b0411d86810cea05840f082210e0a1b3c7488eb3020e0d045a642599d8a06e40028ead000e01140388e8104d63b0431786251d9e0a8c20c83b11da620bc40b8ea3034e1c141108e91020e2d720dcc00700e209ac7608ec71d020c340028ead0d0219d4127841f055e0b240f18ecf1d663b140028ead0c5e18c431283b1074a3b4c4178ec307d6205c1e08d2c800f09ac7608ec71d020c340028ead000e01fe1278002800f3a04734802f04d63b04088807109363b1c18680051d5a18bc312846503723b14150841907620e947698ec3000e3b3c41788171d4608845ae400784d63b0415080051d5a096411d871b101e2a0c768807f1d661c940028ead04762a0c768826b1d820a8438d880f0f7617cc2f885ef0de61d6c3bc87531a7e142c76584c30dfa001c44d89230102102402783bd04f5001e11c8913000e25e404088a112221e541b4407f84d63b0403f8997161101fe029826b1d820a840028ead1136248c03f840903220f042c78ea08e3709ac760957125ce3b447598b0906524bfa24fcb0906520a2c97f446584d63b040028ead16960a9414582a11d9e3acc76287090e4a1034a13825a80e309ac7608ec71d020c340028ead08ca004412b804504a62d2c0388e69054a0a2c253849f1d9e3acc7628ec907aa09ea232c26b1d823b1c740830d000a3ab411d86810c5e19d4312846508320ec41d283ab1d8a07842538071049e1c6c3678e6902220a845a9822319de21e49d346cf8d0219f42f885f50d9d1c6e7628ec304d63b0431786311d660fac14483c119a11c1608f95e68d9f0174015809d023e02f2232c161083109ae0028ead063209aa1c3c6810cea470a135c0051d5a1a0433a91c308ca001475685ef0c5a18947698419070e09fc15582bf05863acc7628ecf0dee205c1358d3f25c61ade2b9854684d73b3c38d8e6900a600147568ecb0a2e1cfc4cc899704d60f042c7c3a51d850e1e0028ead00923b4c734862d0c5e189496483ab04b63b2c76287091d9e20bc2a28817054e0e1a232c0051d5a11943878b1088cb001418c8eac8373001475683ab08310016751800503723b142c782cb025612dc1bd44198d0219d40f140c78a160292002c4651d9a39a420c8e91021a014401980c70a16))) (q (ReplayFast.packedGroup 6 0x475c9188331233d3f867c0810521093e66a7c90389d9f06a4b744a5d80263b3a27ad67514ba13d2293c5270e9d3db63bb925328925992767c55726cd37e676788da9aef1a3c9544be39bf235da38dc7e90e352c7e24d8be2909704a4a5040ed909603b23fec7fd163d292608f8a488d6b006c35a4f6382524b4a5dec41f177929462458a509ea31b5492d4145ad460512734ce692e3101ce20f807297ef02d45fb4f4f884e5082616c70318593d262e496d4941716ac50548a3851e228a7a3c06d2a25213642692ec98e711d4b5943818b620e0249ac73912692cf68268c7302162cf27a2c0db2c8d07560ea85572d853b3e4b48ece98df5c8463780dd19453b3e2a68ece9e8739042428e509e5f31341fa8dd89e4b0db40014f0f8992132c57b4f0ba44a472419d9094951f1ffc32d90c1151d3b4e03b8f4a97a72f4c2398bd09da319544144ecf8b4a4b6a766d27d1ea13b2e43f88751c9d3b2624d8af510ea397a763c59b012d10de3bc84369d8b4bdc3c24ec38d5e4ff2748ce9107693b06387942a9d67006c13e4e739ce60faa756d5ed0bc53a8e20d8c529d431a9c9974e91a7220eca740c5cf26bd39ce31c840b2e7939a611e823b05a5392e1ef8dd48293219423781489c93439c19990f29c8f21d45e74e438efe477a718c7dd2acd385643b8bca9bf30d641b38b7e9be731bc2398c80986b16bc61a4df190fe32b26f4c5b318b5371e17a801304b5368642394329b2b21d47314d6b8da61ddc9b74d67a10a4ce48da4d65892a499a471c8e32109225644a90e69aab1b846aa4d63a67643aa6b0d41701f9357e43a8bcc9abb21d47024d5b91f619fca444d599bd237b46f485af1bf1355e32f88289aab1b9c3cf4d538bba498a0a4c0e30291354643f88751bad256689087e52ada5d04213930091a71e5c06e9750845308a403e88d312b1353e12f91a68dcb1b94375879e9a9b1ffc6a5d0c12a653526ad685e49a8f1a0c34284589a8319dc69dc68310b134de2e4864d00f2036c69b83809a73036c27985b1282534de3d0851f8b9213ccba8896712d6255445e851f0f5e046a69ac71f106134ce3d191fe9a631dc48754d058cf21a0c2bc4cfd822243ea64cc6a7264d30d6071931c95ef168404b422b829a025210bc21704552bd643997248fc31f847238af510e6392a57acaf5186a3414ad28e1495eb1f847238af510f2392257ac7e11c8e192467e8c991a0a385465f8dc7007a11bc0bd8d9515ee2bd489097091c861e743cd88d1288933f668282151c2925fe34f82110d811f866828e150fc2392c926886d1c911f865998c991a0a3854a188df3038a526461a8af515ee1f847248cbf1b8e0ff432787f902e6365401e846f2a1e271492788d9029a33f44bf891f083e0f24983837f0e161f1c1d9881b049e3d843d08d4f13460b848e74d059a0a21ec7244d0590ea4f847254935926a344267fc0bb08a108a6326807d045133e600b801f0cc6197c04f4a4585fa291266fccdf21060ccc8bf4cdf863a0c848364cd399a6337c184830b2079337e7b1920299a7459c8a7830d1ff1331ea7e94df0265318e8ec832f20f531467e98f1703224062627c84308b92fd6501825a97c347ec80f830723712e3640c91c8969f13242658599012d2c8e1c89318961704b416d4aaf8c4e5d9254bc423281529ee17a80b91e3929563498b0a84971c04125483f8d4620fc3ed885893f71abcb1c46478c8e27ec81e830123b527ee18682ff2029201e1939176842717bc10943998dde201c01583990f890fb6401938707d9275e1a4811702165c5222ac6d527c90c4e22a848b097a0dac1894455800650c422a8a25091643d47f083072219115624590dd1fc20c3c8864313923a20241ef95c909162124a3390e913ae43d418980030ec6115423390dc88ab0c147f0431387be122c189910d0976115442883a32235275e48e86332b92122c8749431124a4a1c512831506ee5184ad895350eb2175c097889504c50c4e492803d06d60dbc1308a5513ae0c4c17690dd1fc20a141438f4f223257d488b935d0212583c82949d7807a24944eb94bd2b6a27ec12f88791bad29565c0825f171927ee43c8daa93af36b412f8dd88adb275c2b690e493af275c883828321c1275e143829121b122565fa828705263d0a0e8c1d111190fa654b948a84c3275c13084bb0916123c248836b07d22254ad289fb0b9621e452a8bed199a339c62b94cd133e1f4c3468d0a94ab4f843c0969d0a2233646658c5513fb29c468049fbab4a22541f489d704c212ec245848f09220dbc1b58cd718a6338c5f48d0f139a23644bf93e1288a1e0468687c714aa0ff4a4187a1221122561f489d704c20dac1a495a50976124444a84bb0916123c237886d10e634345268cd7149e33246718be90ffe27340e288db036e26a467b96430cbe341441885b70f2e4f1244ac87318a50fa61b5826113ae56941f484bb091e12444368aaf249a332a1f4c2610976122c1b5889519ce0dac13084bb0922225462b836f07d2275c23781c5164522561b5836f04c20fa44eb84bb091e124447e869d111a4c1c44386c114f618a43ee87ef0f02225436985e313fa27eca0b4b2397da06dc57f8cfa87d30fa466649d7ab4a275a557c69f14f7313c44386c11f62168c62a8beb19f229ec66c4a5780f231421f4cb4d2932) (q (ReplayFast.packedGroup 6 0x1c249868759067223a4b68849101f943d602291070a76179c05090f52ba14f0e7a68fdf022644429dcd0db21ce0a0c88051998caa197c97147958f2a04ac8cc53b59ff63d9c089919c9aa30a4425b919899df33bc43c8cf08787019c1e149bb9aa226ec6dd533fa67e21d443f8d0ea74f0e84a1d52ffa5fe098a9cbc72d1d660bc29a8c72b26a14e463228831271f197c052538d950a4db6b5f94dea6d71c2498852b387563fa23a4c7ff0ede08fc38f874925661e7a8a6d64f229a5a621f4d6bf07d1290e395918d29fe09e4247880b00d22194341876b14854d7e14d8260a6bb12d4b06488b91163322999d33310f221b45e65333ae162f2a834d0692d9636a297fc4b504c141a643c9068a4b32dfc43c8b7ca2af12c425a9156a4a312c425a829104c1455e23b82609b2b49648ab8d951c51455e43d92509a1345e4a0482d8962f342443a887f162d342656c887315c12bc62e48af088ef342423b91909a134bfc1428d0922ad4bfe7ac82831f21487690e81e2a4630f5414d51598aa645627cecf7506623e7219fcf7525fe3e92148c33f0522488c14191629e633e8478c81091e610d0e999923d214a0d0c918509fa6ba48dc28c8f9e866f0cdc84f535d8a2614547d15351a9fe09e400d83df24bd39267249050a333436c873828722250cf60028e9906663aea19bc33720de0cc483d4337867a0cdc8bb509fa13e466419991d0938f200c33f809d014a197c4e3534ba27644b4199905e85230a4419f429b8536458c7ac82a722ad0a6e9a5829b053a3e8a9a5d223053e3e429a2d23d23ae0cec852429185220a1c8ab5343875612dc0ed534184ee09d436a801104b54ce681d8ffb066a40225e3c679178d4cde4749015867206ac80a5333a6660a7c7d28f3106863e72999d16520be0d0c8ae5233932a09d413b82ef1b361b547da4795a4661e52997c8631b361dc2995d2670ee2219a698d7311a6148ce919828705263d62993ca0d18e14c8665d8830a63b587413e86830e5a218a98ccf751f4a0cec79852ff866a3d9a919d1631f460a148cf47078bde1c1a80ad01521cd0ce6919833923420cc48ec5233a3a248cc19a9198a5db0f8caed88690c52522a19fd19f225a0a748c84339867e0ce48bb52df91fe536400d87e691d323a48d09177067641ba474d2df11d24b9e19a90a6a5bf47641a0907aa5b71e6c5354ecb9d96386c4398e16a5b3087421684c0a597008494152c3850a3e027f0cfe12035479e8f691810782479a0d0c1b1034218e2943c76f250e56c417c52c1904218e284ac01b0026028a3ebc7d70f192e4605d8cff212900268ef800885330b6c25c8b9109810a0614c8281051a458a14cd12d0532467a95ac71f0e4e29a2959c6a90aa61e74a0b933b0be64a62876cba310da2e925cfc23b27e608ec876853d173d4aa621584faa54f03f4ba1955ea53f475418e919ca533485c43252758916471a930c2fb05e5496e36a94c6a4b321fc9e5525190da38aa55dcabb106148b635a972705f1489e1108132a43b0ec41d5882aa42f11444a25203882620aa8fdc42705a9447e00d82f490e321c488f4a29945209328f4c0fd280e471a403d113051a439a190c32120f60c7483743218642201a8efc117022240da8edc2d50e5650aa8e7c0452a2d3a0628b91fa81a306141f540cd9d02189ca774001819a000406848ad81f2385445651c58446523a8e1c1c72a952bde1f08af6a35b2124423933b296209c424c51a796fe2e044378b7ca34b0eac0ed93e90966219a8bed0eb22fa4fa28cbc41f09f546560178080a2fb0ec441551678c4e18a48a7c731289545364198828a267016c0d2809d03421302898c3ab27d10cbe27d82212ec50c9e19791a1064e429a447c0b5111d002678c8115001144be8978f19020e3cc2897c10b02223f1a894c1111f49449ea7681b5014935a605080a50cc635a2152c2a50516467a70ac06101f1263e0fd822e90fb4ba44c7487190e22f3c43e8bcc90e321c470a511f974a2e8c4378ba098c7318c7d182a12445318e15282a31f210c8e63183230642429a88ed11d1eb20a948b1511d85320a5c7d14a7f94fe0a5c1408f66a237142c2f1432f86520cbc83751198e5a09f257bc4c915ed445e28b85a689d7142c2755115820603da125c033049544360c88152a2130c14884510b8ec60c544c988491a493f9e8848fe722a5442601c92c2a1eb016487a51078a7643b20d6c1ad153544168e383df26a543ee3e88d3e974f172c5d34b118e1e0c6458850f78d9a238412450f582460282876c71f05924f3a5d3c5bf174d43a61d89544974f17145d350e5883e1302870c0450e090d8e1b18cef06aa362213dc27b25750df617d837ca1bf44bc71a85bb1c8943762dd8bb6a1b32cac60f807b17c9434e59280e31661295e03b8a56a17f42fca7d80d901c62e7285fcb4119120374635509d966a01ec61750978ed2373c84ac6c505f1424eac282f8a123198c6a64d4b8ffe593c6a55079838a58fa5b1c6d90dce1e124b2c6b1114a235c4b28b62a0e30c2c86d505da2ae0c148e450578db25d6282ac5d10aa652ac1f35053a2ca40ec18291d8a09b50947ef4ce98e763d4a5a9cce916a601f45cc4ce980f201dc6744895912a0982813c35525bd405688a833521e53fe61389582848f4a941234ff19f0247f428a91fa9fcb) (ReplayFast.packedGroup 6 0x33e61338769062a33e4ae482f29a7745547878769047e4dbc6cd956a99f3099c3b4831507c655ac4248d311a4a1aac6ca433f8ed20cfc4c94cd1a036043c81b4cc38e1632d2474c3170e1e23a257bc42f033a2aee00d946e95134f9c87e458ba55a162c05d48e98ed2371a40fc115020e428a3e9cffb20560f048144487890e0bca3e7c12d28291ede35493f68caf3ac476c830b1d110cfe4218d2486730ce419f91fd23be3e8219fc113022a3e0219cd01b23be3c62133ccf904761c3c1338657067223a41f190eb0cf21a1c3b2833f1d8a2aec010805f229d0cfe87586830cf21ffc588870f0592108c3e984c121a254cc55390f50af10ce61338cf9067215041338cf90cae0ce4197826721d621143b286830cae58342488cf904760cfc57b8d44867f33e413391210e1e0f8c87586790d0e3b1417d865706720cfc8d2828e867f1edca0e833f2672044499147b7a30246d49008f811512406a32bc26719f21c3c11d87cf11d21edc02292c3280a0f8c3ff90eb2a6619e434186871d8a2aec164881f02462d3c2bc88e521a2195c0514abb8ffe093c4bec0451575207e87583e3008a08ec164881f014243d45a78c5e8f6f23a43e7826719f21c3c87587650a82211411d87b7267e44c414747b78e8629aa152c7b7054a460247bc6ab11eb4ff40ed48e9a242099a450c8d119a11f3e133833919f11e663538d3b16950ce618c870f07c6448487586790d0e3b12133c33904ce150219cc33919f20b2407f87592bea14d45e488fb1a0a564219cc267067215062a092010f4247fa2a0c7a90f5e48f2152c7b705490ce61338cf906721e642a08ecf01fe1d645e495eb0bb64fea2a0ccf904ce0ce43e7879904763654677883d058e23ec95885410baa025c6b580030f524764180903a8f9f1c3c11d827f051e03fc3ac961b179257ac3368d9509665a7a3ccc3390206099c8c091b52402330c7c0901b015a15ec13f89af259e0bec47a88a1232a142c95786df0e421b4c996457b979241a219cc57b067241a499c833f02224cca19cc57b0f3233e419c82c704ce12e4248823b0f9e49643d48f668f9f0c8447483e11ad6000a2bdc267067209fc67c870f0476330c834883d0da623ec402857a8f3333e419c82c704fe099c387823b1b2a20f436988fb100a15ec3d48a6b2342476481d92251ece1d6c18e80ad060212b43e745418da620143198629107a08ec5a7854124ae43ea2bdd181236a48046618f810e3a4b3c3ae942514d623dc8fe877512fa17942bd87989ecf44a481d433999f22f246ca9591067241a2152c2a51ecd3b3e16384fa95b73f5481a85fd20790a3e1478f6723220a848c0400980123e0480d811323f923a66619339060245da233c6ab24e64b5478e8ecf131d099e67c870f04760c64133846702522d3c474837104b60044009866d0922040456d87670aa61e1a474d3ff08cf33e41338b1106321c3c11d8f0f11d24f3c1b892c920d24d7494686d322ce12d431984670a8a04d43ba95ed0bc1099e67c870f047650cc133942f096a40544ee866c95b7166456d8503289550be67c826703b60ec4aa2942e84cf33e458883190e1e08ec78788e924b241a41e186d304ce1dd49b7543386320de2a16c20f03b533e667c88b2a7f750949fd5177a2ee0ca48ec514fa6de453aa12c7a70f6648029fdc7a92475455e20f82d299f3455c67c837127f533e68ab93fb06d633e4a16942f08565092a17d01520d150b68ab93fb06d650b267cd15727f60dac1f18f0f11d250b4834842b21d633e433c868717f150b6001928d284f12d4a075425a1d62ac43b28784a83f58349468d9484cf3524a0f86ab0d06099aa10c7d50919507e3c387671a9133e63ff82d9156220c467c9166a2af455c459533788462ac28abd157266e5076664888b10f24484665515da2c640e418291d6934326848ae5157a2ae22caa07d0d51fbd4d7638180ff0dbe2f243c25157a2ae503c2119157281e4d749dc42839d763ac41418eeea2af503c6a8940f0e06584c3ac80ff2c361b7c5e4932d2b2219b447d91570cf21a0cafa9520a82b5c5c86d540fa7f622caa02c05925870c849e74cc3a30246d419a920085030a048c08cc323fd29fe9618a7f23014fee9fd93ffa02a4f3a6b5c77d1ad54ca64689328a7fb078c0e3822ea7f723a49e7ca4122422a32677ccef10f621fc68653c790e62e929cbc709265f01a447f5147a72e4cba826c72501fd359e9a895c92d7e2652631d04d21f90c8e1918d66854f318c8ff91ed054e3e0288ed11d228e3e0414f91fea2d707ec5824f31a79e3d321e1d3c71e6101a639294d900d20f0a1a1c29b07aa0d0a88fc6d50dae447c13c4abba2d62aea9f9c80b040d1916989864504f94fbe14f9116967f124459f4fe1a25e3f829f6c6372db14f9e083905086634f9c1989009022647529f3d22f022640ca9e8c33320113f969e88fe4a7cb142c2f453dd8d9a23829e8c1ab22254f3e7ef810520a14f1e9e393cba06e041485153c7822604347e353c59f3a06ac7a6538fa1460ccc8ea49c38216466a471c05b13850c86190977e864f0c9c4714f918da6571240fc81f104e06949e88d688f6f1edc146828b1f450a3e147828b05123e42147cf81051e47b2961ca7f2586451a8cac05323294c36b80925ea5ff1ffc7aa938f1575441e97f83768673)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6425c84c1240a009c42f8a77282e17cc449956e8e931d2451fc8b3044212f493a81388f670b54169871f2c751d2653984fa8a7b052c05187630f022c2c00182fd035a5b148cb883d02961a9c42c80a30ec62c2c0f2853784761a2c3b18b7101fa1e74b3341e5829606b4051842b09721244954868b03ca0b54193c749116507962158ab101461d8c0a58c990197093c3c2402f8ffe028c61685370fae46048da8f81203647f497180ad005e014c7f880ca829706b40518327167e1ecc19381ad01461d8c0a5878326661c3c42e8267116602d40f2960e8297028c65f8a3f0296107c8ed414b883e028c3b1871f0f3e0c9c9578703147e00f443081ad0f665b143458cbf107a1304169853d0116026c355814b0c0a4814953414b89fa166c33e93d3033e06340a583b296e30c8413392588f670c9c0d680a30f662cfeab88f508f671ecc05187d3242929ce11082c502751ece19380a30e3e4abc04c8ecf22ad14de3d9929e864f06b405185371ea21ffc3b18587064e4c0229bc537035a028c3b1842b156212e43c189a309221a2c51f82d50e3e24644504a3f81461f4e3b196f28a6f028c3b192a90a6e2dc4492871f26024a1c45945378ec61c3c3c18a970ffe4dac193c65f27810bce2cd88570c4e4e820d6c0a30ec614dc59f81ad14e60bcc3e984b9097a098c14082a5064e06bc87047d38ade15d459f876309224b4c1938281148a45dc5858f6d26660d6c76c43279f261c3c3c08b0b04b60c8402282a522ed0bce53981ad014614dc59f85e50f3a0bcc3e9832709663f523e9c0a30ec61c3c8b3878310c200f2179c0a3035a17942c4879d294229cc29b8b3f0ec612e4430848b091e459c1408a3f22ee0c84179925f0046009c8ca95d9266653341ce87d319ad465692985f323231aac7b65167814606b42f2858d0f3a52842f48a730a6e1d8c11d870f1ec21e0c4d1832124b227747f09253008a44cc29c974494e7107c5394f6d90be485a585c78118cd29ce58581ad014614dc59f84b905b60b54539849110be122c9698f6d1f27289419090689edb4b4c38780450aea1e0442c83b129c20c843ee89dd282e179c04592d4961706b40518537167e107c2f285890f3a17a43b184b905b60b54539849110c2217c24780450a72022c04d870f127e1e0c37986ab24e64d620d6c0a30a6e2cfc3b181ad0ba215d43cf8727123a2c2c27d832f05022914131925f09665612585c0a30a6e2cfc20f8b0b098106b60518537167e1d8c0d6879f0bc21c9c48e8f6d065e0a048b3853701462cfc0d685e10ec61e7c39395eb1eda0cbc1409177007a2474190925f017213ec2598f1c9edb107c7c941ad814614dc59f879d0b2217547b6919105020c9c8bb848b0642497c00d84fb096604cc84a81ad22a1262e92982130be6262a8c8c0a30a6e2cfc7b685910f3a1d8c11d870f1ec21e0c4d18321007a27744309177054a04b4b3384c1073e1f128bbcccb10f233227b6d2150e1e268c20f8b0b2c112cfe3b1871f01fe4abc3cf853b0b2249acb7991568a6f028c49285371eaa2cfc7b691772322179c2118a66a3231d8c2c8926b014a0a947f08b4d16b60c8443982f30f022d7a8bbca971a953db659f85371eaa24940518f6d0bb60cbc1408a45238e497c84a9226a2cf471c5224f6d8a6e028c3b18b71952e4cdc3c14b3f8a6e3d543ff80a30ec610ac50484c105b60b544158a73025a01142f3809f0f3a4b2a29bc7ff01461d8c381871f0f3e164459f92f524d614dc9e08782947f08fc1908a3e967f3db405187630e3e1e7c2c685890b221ffc2d1842b141212e42f4816f0aea2cfc4598465242d2cfe21584b9091e11bc05187630e3e1e7c38189250ffe08ec1648a831fc2425c1f38321037e27745b88b3f16fa505c994817b15d221cc3eb8da69edb028c3b1871f0f3e17542e8930101ce10acaa44d578ffe355a7b3c0970ec6268c7b385e1104a1f8c69f8f6c8fa71f4c8f381070f5e429240fd19f214a475c9ee881ea2c70afca07513183564f0a894c4b521bd1236b33848ca1d3215494d50dfa1d2076a7cec3311f3940f6a138336a0533fec7448fc722164f4280ad2391f42145c91a4fd5a2261ebc87e4cd199a23a047c04f519ea21ecc3d691fe8f8b4ef43e292529ecf025c2f08cbb1aad3d468fe87af247138be71790de9d8f503c0014dc79ff640e478c86f92069207e8b18249246d099e133881f1b8d201e08f880721f933e6180903699a30a948c0901b23fe10f47c047cf8d525ac22bdc4c909963b1a133ccd11f8d028e13387cf2b924a84051432784c603fc14040a384ce1da467c87cf2b920bcc11f8f0f1ad60c9c05185410e064dbc43188451a8a41a2051ccf90a8233e41938f0f04ce1da43e795c905e60c5c11f857b21d6239417c941d0036004c53f92d901451f3e1f182670f9e0c5c7b08a250d4e0cfa3e7c2670ed208fc3e780b5033a4a844248d9b21d620144048d951ad31df453547cf99f2099c3b4823f1e1e1f3c6b48d9521d621146a285409ad33c3c3b4823f0da64dbc38185408f9f3c3c67c83e304ce1da411f8f67267e3654140858714fe1ffc875870311ca19e4341933b0e4616846b487cf0e4604e42bc81a1008e3d4402d80a29ad335a402385e70af13d9e67c912117920a046774eb18ed208fc9b78d9b2541371e842810923f9) (q (ReplayFast.packedGroup 6 0x74e046814b01460b3c38f857d03fa45542c8829903a60e6e520829105e74ed48988f9c83a7023414c80a30e3e15f40fe8597107a26440d586ab10b207840e5868103a50a6604681fd22aa0b0c1b681251d8d07f604680a30e3e15f416782cd0e0620f40a581fd06f21e04179831505310bce0a580a30ec60f0c2bd829105a24ca44f6887f13c10b4633b82f285331c7c2f485890e9a2904148833d066e3cc4430852703f208bc95689aa83fb1c7c381876306da039c353855324d6174442c92af0af61f8c994801726cd074e3ff8991104232da046c0a303a614dc0fe88b3047e028c0e9808d0532471ca8e80b507365984168960f05ad0e6e0a580a30ec60a446b48339100a501cb0742d188ca028ca8e877d238e1d8c3cf8595047e1ffc4c884491eda0cbc42b87c48533028c3b1879f03fa22cc11f81d3011a052c2bd8267052223446a0859b0c4e109c9d041fd83a6028c3b1853d0476074c41e80a30ec61e740fe86a70aa621643a48b4a83fb028c3ce870f0476074c046883d02961d8c7b089a304a207f41488b711ad20ce4376880505920164233886483fb028c3ce80a30ec608ec387832f1141074e046883d0296028c3b181fd116614ac11f85e5294217a43ce858905320a447f0809301161aac42c870b04ae268c84b86891ad21bb40e94299847e26443a68d5710ae095c7b641fd811a20f40a580a30ec608ec387829913461a9c2b7857305a2025c3cf85e726de1c7c43285cd07362904148832106b603f476c81fd0d110e6e533865f058a5992168c83d0146268c353885902961d8c3ce859104ae34941908a4113ba50844ff4299847602340a580a30ec61e0418b85e5294217a43ce8321148227743a688d11aad023605187630736023414c853c811b028c3b1883d011a14ac459800329c2195c6b6429981461e7404688b3047e1d8c41e82990f660e6c3be8d690be61bb4402886505a203ac2ca8cf510ae485a168c13705a23d42046c39b01461d8c29e823b107a028c3b1879d011a1a9c75088590e93131cb33408d814620f40a5829914820e6c3ce808d0b2a03ac077870f04761d8c4d182511ad217cc376802b0d560724344408d847615ec09b8321011a3d8418b858f0d4e4154a70439b907a028c3b1839b0f3e1c7c3a4852b2a9e0b5a3a4c0a30ec60e6c3cf871f02960a64520883d0e4e21942e6832102460b6c09383ad2a89173641e8f610d4e15bc42c83871ed90e6e0a58299148220f405187630f3a17442c485910baa0c84957823f1ec20b5c096839b10ca20146b48a7a8737052c520832101461d8c53d814b14820c8411f80a30ec61df419780a302962904190823f23290a66051876305320e6c29ec79f0a6f1c7c7a8452b91661a9c3c080030cae34921cdc39b116608fc14c8991107a028c3b1879d0a5603aca8e8d930efa1ff419789fe8a571ffc2bd813711a235042cd862721824eec16893a0873720f405183310fa50e6607580f101de1e74387823b13221ffc41e87631346094419788d113fe1f149f1839907361262197c6ed14d50a664c8883d01461d8c14c88b3065e1e7c38f82d70132178435387810ade485c32b8002865f0a64051879d0b1222cc05191fb132211948c84299907a028c3b182990f3e1b8438f832f06631a9c5f9432f8e1e08ec2f080991ece299a14cc70f0476028c3b1879d0ba216447b0832113ba2282148c29110f25cd2148cba110f62f2a0d6cc2707fa36ea0a5c1ad0296028c197837706320a4488395711aa10a460a581ad065e0ddc18c83150532028c3b185370b9a14f429592511eaa0a4453393231116029419b93b506624f1229ec4b10a7914ae05193010e3e15f4935855309fa197c3bf87ff063214ac43284bb0cf231842bc81f7098e1814218452b896a14aa2e6c3190f0642442c38ab1138212dc05288948a6f052c0d6837706320c5414c80a31a9614dc928853d0522299c44585e70b220cda29ec7ff10ca1a1c25b954a8a6f1c7c98085cd0af90cbe14c814b01461d8c1b580030b3e287c3c2935716c61b5436d86dd0e1e15f428e855320d214dc197859b22aa11043d68fe4865f0a640a5836b0b3e028c3b187850daa15f42a980030e1e2d8c36d93570dba14748348537083a19e4319891d065e219229bc5910aea40f488594e10c5e247214cc1ad029600f425884b505320ddc18c852ba772098214cc299029610b61b58003007a50c4197d56b284d0b4e4ee89db13fd0a660a5912900790a0e9c7919c835b028c0a5836f16de052c01e84b5035a028a0f2c59f0f0a1744b2c41ad835a0dbc001876318ce503a0d6c36f06e21c3c5fa414b814606b40f2814b05a62cfc14c88b305060cbc492842d26190cbe53f833926450a0e16988b30532052c0f281ad014612e426088610916471c92f826726460a0453f8283260214ac0d0970085a70a640a581e5035a2894169842316e24ccc19c80450842579a169c14b03ca0a640d680a30ec612e4248868b05a62cfc97f871f173d0b4e147800926450a660d680a3065e28fa0a5c14b035a028c3b1883d0d4e2c2c42c829911661d8c58596c5193214da14cc14b01461d8c58596c503ca06b4459877b0f024b2412d8ea1008a547c09b41e5829606b405181e50a7a1d2499982670532107c1698a7397ee22ca14cc23b0e1e0ce416482c500b2) (ReplayFast.packedGroup 6 0x1df418b8d6926de17cc43281f510ae485c84b858907be04dc02e92ba83cb1b6c19740a3907a1d8c000823d01461df40f2949c81470004459872b0ec608f405141e590c2052c3b180010e561e7c41e9137047a35a441f81e483eb1d8c395879f1a82258c9a783db255e476a0f2c5f311660abc09981370baa163431c821b0cc9052e558876300021cac11e832f15621d8c000872b047a2282075ccbb11a21f12051c70f091a1bca050d42111a2147204dc6270c664302017c8d1105500060a58001014200bc1bd80ea805f02840a5800106f6028c00093010ec600bc2c3871f0e06052c05080e11b2a2c5c0f2879f0b224b6c2a986ed013610c20f2c2670a763f82050c0a101d600040a5802f267e0dd418c879481d7052c0178d950ffe000499f8281054a28944be805906422a32050c14b005e36543ff8001267e2c5c05187630e061c7c2c39301143e2a0c2ed865f01420c642be92db09fa49ac9e986ed108a048421884771612208c1eb8893264a258a050c0a300024c043b1802f0b0e052c58b871f0e06365499f879f25b649ac3768431014222cc53f8a492829028693580ef09fa028429a93308143176c1478b09075615dc27092d4805f00040a5802f06f6052c000802f01424f845e4879519dd028618c837480eb15ec3cf93bb11a20a62017c83d0002052c051876300ea4f845e48cef05020a94387804504b61f443c083171a7e00bca5080592bce028433097690a7d026e3ff87630e3e4c04541879f0cbe165c9e985251612223c0ff88b30d16563c0d28b9e80eb00040a593e1179233bc15288070002052c9f08bc919de0a0438782a5008a096c18b802f86422902000c14b00ea36543ff8b1701461d8c000802f22aa2a3404d80eb06f2038418c82f3059e0b2c02c8a67156245e468493f90f0600643db40eba2aa1d8c1b6812500061e14387940e81371d8c094859110961e7c2f385730e3e1ca4533865f05961512017c001029601d46ca87ff014600bc04d80e107860b3c165882b26ae0c542338a8c81371d8c1b6859f0f0a1b54860857d0c4e4a22017c001029601d46ca880f04fe028c3b1802f1a9615d42b7857306f22a3417d8315063240a419b833d2696217c34480e101d6207c37d915311d625ec04d879f04d6179a04dc0a3029601d46ca8001005e352c2ba8b17151a0de418a8337067a15bc42f868901c203ac3bf879d0b1a4b6c04d8f3105961f6441540eb859e1c7c798857d0b1a026a070c0e110fe357a070d3c71741026e3ff81f5045e198c57280e1093100be3b1836d03c9000604d8f51014600040a580751b2a1ffc58b87630e061c7c541874d0f3e4bf496d86ed108a10c4075802f1166223c05a92c119e900be0518075143e0bec3b185870abe052c6ca874d151a026c58b827f144a0b241638339005d03ae381814b00ea365458b80a30e3e1d8c000879f25b61bb421888450b0e287c3ff80eb03fa22cc3ec8cf483fb1d3416382510fae4ea204dc001029601d46ca8b1701461d8c2c880970f3e1b54370974d0f0900060a580751b2a1ffc05187630002026c3c286d50e1e430445986270ee651a204dc0011ea201d40a58a8d06420c5c000857b1b2a028c3b183270b0d00060a580751b2a028c3b18001013607f43c290990e1e21745588d5715ee22ca0fec00100ea052c6ca8d4b0ade15d43ff80a30ec61dfc546832103a607f42f3879f0cbe4ad20fecb170f3a4b6a0e9c5f3108a4a6204dc075029636546a5856f0aea2c5c05187030e3e2a0c3a685e725b62a3437688450642485c2184001829601d46ca80a30ec600043c2808d884e2ac2000c001025a02347ea400185f60234081807504fe028c3b182d710ba28943c183210abe15cc6e380010642229c04d87af19a1026e8cf91d70d9a4292046c07501461d8c38f85870ba21e7a03ac08d0296028c0e9807522aa026c1bc878110960a0c02c81fd0296028c1bc8781107a06ac90288650c5e1aacaaf4283873626440d581fda2221eb4889409b811a0db40018075024a45548b1808d00ea048409281d321be0b6203ac1d3011a052c0fe8379062a026c03a82cb2816119c5204075813602340a581fd06f21df43c08319062a074c41e80a305b20f0c1488991085e106c35588f710b220cc3ea882500ea0a0ca5f96eb09310a0e35589910ffe20f43c7822f03ae07e4169833d050618e4344859317510b4e5bb8b7d05a62dd42c08b78813702340a581fd06f21e0418a81d3107a028c2f485e50b1214ac165809b14ce290419e86ab11ee1a240eb8e488a57028c046814b03fa0de43c085e50b1a16243ce8319062a074c41e82d9066229041488337067a3cc443081a30a4f53cc11743318f0217a43be87ff229a5a646ab9347098e4c543ea801724a507f604680a30ec60db400181fd162204ac53d940e83fb07f42bd808d06da074c41e80a30ec60cc411f946129c21dcc00980b90426149c353877b03aa4d9c94d87290a8d149e046836d0662028ca708cc313450cc60a58331148207f40e98467aa4e1eb41414331907a028c046836d03fa1ffc19889a314f21c2c86082999a825aaa0fec0a303fa02341b68a790d4e04c414c8ea922150a660e9808d025e04c4051836d03fa29e42af857320a2444c87990e71e9a443c19986f883fb0234098836d0ba2028c4d1870b2a89))) (q (ReplayFast.packedGroup 6 0x3ac7878165107a35ac36996410e5a052a0b2c0eb00ea000415c82af057a1b4cb5f872d285503ae03a800105720abc15e802f00d2476c41e913707be0af415782b923b632fc14888b304ce264c152828e805f000403a805d00d203aca78832b29be5364371872b0e5e00bc989828307aa0f3c0529701013a197c45982f9008e06743c08d471a9214fa075c00100ea0af415c940a8147017415e82b90c8a20ac157823d0ec61cac8ed88d12e76006404f407580d2000403a80a3030203ac175816481d73f84034807501d60604051800110e2469c6b38322830307d40758f0f014601a4000837b06ee0c6497690eb133612d40c0935e83eb03ac78780a3000243ac0c0854081d7028c03a806901d655c40b2c29b266503ae05180010e5609e401094ff00d208f40b2857d01d60dea0b2c0a300021cac13c802129fe1d8c03a823d0f3e0a04075c1f51265028e0b280eb0002028c15582b700ea41a46ca836b2d7e5724001914704ee4d12135d6f515f1059600080a3056e0acc26a8ab101d63c3c03a8069047a07f453390eb2c1a1b7c0b787850bce0dac1e180e081d7028c000872b0afa01d40758d9506d6167c93585530ec61e1436d8a29213201a499982b3055608f41e18f310b1a12d4135826f1016219434380bd2b320ed40ae838d07ba00ac5d581650cc909aeaf7826a8533073422d426b96c642641e340eb8ec6000439580a30afa0acc15b807500d208f455884d50ffe1e14895883122f20dac2a980e125b6166c79888450aea08bc0e3929a814701d403480011fc203ac1358871234e5afcae483230146451c18b829884d703ac7878fe100ea01a4000823d21d61d944228d4501c210ac8be82dc81d73f8403a806901c23f8403a8069266610ac25c8ab100021d8c03a8785124a123c075407580ea01a4000826b209a0aec14dcfe11e620dec1bb84b7220e0c6414d42bb85220a7665f820684d701d40348001047a09ac14e8379052220f489b83c31e620a947878d6a854b1e042f285e909fa20f43bb823d0e5616246b485f3100a18e43308526853b000413582ab085909ee25a803c84ef1e84829426b80ea01a4000823d1fc24964148943104d63c3c1918d6b132509ae000807500d23f841488cbf286208f43b1872b0f3e4aec13d802111661c3ca0b848d1fc20a4465f943101d7516c051c725056209f4459801b2c090286395820480eb000403a823d13220814103883d0ec61cac3cf94d707b609e455887fd004227fa03ac0a1000208f407582770af644843b1872b0f3e01d413580a284ef02840758069000208f413b837905661e043be87772d32593c263932084ef01a4000823d22421d8c3958331284228a4459870f14d503ae0348001047a1c94381972b05620aec3a6827711661d8c541879f053a0b442bd9328814300040508a97047a1c9438194d911fe008454040a1800201a454b842b156208f439282b705621d3425c88b30ed2119438c829d0af603ac050429d8bd21a9c3c0833e8533107c16e428f95123f7a017c23d156200bc65d939085074ec48e7428180d23f8407042779e1e00043818725047a358a135c8d11a8107d620b8ab0830308f4392870311ca1d4a051c09b0b3501a603480a300020604135941f06ea4f3c1028315063207d46ca933f04ee0f544f394df268a0a7c98c4277a1d63c3c11e8f0b18be2ac414e8d1b268909ae1f1836f2d7e0fa410282770cf21a1c36a8ec483eb459482f833b2275060603480a3000207d49e7832325da08146ca8d3103020f549194205a7e61b4a0c0c00125be4bb438c88e9279e3c3c11e8d31224243ac0fe8a6724664cfc0c0827306862a6c1d941f580d2028c00084fb25da5afc2598cc680d3000439580a303ea15f413c820504d601a42e8915884d753fc40594d710ca20f42098d9480d300041ba8319150a1d8c034933f0b0e0a6a034c00106ea0c64395827900421d8ca7f880b150a08f441e877d24a621942f9928100d203ac14d8cee840b1caca7f857d06de32fc52185d10b3d07d600080a30ec607d4395879f29e25c1a0fad35111661c3c3b1912b0e5653fc53a94588147028c1b6800306e2000415982b7055608f40fa8f0f040a09ac3b482f50ee602e41408d950ef634ea140cab1105632ec3c2885721d220c2102c0a303ea0db40018001056e0aac102826ba0a61e848ae4251a0f60c1482f42059a321da436582f507be3aca0fac0a306da000c00082b705561d8c395879f145245740fa85d10f5a11020fac0a306da167c4d180e9907a49e2051c001014607d407482b902660884a0f8d9507aa1ffc6cd820481d307d40518f0f000208f427d8d950ffe43ac55881fd0cf246b439288310c5603a20ffd6bf2b923c3c000823d03fa09f4834801b2c0a0c8a0fecab11ac507d60518f0f000208f4890883d0da635acb20872d232e052e520827d0646006c0ce40a38002028c0a581f5084e36520fac0010146052c15c872b0ec61e7c110961e82971cac3b1814b1b2a2ac4895879f0ba2154c09b859b057a13520a5c72b0ec612e4247879f25760174b8387830b0e3b02051c0010e561d8c11e883d226e1e7c05182b9029628a409981370efa17542c4858d084e07946b4936f0be6074c0d1867b1315052e00080a3055a22ca051c76300021cac3cf883d047a052c0f280a31452) (q (ReplayFast.packedGroup 6 0x10c643c8b46885f17145e19643176110b631986d288570d941ad8cc488370d6c06e811a80d3172c0344417848208ec1da441590e60e32200c2410dba08ec37787f507690fde3708455078d0c9640093ea83eb0c940fa8b1c87d31a4c5c343278b4a0c9a08cc5a9023106b61fb81ac87bb0ac49cb43db8c7e4e7a1cdc62f07350b462d282d084df0ffc13743d982062bc21eac2af239d0f3e1d081da83ab1dbc67a4025804a0752114c64d04510e6e3128a6885270a4c21e4399915234fa1c6c8791bb109d617882fc830f53f413a818726f50ae607182b8870305cc574437395ea388a19ec1c506790db60e285c515d10d0e3468da6867b12044f5433b939a375219bc86f166d0cc6211848f2b3a349a197c86d175d04661b080c501b6153408c856b116a19ac700432b859620c2194c475095d0c9e267863f09e613d2168c4cf0d260b42191c91514a90c860e796be862f538499541b181ba16ac1fe92a31192233c48d938b117206c4a4f832902350bce2a684f30b4a25d44ad8566806300c488642dd818a04644b0856885a7110c46c42d189e626e207ac4f30c961ac40bd87f901ea4f5a15ecb37057721b459c42b9986a4a54a2a42b390ea3902156d28b2b1e2be2153c6c325d60e02152c35b0f2e3dca14dcc2910da30aa058c0b10af10a3e02f928a8507274c963827c850355f490c80d080b7016c02f928e84fb16dc47642798b86172470442778d2e071430e426f831e10041fc8dbc84db1b5ca5b4259a9fa23c2102c07d16cd07fe7a58cfd1fb907d6a8e94ac83cb325403c8b4683631fe49ed41818b9201e41bc8f8682cb0f6465c414b821e0454786410182263f1207dc401150d032e065807700f630c2065cbaf00fa2cda051c0a31f9e044c85940a3821a0414822407580ea403c0868fc280eb0414089907c80d316fc5cd402f862e4b22004c70313461c7cb6d857c80030004017800900d2048415a80cb06f501a603a80cb00d20004017800912ae028c8c694fd267e48c497640a3819601d46ca87ff00d20004017800912ae09fc159883115621894a99855f0146507c87581ab0cf21a1c76282fb06da03849e1857321b6444c7a69117221d028e06580751b2a000400482b3156200bc4ab882b0ffe08f43b1872b20c24d5c3cf836d25b6038442293c30356219203ac001005e01d40658069005e00248aa8001014603ec41e96411016219483081ab1d8e0db49e1829081f7000400482b3005e255ca0540cb800200bc0b280cb000200bc004806306d6233413e96bf091e202c3b190610f3e165443286790839032e65f80a3800200bc03180ca80d30004017800900d20aac18c83730e1e096c092958680d30aac98486df0e1e0c643c282ab06324d04984870f04b6004c964806306ee34640928ea126b60402004c001005e00240a5930906561b54371806901f6028c8c687851d620c6a07dd3090e5a018ca6c918d12fa08146ca4069a6121b54a7e918d00c601a408f9059240a060453984b3082a0f3c45980fb014a4a84b68845926ee19fc42192fa830301148e795af226606c420c9670829700040178009231a018c0c0930929b21cb40f2911d02963e420f2c001005e00248c6806329b24c2439694fd03024bb41ea82a722fa3e420c0c001005e00240b2d18d2d7e53f2051c001005e002403ad18d040901a6260825909790026000802f00ea002415782b914e6365403480a31165032e9a980ca81474a840c08b0480d308f4034812318ba44145a78d6a8013002403a802f000222cc95080a302c906068828d6482cb365488295c8814700bc00488b32542000462e80630efa0f7c8828eb10dc609f2004c001005e0ab415880750012365425c80a30a8100260c08075000200bc0318165052220f4004906103c90596000802f055a018c25c80a302c9060600082ad00ea060427d8d94830300040178063107a06040f2c6d32c8244620c0c0010e1e00bc11e87630e564d4c0f28a750de5059624780cba2321b4a051c48f26a5028684f901480eb00040178075055e032c05180a102971ffc8758d9b1b4222ca051c00100ea032c05191208197000403a82bd005e048c7a84075884e00bc0a58001005e01d40b28063056220ac322818101c2032c3ff827d10620e9caf4898f18c50606000802f00c60ac4322882b00ea05941d888f682cb018c25c84c122d622cc1588a970196123c13e4075805e01d40a5c26d07be03ae95088b280eb13ec00082b10ffe20c48cc807501d6032e55886df019503ae3ff8ab12a6615043b18b6c80eb000401791210ec61cac3cf8ea1073101a615788b2805f00040348075005e0ad41bd8075000200bc15a938c805f00bc03a8069000203aca7894df0e561cbc0a5816529820c8c1f187e72e022b9cb964165800201d407594f10e5a1cac02e94d929be01a4989897d2e021f9c459414b800201d407594f10e564db2075c07500020ae4017805d00d2028407590692666365419183e303fe5afcae484b909821da417c872f0e5a4c7424882670046218c0d085e7031a14e463040eb800201d402e82b9057a1914034802f014243ac53386790d0e4fe40f140a185720abc15e876323b60f7c05095c11b2902868ed93132e762aec17c88b2805f000403a802f056a2a14102402f800201d401780a129e100be0178001047a) (ReplayFast.packedGroup 6 0x66409c8023082a58cc6ea4023827258cc0cc947d004610840cc81a5291a04e41f881dd1cc6381c5e7933d139a053446c92c51f2a260c9b196831e8507760118421033206941f881dd038a273420f88d91f2a077c5e58d0d16ca18649278da883bf273432486912d6e5c2a0eec6ad1c0506965798c4c833304e40cc819f82da571a0ccc1392c66119c09c963310f2526c20f88790332008c4368175179a51c47024199884221e409ec86d189504e6210802307e2107c09c813d034a0dbc11095c714060eac18d8199033e37520ccc14d063652340cf81991959067e3b4819e8333077448c85111cba34347018e630bda1a540ef8e3d00fa1cec10281991c9a233c4a093a9252e168c9d28e5683bf398c41b8b151a1a077c726959103ca23240cc806d04b204ca0f2c1c50d624b14761894f1302395c2a595bc83bf1aa42ed808e83bb2fac6228c492ad2204c3ac8c311872565439d85bb099e254c905829722dd069609e841f0842008c1f881dd034a34446588e07179e398422b8c4c83bb107c01183f11716304c6e88db519b231e44f284811ae1069609e81390842107c01183f1291a0694112869f0d7e1b0457f91270c525bfc0ee8c5517b62d1c0f2929106ca3e8c7c4885109623eec43286870c19077620f82250d3e1b0435f96ff0c76449c57f802307e207740ef82612e265aea0efc0cb262e33a46f741dd983611fc5f58b3706ca0774065875906a630c20d2cbcb189239746868e0308ae32b209ec1390842107c09e95c71406053443681a519b6375c60a8dd32ad2204c6e28dcb00fa55da0d2c13d2b8e0eac1b7831b0ed20884011819f027a0dbc110886d0272107c68781a50e72157c8348cc72b22294a0d2c86d027a571c1d5836f06361da411081390046393c3549092833f1a7c849413d8272107c210813d0922089434f86bf0d822bfc893886d2dfe24d46e28cdb141e305209ec1390842107c011813d10da32bc6418b4918ae2f74112869f0d7e1b04893807706ca1ce4b7f8f8909620c4c7d5413d8ff204e4210841f00460fc40bd813d10da0694011841f084204e43fc817b027a21b40ef83ab029a067c354954b0d021a1c17c8261212e291217cd54b037e0fc4011864f0ff22714927847f1afd077e21081390ff205ec09e841f00460fc443681db034b08947028bcd1cbe115c687419f884204e43fc817b027a107c0cf8d0f16be1a7c35f86c115fe449cb7f893526e633ea0cfc42102721fe40bd813d00460fc439c81a5033e397a0d2c41f0d3e1afc3608aff224e5bfcaca8cd5177628bc5d8419f8746115c5e6413d883e04f40a6886d18962ce45f68c47034a089434f86c115fe1ce42f686410b9e168c6198623188104f620f886d18962ce45f682250d3e1afc3608aff224e0d9439c81df0c525bfc619868710ca01ec19b41398842107c01183f10d66144443c848906de0884ae3814d07560c6c3b494cd082a12f4a46846f20d24a8417c825f026604e4ac2909500da067c33a85290a7218e43fb83cb124204f40cc94a289135c1435985110d5a105499996b7139a541222bc47f13c910f6347843c87470e8c701443d8b7e267a1e7c3cf18ee12046b743cf88fe28821d1c86d1c090d4e39d8fab066f12c47c4431388fa31c210bc8f9119d08265b28619249d06d62dd8e3c804750c439e8022834b49341128b39187631340da83c51866585462340f581b603d20c3d36f2805008e211802324ca122420f8187041e4d24ab1831326fa0cdcac386db0dda025c5278aa5142a2c544ee82090fea085c12f89ef034a01dc7b7419b8c86180a011c4570916108c206841f04c6008c9bb841f06a6063c1cf86a50a2219e418983f128ce0f3c48e88670fee55c40cd88f086a7107c1898353095d008e245840d091a0c4c20f83f10846008c6298cc91a1a335c5ad81730ff2120c98188d9123e0f241bf943a804712340e696f50846063cb518313083e0fc4424943b123a219c011942928ce2c8c1d083a30c5218dc31786330fee00ac7f4876d2abe1444035819b80da066c21e8cac833705cc0cd88c9123612449c090688923119c6ea448d87be0c4c20f8353274e47021a9c21d096e2fa459a8c0517b20d4c60843138b6a0c4a19bc20f09120514a16431387be0cdc246849118f6116418944af879e12f2248c48d066e073420f943b07423fa4ae383131692315c5238c9e8627249432488790625123619b848d182a0874528448d866e50ec24683a12b8d1236a1d848b083e0fc4a0187f7074245446048bed1672438c5ee435384be120c1a980d9230653f4843433788460cdc1e7c4b7079d0cde19b848d08ae107c6978691039a0fc4a1d83a11fd221bca3d8b8b1b921704364448d88ae107c19b86492b9621bc2468b5d199631540ca89fc891b0cdc20f81cd2b9621bc25988492876519c1d183a11fd20004428849104be12348c58353168d12466cc8a4716fd12362418d4e866f0cdc22bc221079f0f3ca1d433788420734a1d83a11fd20cdc4378c12866f50ec1d1848b08420cdca0186290eda14444378bdb180e29c461c40278c924c0c22b8b648047009c00d80130046115221ec925087a526a233c41528c911966578c4b2606115c537445991be568a189cdd91b5a39442418a71062608845e74455ad462ed2221c8791c8110f643994311245)))) (q (q (ReplayFast.packedGroup 6 0x8140db8e3c840b04f44398bcb003a36a4065821d18920f7c701944d11b622e458a8b13091e32f4b5f835b244219e4341884504c601dc689827d0b46170c72b8e4d2dc6505a0d2cd9713ba33242e181a5066107c655e8ce30662296c1ec81a580ee593c006417f803a008c247960d270648840e7868702fd067ead28c4c833327dc4fa801d124a296c5368b9707962ec41b6820282ff008c7f483a9274220ac32f9300827b0074932880f10da04f44918cae827b0074065821d10da008c1ef8879179a312c7028dab01b22a2c687836b2b81032e0119546803b008c00e813d249a08940bf818f15fe0984b0491270eb206646e180cb19d1066643684050e72570c7cb417f827a0074011819f155630540d28161229205fc93d95a124e504f600e8219004600749268225027a53b457f82612c12449c0cc83f91da62ec45c095bf041106665ee8b39189a3024adf8199183904f6011801d044a04f40f8819e836706cc98141f184c2582489383f91da5067e00e819f03e10806bb78dfc83e3493411294ed2c662bfc1309609224e56543ac886d019608120cfc01d044a552c34395a3249a008cb1984c125c23e6c2e7862910c60c641fb857c827b0074926813d033e0af4011924d044a2bfc130839704120cba0cfd4ed003904f6011801d044a56fa039c8510001003e0a8814f001d009ead28b38803b04f401189252a825694013801d18ee2e246088db31ade513446d88b900e63d246e040738046550463b8b89124a36cc6b795a5289a236c45c8c11154a2a8c1a996432bbe01dc13e8dcc803b04f449280232a82009c14b95a50c2201cc5e68caf1896397c0bd8643091223647ca8b651a1e0d4c1b5824f1c7e00740cf4073924a008caa095a50c221ffc0f88ca7168a31b45198a3517b21a540ba8201192601e41048c5304c20dac127808d003a55d40a681d902d2273c18d80730f8e373c3a183c703a6358a100ca35146631b45a287ff0cbe2824b21974f18a603f465083f904be037483641f1924a008caa082972b4a18440bd81f10402122446b88d911b624a49388f95123e22e4115835306fe0dac127801d2aea053404a831b1bda38e416f8837038a190c34a860310a211121bfccf71e9233221a9d5a5004655043ff865f14120c4c533893f105a1d1c526928306871d8c6b1422b87f22d9430c86432702368a100c1f102f624940119541052e56943088b7d04061a541008bad000221441048b5b06d6093c00e84892aea235c0a692710335082613f83f900fa097c0528f65132a53fca7e8c5884032df44f689ef0ffe197c50496432e9e2d6c07e8bbf07f2097c071906c83e305ec49280232a820a5cad286110ffe306459a8c051886071406c81f111ae236c938937f000221441008c2f14aa221461b814d1fd24fa40e488632aea1e3c127902717d1080650a8a110ffe2824b218be9187a1e5ca0c4027827a2494ad28611004655040138873182a35cc6db8c7b1ba605cc0e2848112222ba2013c13d124a569430880232a821ffc43982090b96009c5ee8cab02ea1a3468a9703130e315c7ca836b049e282400e8c97033f08acaba402782f608040138261032a067c12c81c508fe267c5748da685ab222c673945d1a15009e01383432835080610081c51839082649289f516922ce45c083cb13ee2e5c101817b0c920714b84842f15d1007600e8015013e29f20cfc649190635fc0ca819e84032f7459c8c09090605ec62385cb15d104f6100937d2b4a04f410086a5004600041a983931c062f2c58a8dd51cc631246568b131b5207144e6883710a623647ca816d06fe3934817861d0fbe1fcc72b941705aa34341fc820885ab05b4011836b049e55d400e8015158a29f498e809f05aa128c2979268872708041a9813d2b4a05b44398bcf196231343248457032a076a1bfc16d1baa3fa424281c91c7a55d4326824f16ca34321a9c16d0046568435285ef039a50ec424848b2bde5c9cb7a8393072250a4177902f284611543f98fb52b4d04f6100937d08ce21e4a4d813d004621e4100816d266605d41fe87f920d2120c98188d91f2a247c9c983c906fe0ecc12784c4827b21e4ad2813c84030d4c01195410402111cad2851108ca2f3c6588c4d1b5a009c5388d111ca20654b044465804655041008873088d080623380232b4a144443c813d10da2f346578dab08ca4c0c0a688d91f2a4a8c5b2806d0402343a223d5a518922f2c2888cad1cc6397434a8dd5004610046d4848301b24c0c46b88d911b624a49388f9511722d94686836b049e3a441bf848d1c06111c16f831a891b36a458a8849091657bc1c98bbd05de37fca248e3c8913543c17c81ee84030804a2d44579ca232c45e78e071aee36b221ec6b120f2543a210c7432e35103626484c70a7d0fee0458500879f232c04a43cb972e12045c0439790da2dfa1a9c41509210cde3f587c31056200452f43258cbe0c92189c8010cbe0e5a14bc3cf18fe0f3c6bd84831b650986130829685f335ec5c980d918fd0a5e01184c084b31a3c34687e0840b30e46228c310e765db20f2d4af21f1008e0119777288a0ebc92e41df8efa2d144f789ed176e2df40e2817b1ad658aca0b8bbe83bb2cdc5dc8b47087a2dfa0d2c15f22a1067e5388df683330fec06c88b0827321e460d4023884608542068139033e) (q (ReplayFast.packedGroup 6 0x60e00c81828a5f00646b1452b80323b32012c019004914a600c8e428a4f00646b545258032348a28ec0191975075600c81d48a2300644ff45098032317a280c0192ea513d600c8f4e89ab0064b3344cb803227a2264c01916b1051600c8144811f006404744c780322392262c019131112f600c8e68895f0064b61439580320e520c2c019030912b600c952c894700646a24491803254aa0a3c019028d123600c944889130064a0b448580324ef2233c0192505119600c88d082bb00640ae445780324dba22ac0192675111e00c92d4888b00649394431803249f2217c0190f81103600c927e87f3006492b43f78032494a1f6c0190de500ae00c802a840349c410043e58dba5a4a1f0c50b0ea50f66b578e0d0b5e38721e8c40b07d50f2eb738d7917410f26395857c8687006446687850dd60d0a1d9d5d718950e8e8a1830f20250e5eab580228727145c149437f856e4cba1b7c6ad07450db6abd836d0b6616dc5db436daaf62ecc2e58e4486d718a431986b70a890d4e8de9011061a475a1a3c8492d590cc63c08002865f08fc11d8919115d0cb642196ac864708949a642d382e65bdc06588d9095a4efa15ec69f0422529a13ec019047e51aa0c6c8430ee105f61879140812f0bf425a802280530064558869d0cb65b3200cc0190dd21bb437886e30db628c45354019812e21d404b801900522a7a04bc09700322b8c00e86e90db61e1204bc18d0052025c4368afc812f55440be8096831b1b6c00c855f0dd21e0a04fc1c7042234a204ec46f065a2a42010c69d2555006600c86e30de21bb436d86e914d6025c2648711004202742e7928b12fe0f8204ec02915fa21ec5684021812e1ba436d801d044a4b842e78786803300a404b86e90dda1bc437186db0abe29ac34e92ab0e9e1c44a768019013a00743c340198dc61bc437686db0dd229ac04b869d255653b400c80210e22027c2dc8029098e21ec57689f31582286458785bb099e01e4aa18f9f147212a4169930e813b0064010809f0052131c56f8ad71592281c4f18737099e2ad2014d551012e196ca778029012e1ba436d85d722461e0a014c02915420af450393e114c900a65508097098e132c01484c90042554432d869f013a595c3ff8fb118ca08449e494ef02e206342d1827d07c216843c78323109e4c1c4c8883d0f8e11bc1eb942927e206fc39987b5134a4b140f589d5145628b453088348647554404b865b064353bc6a6431b81b2032a16ac5131f55027632d8aa1012e0064010809d013e174c3a6840c857b4934aa842978956000213ec9dd153a00741a78002837b21240e69479037a1172131c1c704164da20fac211092a07d2130c5b32e3d09762f18bfa84b33d1c7d983d11eb9093e17f8fd10bfa4032115c30d060e430c2fe91b88413482c86785fd2425081e18391b6840b3f6c7ef83091fad008e86a94e7281d007600e836f004613ea0eec6772d2904f6af5879e803b00749f0813c839f0f645d390dd1759067e4008d34827b007409e822515fe098401195ff06d61d6465f81ce827b0bec24d801d109e000423689371276067c10296c5007a20f43c0944511021f743f7877703ba087425a813d1232172c53586e311f608ac6b5879d0bca31bc84587af2161077e8f6881923fd067e00e8023197e067c1128aff2bfe0984b048759039f0c640e7419f803a20f4355877712961fbc3ee803d2d8a0814011819f03be077425a891914d61b8c47d822b1ad61cac3ce8207041221e4636420790f232820cfc01d107a252c3f787dd0d561e0401e8cbf2d8a0814011819f03ba12d443c8d1f045624649298d6b11f61e3c395879d040e536c6bd8d971b3a05ec0e285c32c69081e06c8206845718140138d6a833f007441e894b0fba00f42378781197e5b141028879033d077600e8cbf00461304130960906320772104c0dd040f081c40c8e9d20ea423484b831d1801081e74b8cdf212e3002102d431003904f609e8bca83bf10c45a241dd9792073e103856c834b1a8cb14419f9726077c5c44199a6fe0f920bfd355078d04f60ee8b94804f18141f08d60803b008c00e8027044a551a065d6812ded009e00e80270332499409e8cb1195e2d2451d8a3d2b4a2f7401185cb091e5afc52d833102fe48840e7964f01950666013813d003a4994000885110e632b45198a35168a56945ec848f14da296c0bf9221194e324c52b8c9b07b2314c39d83e88197029452b800c804f0694000813d05f6126c013846d126e24ec44040278332069406589250c220074013818f0046123c0bf93832b3a488412c86790d0e172c19082d5273a5bd403b898d138e003445e85e91a26277452d4199804e05cc0d281990195009e06581a5004e184449295a5188e3074604863d02fe35dc61d4027834a009a065c1a5003a04f47318bcf07be032c6d686ad01b207140cf8d2d03e3065472841a58412063c439801d040a200c00088510046123c492960d02fe4e0cace9221097218443c781cf0cf21a1c1a496f5138e08ac0d281f101b2513424088db26fe0d1c12e95ab07d908ae49289ef16fa2e4c5db820314b61204a8783231759082643982050046007424789252b4a05fc9c1959d244230646028a150a12317c5f480a5090217a484e8fa8840b007409e83df019608744398bcb1b52380c62481c50902) (ReplayFast.packedGroup 6 0x22a68ea8cf923f9229e3c58fbc9147007420f825a87470e8c82944c19166150426043a387460c1c1818ff691433d7c1818f7a912b343c2318ce2911f0c3417f900a9117420483f87a320f92216011801c8d8b1b148154881a20243c41838fdc90fb1aa4438d54b297e072c178485d8e1e212e412825a906b0584b1b48258092076a3c0c6310c5a17d43c0482183b6552c021844484a3094440347558d521d5240fc70f0092096a402d1cd24460c1c818417da2ba05f41838804902744e4803830f2391204638594ea900f3f0c7df83031f8d20161818ff48ffb5d6c3b38d410e1653a23aac44503c11b863859306862f1b8418b88650c3218bc3aa47f38cd6114433642f3927a204417947e78ed21c3c2e847dfa00e406417f902a83bf077c2bdc7df061a0c1c2bd88192365077e0ef8f9906022e348eb47df8fbe406417f90068fbf1f7c40c87e385fe408a3efc81920211b1680383031fd519b6335866d0d8a0bc23ebc6e9255d05f60be90108f6f1da43db47d38c8200722dec0790b7910a61ff84288f930834a5a47c5838e2542377c4a9000103b637780ec85cf0c1417345b1860a3f9a2b4c4170ad1106e2db841a85bb0d8416e40f58b6203d23e1cc0321a5052e2d1814a8e7b043439e47c180821f220d2c23f0349121e243801c8d5b1ab400e47b785ea00723d9c2410f7e0fb2357c4450d110bce35782f2811f0cbc04742dd8b860b720e9c80503a50b2616490f4845316bc11444bf882e12fa3cacdf92ded16f62de80ca8f1731bc5e08b4701c62dfa137c6b501a103ee07d8b1f150e09bc614478782064c9c5068ca48f0b2f5c6018bd08f0301ac015477f8a2614647bb83031eb5045e5a990d881db119c0764101822e0402368c16902b600aa102c6d1040a0c3483846d1840a43f418790d68707056c0b4827c80174ba44898383070a002c36882e88abb15cc80f42fd9cd61a22147cee10d11052e4eb814a834b1c7c0d2418f8e1653a4a75901b0ed2409417e87a10762408c31183ad032106062c4855c81630d8434d850b0206063c2a985cf030202c402c828e8efb21cc648477984062e642678b9a8eef115c6cd473d821e042478b4117821a1cf2080d715022e0402363c5bb1c190f361e683d712c6356c29442e7807202b488488ab114e4a94974924b0d8e0b9a06fc57501bd1dce0d7812d045d0fbe40583ee8b67197c2f040698b6601a41e545b38b7e170c5d040698ee616ccb6880688ee7385cb6885b28ee3068c11745b38b6638742db8ba08b67172c2d98b9c8e9321ec6f8474788ae219239ec9d72e2a0414810472f8e1e538a396c5dd0d36155238cc70f0a911c4e21384a3105515562bc870f0aaa538a383c51d0e0d1be68fc903306024742379d39b0ba11bc60b989ce8b270cc459942fb85f6164a127c2fb049d15b617d856c831b0bec0c6454985f615221f2c2fb20ad0d0e17d834284eb0bec1f241bd85f606f200cc2fb04e9000e00c800283eb0bec0fa4437886e000a376d4950005007600e8002862f0bec18b46e985f62332004c2fb0011060617d81808dc70bec88f46e185f64caa19fc2fb067d121e17d84868db70beca8546d585f629ea073c2fb01cd1b2e17d8b628a5314a400146c985f63b12293c5270005067617d819c8d870bec68c46ad85f6319a34cc2fb1a551a5e17d892e8d2b0bec996441d85f61072348c2fb17f11a3e17d8c5c8d170bec50f44bf85f612fa33dc2fb1a3919b617d87708cd70bec3b9464585f64262320c2fb132518de17d957e8c470beca86461d85f6538230cc2fb28c1093617d824c8c1b0bec96443f787ee000a302c779000517563bb800286330c640014315862a000a177c2ef0005096e17d825a86eb0bec1ba437785f60dda178c2fb05e10de617d83788ba30bec3c542f785f60bda17ac2fb05e917363bf80028b831df400142ed85da000a2dcc70d0fda1a622dacff90005167e23a88dd13391656a61814d138a19ac49c4593996a1c2c4d183e31ad916360cc88da8b0359846ca45698a3a20ba1aed0c3060e3f4a14ecc1b08c6313209cc031003a000c17e876918cd00c600e85690e26096c00983a70762000c0ed966b044a0bc4000803104f601be037901705fe4012037c30d060e46c2018c01d0ad21f941d881db0e26096c501966b22a208942c081392a16000400982f1005a15040018239087209ec2b5829d14262fa459a806f06ba46cc8619003006204fc05f8792853b00742b487132a160ec40ed82250002096c009966b05e2000c2a087e522a2160409c843904f615ac14e9003200e0a8443c8bea853b00742b487132a160ec40ed82250002096c009966b05e2000c2a087e522a2160409c843904f615ac18691b3218600c445f88a3053a45d209cc1391831160600e85690e26542c1d881db044a000412d80132cd60bc42a0800304f606460c8856b8ad60c3417f8f148323064418683070b01064662882ff200e06447e84581a3660644861457ba0460c1c8de456b8ad63c5a2b6c75911aa55fa2b5c3071ee115a600e870f04b60124441454187560eb4441422b8c8e08ac8648adb060243142fe91d2849f23543c3422b8456093c511453d932e21f20d2c76f07d9006600c81a481e7006407941878032061a140c019050107f600c81fc8a7300648a74537803219b2068c01901a1))) (q (ReplayFast.packedGroup 6 0x17ac42783f70be21c5c002823700e23bbc76b8ef11df239947728e8709861bf43dd8439015a00ec2358931125a245c4a389b311324ba4005838909b21f343b0875f05c605040a185f90ff219cc18f831d273101c620c83a5034a0ec411d85f307ee01fc1d580710c5e18c41f5801d010e1d041464087803a18bc312882f051901c620c81a50be208ec2f983f7009218b431287250705001e0d280070be20012003c62f0c6210641d583a501920fac1de836d034a01fc1d8804904760b7c03880071dde3be477287bb087208d41c28a8325e63bdc48082e480e33b8c76c8ed50872002ca52400788320e9416f862f0c620eac06483eb034a01fc1d880490a1608ec3168625054201c42a2853f010e001c1ea407185be18bc31883eb0d0219f42fa8a830e4a4c2405e828100e10a8631783bd003a012411d85ef0c4a129c1c78eed054220bc77482a32a450a8616f862f0c620fac340867d0bea2a0c3928eeb26121d7405e828105410e3e253843900164c7a064c38f019200121c7c1a50be108d631686250a8a14fc043805d20b23a9a064c23b019210641d583b1074a069403f836d046a18b431288ff0a8a57aca8042a19cda3a5415089c280e33bec7448e711e023a6401d80ad054201c444f838e8707151429f808702c20f5211ac01d0c5e189411a882f05120a360b080fa851318bc312882f0cfe1a0416f845d0bde3bbc76b8ef91dea3b9475c8439051a338467387cb19c908d600e8a83051614ec1448e871dae3bc477c8ee51d723bdc05684c30dfa1eec3ae8235120a01c2144c3b507060a241ff8e7e870719fc34082df08ba3b5475a843907050ffe33f868105be117425382891d6e3af475f84390ac63772144c4a7063a0a2466243e58e0a07821daced91e021eac77e428b87ca0ed476c8e891d7639c41458f0087cb3a1c76b8eb91cde3bdc145c0ad051626ba1dac01d07ca0ed474243e58cfe1a0416f845d08720f942538eb507050f9666e8daf1d6a0f041508e66876b3b547368eb71dd60444253849e8707333c6d783ff02c2302a1b6c319034b10641d283b1075618b431281a506da2c442a2436d8e1212fa0d2c419103e18bc31281a50c5a15140c7800501920954157836d0b1d06960c780050be61c240d283e286db53ac39842c986ca33ca091c36506ce33b2043c6810cfa17d4043812302ff02f401540c98d0219d40f183a5075605fc1d8823b0be618b4312870f103e03242a2848d097e1da4102c18f00090326317817f07620eac40f92cd01ee05841d280490bb2176c2af850b047617d416483d501162c4401580a9031e00141c18a25109e08140648edb1dc63b5c76a8ee10dfa00ec3dd881709ae25243e640c9861a3bec7818e990dfa041c06442058c5e18c41f58e8d1d0e3a0c7428e7f1d160f0440b83611715063e0c78e8905fe3a0a0c7c30706023b620bfc0f70bb208ec34085f30c5e189400e83310a523fa41d583b102fe20bc6ca417f8e82365207bc67d0cea15e204bc17d01fa025c128878b1f32206482e409781fa03dc40c878b100e0c1c472403d807e1dd400e86ad012e00f207bc6c5060e204a039c8dd227a0c3c45f403f803a00fc039975b2bee05fa039c03f047e007407b86ab00e61edc00d8013088e0ec40bfccb50c8101ce01f801d0ed203dc03986ab29d21c2c25c8cb5090e05fa0a2c8af0cad03de039803f0ed200741f285d10e1e1c2c25c8487076901ce20f836d00e61aac07b83af196503de3e9803e80e700fc00e8641003a03dc03984b3040901ce203801d01ee00fc3b485d10e16334c381836d028a11a4112821d044201cc0c74469803a03dc1024145841e0512203c7b7007d0db600e803f02725d6a0c7c0b52e021b8c4788b5f1a06333462b80c5116104e69f486ab2cd6078c340869681ef00fc3b4801d0e1e00c42e8403f911e007407b88b3007e400c38794eb0f52233207bc18f007e223c45988df003a0ec41d381db04420894a16870f061a5d6ca7494eb0d5604e43b381e3083e072c1b68d49080e03da1b6d1bb039e50041b6440784fe17a46a4808b00c6101a0c7c88f1166237c1d881db044a000201fc88f1166237c00e83b103b6089401f82ff000100fe474888f1166237c00e83b127d20e9c24d901b1fa6405c21c975b109e43ec2348be1126200fc461818f02a523a600e888f1166237c1d881db044a0c1c00048df911e22cc387801d11be5d6ca7486ab11d223ac18383011db24bdc0eb90fc91d70074bad888f11be22cc38794e90d5623ac74192f703ae3f6a475c01d111e22cc46f870f11d25d6ca7486ab05fe3a2497b81d71fbd23a600e975b111e237c459870f29d21aac00292f703ae3f6444788b311be0074bad86ab0e1e53a400292f703ae43bc18690f286a70d4c183830123fd237e00e93e912965d6a447c01d111e076c46f83b12a8a5d6a472c30f20b5237e447888491bb268418388be911f12d401e975b003920565f08301061a474a103c88f040d101e459801d061a0c1c204806f237e45d438e840688130c3418391b2880f00742b5849b078249544798927080e10240c888150762191a468cbe105fe4032466c8cd20251f8e80887e32071233681282ff2075232e37c888f203922fe4d0900b06063fba458c34d20d522be74183091cf922ae8fe830f22950ed61da8449078d) (q (ReplayFast.packedGroup 6 0x382a139c4a10001093e401865b106108d69f492f0845b115c431422790620ebc4144215842a11c4647847f1b7908562388de4812f089401f801d042a4c1c34d80970d7e56d43128629023e1c3c11388690c3a008a113c01d096208663f988b2842b00fc04b801d01321c2c10a83c50cf61a6c35f8629012e107cada948f003a4d94320899b0981085600e97770966050e13a85490a6d025e1138215123a007432081430e061c3c01f8219003a026411292e10b9e025a10ac22d291e00fa0a1c91d0432007404c81430d3a4d94369803f0c82235450e84032bfe12d49a685cf1ec6085445382351fc5085610a824b803a2dac11ac8191101085600e878b20a20c1c825419f9f8a3f1c17f8fc28287007408fd4e30a9254c208bc2250975026692681170ff6050c04c819f0fd20854233811f0cb6045c3fd842106f5085636f857d0a5d07f63ce8466834b0b3c1954117822e067e32d87ff2182050c04c94ef1a9a1f5428841178cb6050c13e819f046a09cc21281a5022e1da412741a58ed2353441e8b911321045e11a8273084a067c32d827d0d763ec43ff924d0ff60264418849114ee0a042f185730ade3db422881fd0e4a1d0ca4481f929da02940d28117217e3cec3d48f2c834b029410a81a516aa2cec5a88b5705722d3210ac477095612a48a2938522fd06967f081a509524514841821522fe3dfc12591f085030264248865b0ffe20c446a84c70176485c8754273828609cc1d893e884e70264139865b0ffe20c40a190eb11f61d8c233427d8cf22a3c8754273875a050a0cfc65b028602641f18257033e0eb41f1865b0286026412b819f0ec608d413987e51a9909ce212824f875e48b211ac65b0ffe43040a187e5068505160a28657061a0c3c7574215a3ee12ac912418f8a9a038c2d493d4828755b421381432e82063c98090ea831f050cba0818f0cb619e47d888490d0e19fc0a1956d2e824c1c04c84b31a9a1c0c36492f5079a52240fc8498834b12ac897418fa60258320a1c65b260e23546a640998cb6026446a8bef1a990266ba489590cb60c8404c411f884e0dea064c4610651026632d84d129da49344ac87ff013221d458389f51476286c69b8aee813327845698a27140a0a9c563408f811e026410a8b2a811f023c00e80991655023e592834f023e050c595808f249a0322047cb3502862cac0478b390002118c594892510f22cda0a1c49b06f1047e5908b25011e2ce408f8b2909020b84231833d1256241c0a18b2b10ee47e48da8ed9166a1a7c3f94143811e2ce45948463164a0b8418882430fa622ca08fc09916562494064cb37011e0aea04cc08f10ea2ce2047d3e1166e023c43d8b2a811f023c9f08b36811f023ca188b29164a5b145908cbf164e05ec41e89d110f22cd4983870b0fba00fc3ba8457049e218c596848914962cc2047c01d1656023c43f8b34811f20f400e8b2b13a2164c9838b21066217542e08b2f08ae21ec9b28b3727921f542d18b250a222cc43e1854d02924f540e2817b1652124c593403b8fca105c27a402f88320c641d8867f0cea00ec017876310b21cba01dc6810cea0782017c23b1622012418c881f055600bc01d800b035618bc33f886a80171a0433e800a80770aac16183190c5a18bc2c7861d0e6100be1d283b10d0219fc33a845d10b22892005c0bd0f01001e064800b109e001c02685ef1a7e08ec31786310cea1894047860d003a00ec2b9802f000a050c29a809907620e94417818f05120fac08f80fa831f1a042fa867500ba00acb7683e50cea047e0d3811e8287023c003802f000a17bc69f823b0c1a17cc294857300761a0431686250a8e2a0c3928fe90c5e18c41d283eb0515026600385ef1a7e1a047f4403b8076001a047c0070bde34fc04780990586021c1bc807e813301fc005884f144a0812047c419000e17bc3168625073218bc00e83b1259a001c0a1800b009a17bc69f86810bea19d404782050132021c16d808b04fa49ac0f094cf044a000442883690f163a7a0a1c5ef000e34fc316862505620abc35b4141ad0e34845d2400b870e0324005411facf63652064c0070bde34fc34092b2813318b42f78625000e0e6430682050e8a163a047c0c91dad002e00583a50831021e31686250bb6588a038cdbf07fa30aa005c5ef000e34fc005834900e215cc043808f01323bd43d88ef28133002c1a48071010e023c00e807f0c5e189441780fb02c20eda047c5f1000a17bc0038d3f047617cc294860521a22a0c246872505160eda043c5ef000e34fc03885f1047617cc2948573066200740058349009a1a042fa862d0c5e18c433a862507d609cc39282710056151cb768087023e023a043d68705922e92038c007076e0534317860d00160d2402685ef1a7e1c5426685f50c5a18c43128573031e00142c787450a8e0fec04c82af04fa0fac398926b010e032403883c11dce0c3474240c99dde0c3474340879cfe0c3475d40718a920d7c1b08203170a2e0c1918de92bb9002e00385ef0c5a18941cc80070016183413f850b1dc63b5c76a87bb031e00142c787170e8a3b8440b86f70e7e26c43e6400b8bde34fc340867f003a0cc401d8ed71db23b542f8800508ba10e46f3846b00fe24b467383f3001500ee2f7862d0c4a0e62003c00706da069420c83a507620eac285823b0be6) (ReplayFast.packedGroup 6 0xe3443c829d1b5a2f3c6588649032a29c4728411dad06031408e426f90f236d2018c03f007a150413d84250061095611d83b1074e09ba018c03104a6095411d86a7107a1ee442c87750fba0ec422b83ed10c623ec244872b05b6078c223868501162ada212c03d04f6150427d427b84f6437c01ec03d08474f84011417d8aae5892039d23923ca0c0c8b8402388460cc445980230262110403987ad02f901ce21188b306621dd43e286a7107a008c092877b11f6100c292926b065a1b94b20807288470cc41bc88b280e71264548807287e720f41f94421a38a078c22387cf2bca139433243f387e6074220bc5b71e8909c6283863900ce1cc211ec23d04e21352203c02f0e1e0cfc13943ff839a4bdc3bb42f38b4a153427985ed0d26133c1794245a52a5bc20ddc0330a7a238412240e58a2a158c0dd88ee80ab01541a080e487f7088c00043f985c20d3c32091b487e7523c4089304804b187430c872b00490aee15d94e487df212418b4309876222cc3b483e50c890aee15d8309061a3fca1f2c3b11166215c1cbc145067d098668694cd003a0ddc110803128620e5a10acd950fde098464783e50dce38a46ca883d0ec61f4443182151c4909863e38add1c52365441e86ab04c21f442658e250522172c5f8814d11e90f966ca8add08ae0fbc1f287f11c490fbe0b9826118510f96714863d1b2a20f4432846f10c62b743ee84891b165c24b9942619c52365456e883d0d562164385826302ce1f746478e250c7a085443184891b160984b994215991e2b7441e86ab10b21c2c31788091016115c1fc8dbd25ee213470c817b037e08542df8ae887ab32347068e1d0572378a1e6c44918d249821e0c04b2e7d0ed609885e88733224cb50438f813636520c3c76f030d0e2618c82c306e90e1e8fe8d3324010e16314940c870701e414142738ed2538a12cd4771eb909366ce85af1b1d086e12c812b1a7903ce2638d5681374e0c42286870cf2264404c87ff2e225834126801d00022c5c1c1809b04e61bbc09e846104360c640f081e3029a0df443f8c4b2dea056c113862b0c76197c07987c92d1232ba10dc099049a000404d84ab04e61bbc8f7960d270621144c8801d162e0e0c9039711027a118434387ff10fe109c99f873b1c7e355cad583af1fd104f643f8d5c813758349c1884501322644126801d162e0e0c3438679243a58349c1884501322644126801d162e0e0c34386830cf21dac3ff821b03c2078c1be86112dea056c113862b0cbe03cc098812501362be409e40f3845e5af41bd940901e6109c1e482d886fb06a48bc421bac1a4e0c42280991322093400e8b1707061a1c34186792e22078c45991c70436168c04d83d9070a142210dd3830d0e19e412681e3029a0784b0688450132264400e8b17070600043b587ff2e220df43e4821b0c22089c32f838710a2214c1c48bf115e90e266138c8d1c4638340b98939139e0fc4036807d097a4cfa1c3ce2b1bce32446158e27038a05cc5748bf108fe1f1c9018dbe86fb583412688b327061a1c33c81e3108a02644c8801d162e0e0c1be8d4b0b9a14a424485e706260e161d78d5686fb5834b8891c72706211404c8991049a007458b83830d06026c97c837c87071c0c256409b8b36026c244437d81322644126801d0b0a47ec99f424da70658343b5899101321cbc1a18ab108461ffc1a190c10cc6583434593830ed619146ab86792eb61a1c341954b083a023490193df267e0934098837c849b22cc12688f085ab0b547d4923f0a2e490a16ac2d51f4e146492042d58a2a0b521b6c7db0fda0fb21b4c5ef0d461fca0cfc19f20ee0c1c8424353a3760c1c810433d86a61f8a195c32b067a0c3418390ee867b5d7c87e432baeba3f6a191ce7b1d4a0c3475440b98172004c3448321000e179c98d43218ae215cc4498213000e4d9a103c6f9040e232a18fc4310e52318218ecbd317a9087e10d821e830716fc3634141839a1aa4295411ba3e247d428b8f7e81271ffc08181411b1a38ac2e58ae10c22389c31e868d2baa32440e392b718564e740ba941b130a261c679927112aa3e54213811b01a6037471080931c2202540a681e30cee1aa42f48e1b0b3613c44844093884e1ffc32f92cd0e9a49ac27e871b0f8e1f6424485ff24d2352493684cd0cfa15fc0498182823738ac2e5868d273a263445e898524e218f4081811b0b8e01b4708865f259a1d343e3819b0bfe053426681e30d5215fa154c127131d06160c283ee842f085c15442c982ea0252035c69f044652fc0f086810d0e01ac18788250d3e088ca5f809f03c21a04035832f088a0c7409980630d0e0c3cb2683a507560b2218ec22300d61a7c0f094bf0d021a1c187964d07560e9494994ed13f2027c164431188de37ac548430fa12e1092035c69f04460784343809f297e59348e2830f00d61b74375878306220ebc9824311847a0904164430f8446561a172c6ff0e02491a164c4d10c5257c4b34406b84461a7c0ee81e1088a58f47928687013e52fc26886c10c4e18ac097812900d60f2455c92ec80e701cc4d042bb91564082158c5b70b92382a157d26710ca0a9e3b18456843f087c5d1415f8eaa057c0ed42a38ec6119210fc21f10f22e82150c80f05210a3653a83f68517205446842898c6622b2140ce1301b6321a13ece090b56))))) (q (q (q (ReplayFast.packedGroup 6 0xcec7014193a7c23972096c08d10f604b49f08e4c825b18fc41e86ab10b21f1c43d86ef14aa143c4b98897032e064c9ca812d00fa4eac7518748832f20f43558859189230f450891210f3a0a8a096c63f0326065c9ca8b6100f205c463b8dcd0cde2e2207fc08d0d5621ec04680ff27c22c4a07fc08d107a0a5c3778859041e21ec07f960103d217a40e990bd218e432c0968f3d0a2e433c411840283a720f442c870b052e000418483a90a4e1e7424485890546095c34481d31c06075c0f241e9907a2164377829703d1083e2f081e9a3e60ebc86640ff811a20f442c870b068e0bec29380ff0f7e0ea424485e1219903fe04682fb0baa0d1c293883d10b21c2c07f81cd189e07a40f8c79d0a4907a62f08edf1721073e098812903ba16820cac681212d00ee213803a82df00741ba413f882603b2078c01d185638ac64881c5070103b600e8498812f184457a408d803a36546a6801d1b2a1ffc0468d9b012e496ca994097803a36543ff808d1b362c5c3cd879d01da0fb4558801d012e0e3c04683df1b2a1ffc6cd879b162e1e7423380ed0e2653fc99f83ed092a189c312882700621dc409f870f0436161204bc01d1b2a1ffc0468d9b0f362c5c3ce846701da1c4c1f6838f0c4e168c04b882b00621c3c07883b92986112433b88b302af06ac2cd40f1803a02346ca81cd151a0f7c4dd933f04be1ffc6cd94ff10920e8422e961101e20d8c3d6918881e300742df8eca812f00746ca87ff1b361e743cd80ed162e1c0c1f6408d803a365432f808d1c5e073c31587ff071e54cc38187e9240619bc24c408d803a365432f865501e2025c3ff8ecb000254cc38787030fd20234901933f02de055c428917324920a1c14f91af29be3eda0b7d16d248a0a1c14f91a929be3eb20abc01d1b2a195432f8ad51d92133c0ab40f19a7e504427394470f2213a41dc86d92406345a04bc01d1b2a593c078809682af21fc71f414390fe312a09fc01d1b2a197c2f087ff1b361e743cd838f092a0f7cb278b1701da119c2448713267e53fc55885870e1e00c43b9813111e103c600e8d950cbe178458b879b0f3a119cb27862b071e217c3378499279a480c3818488812f00746ca87ff071e43ac6cd80970c4e16cc00e884702de03c424c841315621e0a090cb6912e1025e00e8d4d1b2900fe00e8649192205ccb844031803a36540188827162e109c6a687030686181401f884911f6132201fc01d1b2a00c44138d4d08260e3c8e18498806300746ca87ff07e2355c76888290cc6109c20989bb003a4cfc6ca8aaf00620dcc01f88730d1a38444cc8c2a807f00740008e0d1c561cec428912480630a5c43a887f189638fc0ba807d0e7608a487f8f531cb20294097812103ba166a016c6d72e71007604b802d28760074016803f0d5200c42248453062d00c6016803f006222cc42481cd053212d4aa5411787ca59aa04dc82b106220042334031827e050c01695ef003a050c016813f0062045c1f7802d03b2026c11a84b3076d00c60a1802d074e0ec41d68031028656e40164143844a045e08b885d0039045e08b813f812e122c016411f860e46fa08ec68910aa1b2208bc11d022e026ca1d411d805a045e20f8116817f429c3d090a4813700b41d3809b19661a9c01f409b805a026c01f839f074a0e2c1c8801d09720f34225844d040a02f606f88930f9d026e1d2809b005a289405f80bc81ff212415740bf839a00b205ec70f297a00bc364801c813712d40ed403183b612d411a402d803a00fc354809b0e1e00b41a48b11005e4d840008031017e02f407f82c30d921c640df8687038e04740a1811f21d6248a08fc09b0e1e00c400e813f0062026c387802d017e2c440009361003a00bc01f86a901fe1b240e381bf04764d0c05e82c30e3228943438349023a050c0ab819503920074365803f2d7e43ac08f839d06d62a4c03c844282af00748758537053a12d41254143803a026c38780010062118c09fc34306dd04761d9811d08c60be463f8d7b02e607a446d88b91e9237b41b5811e823b38146578dab09020b8406c81b72d9238fc3cb96d11cb103fe04d870f005a00c400e884b096a050a05fc01d14060dc412d40bd8062026c016802f0e1e00fc354801d0d921c6434390eb266500b601680318fa600c201bc72f144a1d943b382050d1100b604d870f007e157c00e8001006e12e420f839f075a0eac451860d0d6a00b4178828b00de191c11587bb10a2136a01bc09b017a0874000870f007e00742598037103e1b6c35a82f103220ecc247872f0686105483495f9053a45eca664037803a1904102848f0136094c05e84b304420004387823b007e1aa436583430d9241a41b793330392075c222834d05c2118c1ce804f2186400c0378bfd006e02fc1378239027e17dc0ab8b190f2502f600e90e510b9026e3e988b3003a190401f827b0d52007404d841f0dd21b2c13a8885096a050c36b870b078e0eecb5f8cbd101624340eb857d0d061b4420e85910179026e4428001007e09ec00e84b5096e087408e83b3112a07c4231801d01361ba407f8e63080a1ce440241f181360dba08ec873007e09ec25a809b0002083c110821d0692007443c8261053a2f3c6588077023a07c2137c001041e087400e848f071a21bc231829d1afa2e541378c810c9206545388df4871b) (q (ReplayFast.packedGroup 6 0x4eda070c01d004e00ec58b803f012e03c4049cd570e8203cc29483a127e9023600e80270076025c0d4814d007e1ffc1c7800101fe024c39988291da218ec070842708260eac99f812d027a118404687c50d9e266c4788995116504b600e858110ea023207fc01d0076025c013803f071e2c5c2e68aaf0e4618b435487ff07561154297959b02fa07544594093812e06a40a6803f012603c630880e18096009c2e684ec812700ec01386a11d9252140494097829a00fc01d87ff105a1e34415929d0c4e18ec32f8733078201f4764809390ea007414b8027071e050c04687c5092e07ec0708a8d137651fc46488cf1f2a4e2c4d489870126172c68a4093804e38fc2e488d30f6a350c72c408d803a050c3778027045e4cc443f8e3f195e39642d78173272a13cc7ca93d701c62a3203ec01d071e11bc013837300d238ac6158e110b8a2fc468a898712aa3e54531807901c21f1404680f11bcd01a600e80270002214c428860312da25cc9c5889700d208bc99883d917e238346468e1d186a2a32034c01d071e009c3e2849701c20f2c4dd8bf11c1a0b24613403f803a00ec1c78b17004e00043e386050b9a1aa401f90eb0a5e1a0c343884527d2552c0a680ff00d2214c30883b1075e0dcc0b085090c1609ac2d182a917e23834049801d0b462fc4646803b004e08bc5538131097a4cfc613807d0de101a600e803b21d64fa40a68b170a5e1ffc1f187c7071e01a404b865f0a12131c19284ff034609c41eb8cc0812f007401d8e2b029a1f1c70885c517e2025a034c01d007638ac58b852f07c60e3c01387c5041607e40708069151a30ac1928bf11c222bd415287070a065c8a07fc01d004e173401d803f21d61a1caa593e9029a1a0c58b852f0ffe366c35487c7071e11bc00086ef027a118430896f5075e0584764850902864d9ca4285a305522fc4b448caf01271f14a8d85e6807f0074013860500760e3c58b878f10be00fc049829710ea03fc72c812d1c0a119c5468193038e32bc24c82b908260c4c71f4193803a00ec1c780270c0a024c3c7885f007e0a5c43a80ff1cb204b43ec8a8d162e119c3958c2d0ffe552c7f4837d07520ebc1138143062657c471f8499054a1f14070412d803a0e3c23780270b022a340e683df2e4e32bc07189bb07525b5c2c6845c81ff007401d8b1703f9024e00e803b004e181458b81fd003a009c302879f00762a3401f8e1d012632340008e2b10a60e3c308837301fe5c9c24c841306260f5207fc01d0f8e05341d781610626309c706819b2c4230d2049c01d007e00ec01386050b9a2c5c8e187c5038e082c0708fe9151a309c1d787d908ce0c4c2448e0d054a387201fc01d00760e3c42f802710e621fc01f8c910f8a4eac0708093137500fe00e88730076009c3028b17007e07f4b91403f803a21fc439803b03ce0e3c3c7846f09c603848c78c2b007e2a32046c01d004e116443f877c8077009c19880270fca510401d8883103e190401e40278326009c096887b011a393441e86ab10b21c2c07f8cad032e1f740ca4197804e04b443d808d00020bec22f8e02832b20f458985270baa122422b8da91cae16a40a4854d01c607149ea8e0302f6392a07fc027025a023441e86ab10b21c2c43d8b131c9a0a5c07f81c7030e36a471d8bcb0f721f74b7a85c3091230b4b508e570bca150c06e806d2ee649da096c87f004f007404686ab107a2164013819310f20852013c01d1c2e2b6404686ab01fe20f442c870b032604b464681951c3a16a42a681970ec6115c9b281ad0cc206d49b887dd17be463c0138532836b007410f80db27aa18840bd94131b760714b4d41ad803a1aac41e88590e162b643b184570a9a16a46468c2702e64f540718d88832f007470b81951c3a15340968c8d032638a404686ab107a21643858ad90002507c1f1886307fe5904293818708de1fdc6f18dbb037e1ee471185ed0d26065c8c78c27035a05ec9d9843d11b210ec96e4197803a04641484195803a04b404686ab107a21643858ad9032a507c1f183ff1571065600e86ab107a21643858ad9032904b600e808d0d5620f442c870b15b2071c0968187032b1d8c0f8418787c6218c97b8456825b007456c808d0d5620f442c870b1b124eac6dd812d1bc611f40c98e290ff2385c0008e1d0f2e098c2658c27035a0a440ba835b01ba49dc4b3896b123e242ca27412d9aca12540c38b1c81ff00740c980ff011a20f43558859042a21e40964183803a0852096c01d01fe064c714808d107a1aac201812d0fa2388a096c01d107a1aac42c870b0f8e383439b864b1c2e060c56c85f70d26133c4a18a552c0249147848e1d12e249c42f4929712be26a44df81030a36159c278861f0a96153c40d8689255a0fc40968527039e06540ef412d803a3c24922878f29d616444a287b5215a36248f18355233503fe43f808d107a21ec09687d101fd04b604693e1036a393207fc87b011a20f400080ff029a04b435588590f8e1c2c9f08e4d1cba2c4c0cb869314aa25c4b35895f1c06159c22f854d0a4e1f742448e5683274f84046412d90f604b404640ff90f6023407f812da7c238f207fc08d2c0221ec37780ff025a064c9f081979c9a133c72e4193a4560ed4881412d811a20f435588590f8e21ec0c9812d27c2393452a896d258a098cb9784110e92) (ReplayFast.packedGroup 6 0x164c72340e1862653b4047826b07ea0d7c0708b9508be0ca404f8b4681c30c4ca76808f02ea1a7c4f8826b039a21240fa8b4710ea2f3c983870b05f623545bf8187098a009c0708bc086272f2c43f826a85df0bbc176839486231c1c27642e188be0b841a591b4854f4c1c3859365054e4a3200ec01d21d90c1e00e831c85f300741c442f5803a10aa091c01d02450b7e00e83108537007414d4281803a0a02150c01d054102c600e80b0859300743bc40fb803a03ea04ec01d01390afe00e83d88573007458d42b3803a2a42158c01d15710abe00e93ac855b00745f142a9803a59a2151c01d13c10a7e00e8a26853b00741bd4299803a0de2117c01d045d0a5e00e8dbe852300746754287803a384a13ec01d190d09ee00e8e1884f300745674271803a2b2a137c01d159909ae00e8ba284c700745c14261803a2e3a12fc01d1735097600e8b4084af007470f4255803a3612125c01d1845091600e8dde847f00746444239803a2e7211ac01d1bc108ae00e8c24845300747124227803a3882112c01d1c4d088600e8e2c843f007470d421d803a33c210dc01d19e5086600e8c20842b0074614420f803a30aa105c01d181907f600e8be483f300746f241eb803a37720f4c01d182d079600e8aac83bf00746c641d5803a35d20e9c01d1b05073e00e8d86837b00745b941b5803a2ffa0d6c01d1b1506a600e8c8e8347007463a4197803a322a0cac01d18f9064e00e8c6a83070074648417d803a2f520b0c01d1b79055e00e8de6829315ac28b828a828715ac7c087ab1f4904fe00e8f2f1c59001e2f7800725c504f62a180268137109c04d412d92ba009a07fc8d5004d03ce2a980f1a802009a070c245186902f67d08fa9086a3e3205cc01d1395024e41e87032ca50236459802f8e1e1e0a013c06b0046009c01780990a0901ae04f8022805f009c0178023013221ec5d7801d0132009c111806b10f60fcc159402f804e00bc01194ed013221ec618402f805e008a038c47b28ad00be0b9802706ce00bc04c80b9012637bc6e189cd07ea236c064859f12d2390422f9307066202347198d912c5a01c205cc02710f60d1c0e688490d3e02640138367005e370c23c80b91c824c1c3858d91030e0364981878f11b64dfc1a282df189e0ea458040b990ea009a017c02710ea02e4011801d107a202c9ec937907be11bcb20878f005e02640138505003a4c1c04c883d01262ebc5f18d911bde023406c81c500e25b240a482e1066238ca05cc0270046026443d8e40812f0264011409390f6009a046c103011a007401387e51bde117c1bc83f91b2102363f28aeb011901f6316867d1d563c1c0ab8ede804f008c04c801d013e3214a768c1f00fa38240498071004e2e6413e81730a9a036c04b8e11107a4f54314825c812f00744368e0e804f0074707822310da009c7084093803a01f404f8c850d3e2b1c04c8e0f10da38443889307107a2e6438582791b02024c6ed81cd05f60f7c0c385d51b721e74257803f036616244ef91850201024e00e807d1c12027c64280991c1e1c445cc8d8101b20d6c13c886d1c224c1c56381c50902591c062808d8baa149c3ce84d480fb01f404f80878b9e154c8e294ef0bf6189c156407d803a027c64294ed183e47145cc8173158e01c415880db0132383c327807d06c2021c41e877b0eea115c9b286d309be4f54237878f134a19c40f587b511b620649bf89c5029a2c046ed8ac31b01021e00e8099257a383a03ec01d0132383c19892bc80531f94213802880e301f40388e3680fb007443d8e0a80e301c404c8e3480e31acc0114069803a01c201fc7b3081900ee8089047135e3ffa018c01d00d500be111802787e601aa012cdab29da3022011c01d004e00c46ca8025084620f43bd87750046115c9b286a710b20cc401f803b06ea0aac15f802f038e12641298254805f00740188d95004e0cc441e86a710b2009421183a7005e06f201dc01d006236540138331107a1a9c42c80250846000401d86ef075a10243ef403b803a009c0188d95004a108c01d883d0d4e2164198800103060eb42bd403f803a00bc0188d95004e20f43538859004a108c1d880bc805f007401380311b2a0094211883d0ef61dd401184570da61a9c42c8331000218c43408257000a00bc1d383ad189e1cac17f8a4107d63ad417091aa804b007401d80311b2a009c3bd87750046115c36993650d4e0cc433586411eda113c1b482f5004a05141ba8379010e29740988f1c804b00740188d95004e0cc441e87750ef6008c22b82f500261b4c35393650c82113c26288590cd63db4012803b075a096c190802f01720b6c5538322807700740188d95107a23ec01387750d4e216426a8023803a08ec11f8022806300fc381803100760d0a01fc01d00761ffc018838f004e1aa401f882b10520d0c21386250e1e0dd410c403f807600c43f483428063007401d838f004e00fc0188069003a3fa40e3972724061262034c01d006200fc01d87ff071e009c9f490eb00fa20b432f806880fb3fa40e39727027d01a61dd807f26d500c600e803f007601a4018882b071e2c5c01386a92a96470ca5f86870c0a173447d83ed003a4f3424c4069803a053401f803b162e009c04b83f10352024c04680e10d420dcca42806900fa38ac6158e110f5a345462d89870a2e))) (q (ReplayFast.packedGroup 6 0x1460818298807b53ac01e85488013018400e80e7026e00b405390351402018405090370a2a009c381805101a63a240b7837f04fe1d347fd80810012226ca69903a81cf04c47ef40b584fe05ba016c0a700c2050c0168239014100b60168137014e40d40f990390a2e039c013402d828e04dc030818d03ea0b0c1bb81f300c2029c09b8147031a07d401682c306ee059c000c65f016a00020b3c167000100b616183770e1e1d6401682890e5e1f943cc8129026241420fac0a700c202841038143025207d2103c70f004e0a6408181290bb64284852906f230a53ac1c992e720f5063609b870f028e029c0308105003a081c12680a10262063401385db29d6439c130834106664762130c10505262daa0c6c061003a029c0c680a0849b04dc082801d049a07ce030870f0586039c0f98288849b04dc082801d00c208e61618213800215b432d80b4840f01845128207080d0636098825c82cf0b0c3ac8b7b0bbe19643ab414780c20aac0b741378286051c5e280a700c204dc17c80a0828f1da40a381670d29051e03080a70142050c098814682cf39c4103833e828f0184000948f2eb657dc0c6930482870a64030413782623d32053c061014e0a6208ed3cb1f41029e053804b07f6076a053c137014e0474274413787f6276209ac3fb0269049e2e48fa1024e17248514127821a041481b40ef8a8a009a05acd5317f65d6a059c3610b9247f2053d5690001018605a88b300c202cca9280b3004e02d4053833d04720ab428b81428167018407380b2814f018405980a701cf177c00040a780c202d405980a7024e0caa053c061014a029c35c8000814f02cc05a806111661c3c053826d04c1029e05a88b3014e1c3c07393112241039e05a88b3014e0cbc1638500814f018405981f32eb5018605a88b3016604dc05380e7028e084c97180610c221f5a030c57111521dd403088b325c6059c2bb832f26ea1954303842080c322cc9718027009a1c3c102832f01de018403283112c2e194415f92ad1ab20b842e2824c8427051c073857704c602ca0a3c0b501ce02cc45981470e5a00020a3c0b301ce02d40a3826b004d039e073975a828f22a47f882ad0a2a050e78c83011ee9039e05380e7016a22a40a38213004e3fc40a18515055b40d418091d285131b0c3a942138166098c103c69d0001057635586ae828f02d445992ef275e34fa053c0b3026e02d4459870f040a0cbc050804d040e4bbc69f83850ca60f4c0538289055a231c0a3815d016e084a156c2072eb50a2633c8765090a1bca103c0a1016a22cc05985770002098c2fd92e281fb0acc0768206816b02cc3b480fd0512028409b870d016a53a413982f10ae24ab40038656854739c477d85171dfd0a8642481cd01bd0a263b480b300021774a7486e12eb509ae3538263aaba0002130d4e903e7177400040fd816603f41fd813a823b471400040fd81661c0c3b494e90bba008a059c01d1fc21a3c00e8fe104c209ac07e83390aea15bc00085d90b9e22cc19586b904c61c3c08e80b303e603e44568e150022018c12d83ad05b62074b0b4263803a000419c80fd0ae617640138263260e22cc387832f0e321ba429787d681fb03f400e8fe10d1e22ca07ec01d04c209ac07e975a84d73b640888e8881fb1c3c00e94e90eca1b0c7f0800121f61a7498292f706121f94059826b0e9e595c44381f301f909ae000801d1fc20ce404f81db0d72098c01389b505121512131c361047109867f083391f0239c478c830b06023d647ba8769016a0bdc130858b0fcd09862b792ad1449097e955802684bb3d348898517221d08e67c08e8123fd080e32c92d683ff1fcc34c41f5a14a145c85041bd9f0640740829086826703b415780d0806300c401140a582662cf400e40319a521a040de81cd0d3e1a1c18781f51a5206f4a76896f0cb200c405241f583b6209469481bd07560cbc22283a5006200740ff8b3d00c653b434f8f3f0d7e57c407d41bd839a072c0ed881f003102862a180a1004d05d6107846303d1048627787c08193145c0134021872e22ca00ec1750242032400e802110f60a8a0bac12105420322090d3e10039008601082a681c34ebc013401d812e032443d80970039023e27e8026810f19640134021a9da023c30b80e104ba05cc04393070e1620f4237869f019205d40de834f0662097c3d7812104c209ac11c80210912024c2f987db0f7e425cb0082c9246e478c21c921e82434c1c38587c707be098ca418e31137a12249c5962d0471021e983870b0f8e185c23794ed011e03240ba878f01c209740de817303ea098413582390042122404380270fb6097c39b82030b76048452a426b838a292cb15802711aa097a0fac61704ba4c1c3e380c929da023c327869f07be098c1fe958b040605cc2ca4175907a218c1f182b1109a115a070c87b019309ac4f8831329da023c06480e1172a05d424b8b4716fe05cc4ce88db12d221d45e79307107a29d43f7964109122f04525962d004e23545dc4175862627c413582a71c8d03861ef80c986261a7c4f88b8b01c203240e682ad013e05d45e78331054e4c1c2e085d50a4e115ca6183a9189e46140fa8e31091107d68f4878b1d2633fa0bac87504d503265c58b9502ea2d1c18994ed011e09ac1fa89f1055a03b406482a7179d05d613580e10626) (q (ReplayFast.packedGroup 6 0x3efc0dd8fc0823b07943d1814b02121cf4790822f00a20c5418c82b704fe047478880571e25052e3d1814b0b863cb47868f39045e014418a8319056e09fc08e8f271e520cd417341e59e46042479d411d9e2a04247954083812204747c68e7508721a246e78f78804b028c03c808308c231043cb80248107092c3cb81b480df020c037413f8afa0f2424e4135a15245a48ee8057234501a6034813e80e701cc09a813c83ab081c0a48026833f1c3c13385f0832b1c7c1f0418fabde02420c4d2e100450606111802282bf1a7c111815e82af3a4c336819e826319dcb18409180460264098887b0046024404f8c80812304c40488023157e079c43a82db1c0d02460ab8d7d012201ac0ab8c8102e606246fa8abf10160604703883d2c8203a4109818f03e237ea0c4c0930302055c703418190ea04c20abc87b026307e4170813110da055a098c131046a008c0c481950d3e202c0f28091054e024c41e86d308de07ac0ea878f05ca57ec35f86c1030218940438689064e06fc12281b705150b9601181d5012607ac983870b03ca0a9c237880b0da602440c4819502e6088c06c81ef14ea236c24489692c5a0912098c0230312065440581e5078a088c4368157012620f4369810b107e16e40f581d509121ca406c82450a9a04c2170c1f90046079443681570c2e0b6e07682a685ab088c97042c78d4a05b40f141e9891216620afc087058d042e2dc8002812300d40f4408981220224354810b02bd07a601181e9013221ec60d42c9851a008a015c043010a00aa163c0e50d790a26144807f061d0afe14687890d7a15e404385cd0096081a047c08f004d0ace0439746855b084401142ab811e166a14ec08701161aea13bc83704ed040e08197568533040c88d429382064f9207cc10301f1031e08180c6845f040c14e413b820608ba00ec13b00390a362ee801c8517175c00e412b82560072097c12f0039088e111801c85133c9400e4085810a0072073c0e7003909d622482ee84e718fc1794037805200da136d4c5027909ae6f981a884d300a41464175805205d2053c733014d00062b5800084cf00a413942638df60b92130c36705e9096e014871884b300a41fb425380525d6a128c02904e9093601486e8847300a4365421380521752106c50b09cd081e28584ec8407142c3ac40278a8e009a0fac53f004d07ce2988026837b1374013419189c2009a0c2c523004d05c63a2802682cf1d2c013415d8a5a009a0a9c653004d052627f8026828f1a7c011414380521072010c0210d2104e600c8436826317ec94785a302e24f52094c0290a4d042e0d3844681cb009c2ef801c812700a4198408b8bb2009a041c0831e3604247994083821a044c7e4406fa15240fc0828fa880bf06f402f810b02223f2202fcf1b020e3cca001c029000500f68ad91932396015c84d4029807a19040108029026200740a3812911660cf4022805f009e008c35d85fb0cb21974013940925c6144c145826680bf20f40a388b30e1e00a4022825b040a0cbc098812910b20ec4011844703b6017c02c808b0d72238c0378763028501be0a388b30e1e0cbc22b404f91520d4c18682ff201d00860a380290c46008201ec14701c900d6a7680228053051c010802300524c1c1d88138805300a40248035007a1f944414035828e008c014804d0e1e04a4a7494eb108221643f2809304a6196431b842d0a8900a60a380230e1e00042b5823b0252096c13f8029007a53a43fe884110b243ec18483a7075a0a2c0378191006a024c2858147000215ac1028131003a0574027836101062274460815306b9024e0a48166807b051c01180010ad61dd446a8027007a0614145851701260cf201ec02311aa17ec971803c804304a4010418da3c2144c28c8f7682df47948f185151ef500b62a1802702de06340168f86831b144c28c8f8482df150c0b78026830b1c342b994e88293000401392ef1ec205220b7d20d1f1214549054133826606120b3c70f1ec253a4136833c828f0a64098c1310045050e3ba8eac826f0e9405a4073800201cc2a1802723c20c0c12c4135800204d409b851522de0c0c8f141379142000209ac77f000104c611183f282531a7401140c9a0823c7c8218543019104962e98026822f19341e7860081cf08340e38d290045039608b8cb4816b073422e40a78a86009ca6285190a263cd2040c2d50279018640683d080ab1b44223403d8f9e341435485550762252a016d2090a2e4832004c203004d00060538137005a002404080b520be0414055801d01ca039c05084410e060004896803d0746015413f8212800300b405380b522be04dc07280e70882145401380090142020482f8105003a018400082ea81cf02d401680e5001204dc040905f020a0074073806081cb002409b8081005a02d482f810501ca007205ac061053202d4072c06101ca04c43b486d52eb615d443840e5810204d205ac061016a002409b8081005a0944082801d060a029c8e9870114020184072844101cf04c486a408180c24554004802d0532049486a4009814e01840048fc70102255c073408180c200247e380a70102039e05081290531020609b802d1fda3fec142805300c200247e391552012029c81a87011402020481d871d066a09a2040c70329d6152414c871f1d4215f2004c0610012) (ReplayFast.packedGroup 6 0xcbc02480a50d72017c04d851d084e1d0c233882c80bf0ae4135835b00be03f407685b514b10186914801c80ab037406c823e8093008c01d81cd0d5200042b785cd0c0a12bc04c80010c0a17342b781cd0d52039400e855f05720a8442488fb08ae0d6c0ee403b800201fc000803b2e4e024407283190be21734011952f08321ad404480930d7208eca76808b0d52007404b820305f606e402a96d300920e9c3fa82f70f7a26dc7f04049ada6012403c81fd17ce0d9c10440499f123ebc7dd8f410bfa048a01dc03b000201fc117801c807702240eb802301261ae4a76808b0002173430285f102260ec41d583a5007606542b4804901be212400e809105f60be442f82f7121d012600085cd011606542f8823b29da039400e85f30cfe0a8c29481370e56024428682fb05ed00ee024811302b600042e683ab076217c4302856f00c20f8c01d4061804608ec04f85cf011600749c3820300c248a40bf40618c6a019c29c403b804602240eb8113074a00042e686050d7208ec04581330076044403280630a7100ee08983b1000217341d586050046022435c808b026615a41d285f10ade075c11d94ed0b9e1aa4072801d0da202a40a2840b00c2143407d803b023505162e68351085d04cea4483e08227000403f411180460074045800101ca04443d787a9215e3ee40829046822300747f080230112037c00085f10b9a1ae411d808b01ca03f408981051f123dc47be87a108723e2c048885b063d00ee3d7803b0f523ee201dc1110075044e78b855d0a2e408a07ecf2d2112145c846408980020c6403f803080bb1cd42d8403790ea21b414d81a90706095a00cc227030634dc1074001803a014400088b30aea05143b481fe800300040148a248003006400080230aea00dc00e83610116173c03c809f039a53b4914878502ad0066354801d00ba00640e681e30086069c04488b3028a06743f9801b048a040c045813a811300640e686a9006d006600c8641022622ca00cc56f00ba0cbc00e80890032006c0098103011604ec12281fb0c8249ba00cc6a905e2006401b8687038e03f412d964080bb0cbc354954b297e076c410887d0062071c0e580190086017407e82c5074a04ca0eec62d0c62189494282fd051e4fbc757412d890211d40da40d184ea034200ec2c9003904ae38f857c823f047c466404f8576067c0274073904e498a00ec01d0302077200ec01d025a1aa42bc818103b6012c4ec8206803b0074354870d0e1e1c0c2e685790cd607740958072825b008c111812c803b060400e41f38a3a1c843a8419185da0242042c191027900761978031003a021441040cd8d52033411181db03ba0afa066c0e5013e033406996e101ff024c17740cd81fe172404f94ed0d66039438685fb019a024c1039229008e012c8518f371602009404840af91c6040a051c0a300ea0614056c9af015e02b47e54185a0e604147fe416b960202420b2c5fb02750576127957481cb05ac011808b0e1a08d40b5802301160b1c1468125107a15f439393650ec6057434f974701ca06140f98007172207e445980ed045e059409f42c782d6008c34f808b05e61c343c1876507c60b1c43342f38e1a05ac011815d2e8e084c116d28d107a08b419682b085df1e1c436809918dd09ae04882b908e612040c1886d04d50b1e386828d03ee4bea154c1cd2845058e0b195b283c31a94b39813b03c10a36386912a846b17bc30a841883f31aacb3794c283ef1a1c0e681c7056105ae011869f0e1a15cc275820d013e005c025816b29864fa41118299000644ac15888668007000c3ce8128831708d41c387b10f5648f20bfc44502fd02ee05d81cd08a2508a0a9c12500450216042801c809b07dc0fd81f8800f008ca7682ef051a34fc38a804d09d6054c00385ad058e0bcc4a6812502da0af43b683a70cce01fc17f96b527d248a4154818b101639ca154c2a9077e4fb217fc23b088d0bce1638715009a16b41468d3f09d6054c35d42c7851a34fc17782f3038e0b1a179c28d1a7e04ec4ec42ef851a34fc38a804d09d6008c07285fa851b013438a80230d3607ac14682ef05e50a36011869b051a0a7217ac07706ca06a41418256842f01dc1b284050e72085c9c9428d80461c54026807f040e0a3419b8202851b1c54026802303d61a6c1468715009a081c17a87eb0fe200d403f80c7045e0bec17f807b00f22fac4368bec85ff09847c442fb8e761cdc688887504390bde06382f700f22fb423081fc85ef0bdc7c742f98e7601ec7c78fa305ef10e47bd42f58e2a0134103953b00450a3614686ba85e7081c14e4137826e5c9a177c3ad07564cd2173c1eb0d750b96249809085c320f404c814a82df05bc09e418da452088a0b7c18d02dd0b0e161822e848b07e43159747004508d61c392390f4a48ea0fccdb1004507960fc860703c907e6309860903c907ae0438651040d07969318022837705240b880ee829723ec52c411da712024208ac3df0121044e38786da821b0d9c1ad825482131c0460741018202047408687a70211043e167822e821304240879025045e014415a82c104fe40047fb8057062a404a086c5a3020204742e187a71f9e0454847822f00a20b0413f82cf20ce42dc37d85b1062a222a080c5a30226043408080a3045e01443d1827f1f9a0c5418c82b700ea)))) (q (q (ReplayFast.packedGroup 6 0x340201bc001043100960008d98804300040e9401d8002327a00cc001004621ec6e48115000239449ec8c9d00522bec004930f11b6562c53a88b90fc231cc680807f081e20f4983821304b2366411e88fb1a2601b416c4009804617242d18008802b000427980f508f205ecb2f8c38801b2aa4000c001003a005400685c9020203cc010400d803a003411780010032098490680150f42483a006c015006e0064000801d00720084080800d062a0094859908b0f4a42c2012c0230072007404f80fe801b00dc012800d00fe22ca012c6a9002a00dc2e68024801b005413f801d007200840808001006e0c643548023019a003415a8d05013e03f40528037000204d2010c01d004248a201cc001006e1aa400a8553027215e200ac0230002007434d804d24b6013c01c801500861724173800c8087005401c8019000204f40de805c802b00e400c8001010a00e4027804d0d3600742e4800d009615f401b869b009e00e400e85c9001a001c00c872b002a0d2416b8260802b00740268093013e017c0b5400d806e0064000801d1a0a15e413680c90d0a041c0828083005a003418a80148073000401c804700861f3a01cc0010bf6027c00e80010032018c026857d0e5203442e486e524b600dc30284570d3615e434280f71aaa026404987f500da013c3c7954b034202bc07f863b0072428c85a851f10a2396a031c04d24b61a6c00082e6809f0074026804e80bb013492d857d003200040f581d4809f027c914404d8d3600042a98579006e1734026804705cd01363ce8037009a0c5402e804f031d017600092e124c606acb42404f813e53b400e8037009a08bc13f831500ba1724000804f017a01e4096810280bb00640008087011d013e01b80010d36154c2bc800700320074037804f0b2e021c013404f8032000400e855f0b92490c81f91dd00ba45a2026c03700021a6c2a98579000e1734197852908aa17cc1f380f9001500e600c8001003a172439b90b0806f0074028801d06c20064000804f006e22cc19e825b0f46047c0c5403780021aa43b4866b0285006600c80390045006612680230e061aa400c800100e6296414e40258076002c0768186804301348e140198046018c354829d00024f2410182cf0d76189c00e85c912fe53b436086b306920084049806503564a2c01b8019024e04ac01292b880cb00742e48093000202f425280790535018e35480210126000400e8023053a53b44bf80390166118c22f81130162006201cc0010e061aa414e93c914b21c7c0668d050295008601c80210e3e00043548605001604ac2a980ed00cd008600e80210b9200040798101245201340454039807209443818239049a018c102811080731c0c13340218072000400e836100c63b7c011869b00160082031c051003900e603580630072022c3548001003a01949e4813a80c700042f880071a0a04ca01cc08b0d52002c00080630af234142a9807b062a0bac01c80150356000400e822f021e04ac13f80a3001901ee000806301ee1c0c00e809104c2080c997829500f5024600080631a0a1c0c0a5827f00f600741ad8093057101ee000855f2296169c90440638d52018c3028703012615c409f81bd080201ec45980fb012104fe025800103ca081a07dc00b0d5205c403040918322012c30287030126000400e82610ea2080c0f991f30e4a06f4048883501f501ee00e822f00161aa438182cf027201ec09f4139819a008a068c08703e9017e219805e8123034404841378552024205dc0bb012104ce09b8090810710cc041412388660b6a08dc433051102d605a809081d710cc0754113886605d2088c141012100fe01f8090820710cc18340fd88660b7a07cc433061d03b61a38090813b10cc04e40df865a024206ec4330dd9033e9568090818f508c04840ab989e0242054d4bf0121029621982b0813710cc157408bab460242044cd9b012101ee262809080cf5c340484065ae5e0242031d4c301210186257809080b710cc6e74059a8060242022c843012100ee42480908073116c048401588ba0242005c1cd0121001621980ec8003000400e8023011653b400580150072181400240398002173200ac01f002e040a002c01d0046022c2e7809f29da002c01c80c701261aa401d83490596001435c865b297e0244177803700324144254904e800b002c011808b003a53b4063803b05960b3c16080930d52001400a804313925c9c0ae955a800b008c045801d29da002c063803b059e0b042e7809f007209fc049800101ca157c081831508ae0694057805b0be600143fa82ef1d1e39e413185b08077002c022803b00160074011808b29da040c00d80c70d52000435c94bf00fe04e201dc00b008a007401185cf013e024c04594ed018e00e401d8457015d01160218045245a22ca01dc03b05de0ae41ad8e92807717cc251839a80730164081801301f1002e011809f0b9e00749148093001600ec011808b0002039400e855f013200e4024c04910ea21ec6884049843621b410e403980f60d941178f2d1eae3e1478b80390f8202ac067400b8046173c04f806101160074024834900be5c9c0b48001062a18142e680230b9e0d1c15087770792002a02fd4ed0122026415c8037003221ec72d82a518990126011801d0b9e027c000808b00c2173430282ef01ca) (q (ReplayFast.packedGroup 6 0x3c4d389ad040222ec1158f49039d013600780270036079c41e804301d2008c9838213003a1cdc2dd80350002088c0248349013a08b43c787b5134a4b14a26950f0369012619781290fba1222021c0270d56000412f8022806f003c00e801b0002008c436829b2d1601a497083c5051608942678520804f00d400e801b0002008c34f886d0536097c01381de803b007400d800100460454a76869f04be06b410a802781ea006200ec00f0002008c34f825f0b7653b410a801b02c2006403c81b30359006611180188037008c000801b0ca25d1c0d4829f10da060c07480028037000400d809f0351006e34f825f10da006c0138079003a065c30b8224804f53b40be8617041d007600787370b7655dc1f4814d0f8e0af498381828037039c111828b269a060a000c049001e00040218023003a013400d869f29da21b414d86bf02e6088c01382250bda1a4c01b81bf038a013c0634037801e15342d4858312ca1e3cb244027801e1a7c35d86bf04460464072860e8003006c0118027003a53b40d4822104ae0854000811f006e05b41144001801e1a7c13b8001009f18bc02c401b804e008ca76801b0ca2021c02181a904ae08541148d37006d010e013801d0086003c011801d009a021c32894ed10da0a6c112817304e5013643682268037013400d8023004e1a7c0c686be809b008c00e869f29da18bc33f829b0d7e1aec11185a3009200e4113886d04ad0126013801d0352010e43681828073003c2a681732b9900de007811f02be0534287401b8036009c00e80230d3e53b414d86bf0d76088c07f80370072012408982f500ee21b41138283030500e600e80bd01ee008c11180270d3e09fc04d82ef0afa07dc05280b10dea059c02180bf007242ec42892e480731e8401c88512171010e83387a120c900de07b801d048600dc03f8048806f008ca76801d0536009c17a886d042e05cc0c1401b88de008c013801d0d3e53b417280a904460a6c17782b9001e008c34f80a904460d6c2e1800b004e00ec344816b017602d400e94ed01ee02f497b80f90afa0e84068802f011a006c044822f198252ec31982d900da010c0658797006d009e01380228073089c3cb81de804f0844073869f0d8203fc159401d8052008ca76801d0422088c41e80e9042608b43cf878f0dca04ac4048729054e11bc01c804d0496010c0368079004d013600785c329da153401b80db27aa05cc0bd820a806f003ca7681a9034605f40c981b106b63dcc01b4027810e009a01cc00f0046007410880e9042608b437282a708de1e7c3958729101204ac3c7883d260e088c014869f29da045401c86bb01ca03fc077806d0086011c0c9805508364e8c93b4047801e15342e181c50b061884adb4043801e170c11f824b04aa043418d403980460844111869f29da1944043804303c606fc01c823f049603d412a4039801e0b4469c8196803b008c00e8039260e22349a681d1010e15f407f872b023e010e1d483af2be100e6afd80232d4e223407c80050c4a033a01bc087006301b4013c02701ca03ba012cff304924102010c101031100661458188801f008c00c800f01ce01bc018804329da088c0af8085006e05cc9a6828b0106292c010400f801e00640188043003b185c011400f8046006401a803700de00c4021804701320a9c007805d08de2fec00e8086801f006401a803700de00c4021804701320a9c02e846f001e049400ec0790e6e186c010400f8032011c0188043054e04a443093070f8e11bc04c805d107a00d401b801d00e6190c037800902e600a4026804f01f6020c07f92bf27aa23244b686710cd215449c985ff2b6e066c045810909f2003c03f8931245211b482f401d803200d401b806f001205cc01880430052011c011865117f616e441e810b0006202407280ab01f65ae40414019804600640188024803300c443f8039003a019443d801900cd00e601c8062803323f400c8222807300c400c8039010a008a01cc023261e23647ca8031003205cc34f822302be10a443d807b005223f401c8d29178e1a0408d407b8062026403d403190ea02e2015c223025e34a40ed80310396072401540f5838a12040db40b98046026405c40b18e1602c42f780f4823f088c0ed411386ca0122088c2c1045d02ae1e28ab30385023e386808e810b1a7c11180a880bf1c3472a80a301e1006601180990032009443d8066804b026430b805e8033006404c802500bf21ec03d4025813211e41de8367260e21ec02f81290f1e0214005802502d64c0c06c83a911b6066405540858132017c0f3812280330064031c87f006a021404c887b00c500660118099003100060008136820f00040b140bb800202ea081c00109d50406000829281ff000414c40fd80020832046c001011902e600080b8805f000401740fb80020a0207cc001297103de0008252818f000406340f580024bea079c0012b6503460008586819b0004b5040bd800257aa059c001226902c600095d2815f0004aaf40a5800254ca051c0012255024e00089de81230004419408f80021e0a045c001052102160008c3681070004143407b80023942039c0010fc101be000827c80cf000464e40658002326a031c0011871017e0008afa80bb000413d404f800209e2026c00104e1011e000826e8087000410f40398002) (ReplayFast.packedGroup 6 0x640088007002e0264012801b01c6003a00ac00d004e005403c80428027004c06c801c805700ac097832e8087010c6898010808722d4962805b0021007600b80ca801b008c0af8087001a001cba3801d00ba004402f805b11b625a402180990049017e04c82b880bb008c00ad4ed000e026400d4011800e02640084001802a000202dc0710001007600e8786801f1e54007405985a6000202bc2d1001d01564fd800e80a7295400740519416003a027c8b7001d01369878000809731cc0004049adca0002021d277001d0106a4f800e807f134c007403d8182003a01dc4cf001d00de2a6800e80671a4c007402f86ce0002016c475000100a62548000804f16ec0074025803a396a00dc01d1899005e23d800080270d640004011803a32c2006c153000b0014011800d224600440c48007146e2fec9838f690fba1e7412c401192fe008a006c02312fe00740028023000e02646584005800a06040c4400790f60002002c001001e00142e183670d6203dc18c819f000e47f476e9209204246ec26180c1018615942b08237001a4334098801308ea071421f8011114a10f406980d711ae0aac4ce84cf02ee0552009c16b0045004600086b1038a07b421f963e801b0014000800f0b8603dc18c836723fa0eac25491f2800b06240f38005001a041c0b280f2801b001438693e9026200342ce82ab0b361d8c051810301fa189c281801706da4b42006c00503ce00440069114800b000400785c306ce001490488b30002003c00e85c305760d9c8a591fd02420004007801d06ce170c15d90210ac215943b4914b008208cc38084c31dba47f435881c501d61f0484588e111ce03549858177133a235c452843b107220ec8f5897910f61c5c3e692110e161eca002c0f7000a004c18a8029045e009415a801a804b003c00085c301ee004c18a822f04fe00a401282cb095200f200dc00f0b860adc136816f019204147d68f8d0872006a012c00f0b86009479b8f791eba015c7b540258002003c2e183670d6201d40c280ad004a42ac74d8fcb014e009c2b285610f6a071421f9588804b003c2e181050d9a23840124029801e170c07b8013062a48d48b090a307864754014919d21ee09fc1174029856a08ba00fc69f04bd006e00e846b126224b495292e90f82006a009c001001e170c0c481ab01a60d9c358801308ea07140f6923f1e0a48bcb2388d70aca1584452843f062a4772009c00f0002170c0c481ab000a007c91a9161245e11e400980a11f42255c8ce828500a6099412440138002003c2e181890356079c00984a4803f007400780010b8606240d5800508d624c449692a525d2006c3e084a1247d006e00785c31fe6003c2e180c105c60c5489f4013968606bc0b5813a800b003c000801d0b8606241b3847b00fa007c0028013003600a41178051035609fc8b4923f245e13bc1244029801e000400e85c306ce47f4904914b0576048200dc00108f6062401480f7003500a60d582c30222020200dc00f0002170c1b39021001e00042e183672412130c00980d908f60304061819f237608dc00d88db111207bc0e081791122240c174875b0eba00bc9078093019d006e00780010b860d9c0cf91bb117226a4b3f806d005a1ccc1ee87b5066a461a009c001001e036423d85c303120d9c0e2944d2b3e236c06288b9135259fc0368013005a037439983dd033e1ed48c383352375004e00780010b8608bc0d58081059a1292002c001001e007c1b385c308f601f406c81890d62428c84590ab1d3642a4117805104fe004c831824911c2239c4cb88c5004e0714a2680052b3e235c0eb81d90aca158400d88a500b610fc83e40278002003c2e18367211601440134013801e00041b385c321160b0c088826c8023004c0e580b703860332006c011019a0034070805e803f003c00080d9099a0b74003847b0312079c014803301ba06ac00f8037001e170c91783150e1a477421c921b04821d1c373821303d218cc0594037907a211c047401f8d06156c2ac8093222a21ac00f870d08ad00ce007800101b2170c014944d11b622e4b3f84cd05ba001c1b3847b00fa06240f3908b2152418c117827f153223844738997118a00cc00281d70096076400d86831caa0e6498381e080372a542ce40058002003c0f3847b01b2170c8548005077a513446d88b92cfe4dfc46c8955038a567c061836702624124155859d0b36006c3c784f102b20d5c73b83da8067000400780d9099a0b7400385c320c6513446d88b92cfe0d9c845822f04fe2a6447388c511ae49c40e2959f018611ec3e3809102624124155801b14aa0562014c00f01b2133416e80070052009e0078001003a0d9c2e1908b045e418c851802708d6043c15a89312162091c8394029801e00042e1818908f60d9c03e80290066591401140338cee1a94078870d01f900a601d800b00461a7c05740278002003c00e85c306ce428c84590631e6e11ac1178033126209fc816401d90ea000200dc5bd001d000604b80270016000401180ed003600a4983812901d2084c3ce803f062a012200dc01d0002006c011869f04be1cdc013811529da21b414d8297006e077c111848300f2186a013c00f003a010c39b85bb004e00d400d81e70002008c026934d2d4e07441e2828b0f1e1e74002804f0f6a0d241978268809f))) (q (q (ReplayFast.packedGroup 4 0x8c0068001009a235c9388643260e1f1c01985ff007e130c007814f02a2084c074883d038a00b4017800900a200e420b805509f213dc22b803d107220ec1188976800b00040068023042603a404c883d0006057c004801f000e001401c84572b162c32002c00d0046001cac58e528007003401180010c9a4c1c3e380e905c20044002802d0006047c11182d5029a0244015968900520972001c001009a23647ca802d0c9a009c0b9807901ea016404a9363029a0fc4ad08023001a03a404c80072e42000c6d240058046000404c8027000e02140028d3700f2004c6cf4011804600040b980330076014c4b692c5009a02140b5814d022d003e00080330335001600680050016037c355812901d2084c2c4879d00c1000603580350002001c011809917b50006011800d29da001c98380990f8e285c07482130252115c3c7800f00020044111811f05aa0f140a6828b188a013c61f4011801a1e3c50b883d008e30fc0018c07188a513448a80528003003400780e929da001c04c8a17260e1f1c0428115180e304c981800111ae30fc938800300a63112007c00d29da001c04c8a1702521e3c10980e908ae20f40f3815f003e002461f803701b64f54023948d022a304a006c02300be003c156800f013e039c010800c801f008ca76800d002a) (ReplayFast.packedGroup 2 0x102000c023001a051c00080f7000e000c00f808702be00240178005008a002c06f80e9001e04540c39721025601242be80cb00230524018400f804604740064005828e03dc011800d0002000c0af802d010e1aec0728009003e001c04c80e904260014321804b001e2c0c68385252e4206ec0368058801f)) (q (ReplayFast.packedGroup 1 0x26451b81290f1e328c02b8ca9078a17ec07f82228007003401180f70002001c04c8a3702521e3c00f808702be328c0958c6f0afa004401780092ee6) (ReplayFast.packedGroup 0 0x1ac011800d0002001c04c8a3701d2084c09481f1001a008c0018001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41493 : (runProg 6 (evenMask 217) (s41493,get4 s41493 0) p41493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h94 h118 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41493 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u107 Z3033 107),(R Z6956 u70 70),(R u1 Z4 1)⟩,⟨(R Z772 u111 111),Z4076,(R Z7657 u94 94),(R Z772 u111 111)⟩,⟨Z1431,(R Z4970 u87 87),Z1431,Z1431⟩,⟨Z2177,Z5741,Z2177,Z2177⟩⟩,⟨⟨Z164,(R u64 (R Z3287 u63 63) 64),Z7104,Z164⟩,⟨Z990,(R Z4378 u87 87),Z990,Z990⟩,⟨Z1586,Z5265,Z1586,Z1586⟩,⟨(R u109 Z2324 109),(R Z6050 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z352 u87 87),Z3522,(R (R Z7353 u16 16) u94 94),(R Z352 u87 87)⟩,⟨Z1098,Z4656,Z1098,Z1098⟩,⟨(R u107 Z1819 107),Z5394,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),(R Z6590 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3756,(R Z7503 u94 94),(R u107 Z548 107)⟩,⟨Z1266,(R Z4824 u87 87),Z1266,Z1266⟩,⟨Z2018,(R Z5542 u87 87),Z2018,Z2018⟩,⟨(R u118 Z2780 118),(R Z6820 u94 94),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3092,(R Z6976 u70 70),(R u65 Z27 65)⟩,⟨(R u78 Z817 78),Z4196,(R Z7735 u94 94),(R u78 Z817 78)⟩,⟨(R u90 Z1451 90),Z5013,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2223 43),Z5772,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z190,Z3357,(R Z7138 u94 94),Z190⟩,⟨Z1006,Z4488,Z1006,Z1006⟩,⟨(R u64 Z1629 64),Z5293,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 Z2360 109),Z6182,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z385,Z3578,(R Z7383 u16 16),Z385⟩,⟨Z1151,Z4734,Z1151,Z1151⟩,⟨Z1863,(R Z5426 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R Z6726 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z596,Z3823,(R Z7536 u94 94),Z596⟩,⟨(R u90 Z1336 90),Z4863,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2048 u111 111),(R Z5570 u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6850 u94 94),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3139 109),(R Z7016 u70 70),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4266,Z7798,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1477,Z5040,Z1477,Z1477⟩,⟨(R u43 Z2245 43),Z5814,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z251,Z3413,Z7196,Z251⟩,⟨Z1027,Z4544,Z1027,Z1027⟩,⟨(R (R Z1677 u94 94) u128 128),Z5325,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R (R Z2485 u111 111) u128 128),Z6402,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z420 1),Z3620,Z7418,(R u1 Z420 1)⟩,⟨Z1167,Z4774,Z1167,Z1167⟩,⟨Z1885,Z5467,Z1885,Z1885⟩,⟨Z2662,Z6759,Z2662,Z2662⟩⟩,⟨⟨(R u45 Z631 45),Z3860,Z7576,(R u45 Z631 45)⟩,⟨Z1362,Z4886,Z1362,Z1362⟩,⟨Z2064,Z5675,Z2064,Z2064⟩,⟨(R u113 Z2930 113),(R Z6887 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 Z3255 127),Z7074,(R u65 Z125 65)⟩,⟨Z953,Z4328,Z953,Z953⟩,⟨Z1523,Z5217,Z1523,Z1523⟩,⟨(R u107 Z2277 107),Z5860,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z318,Z3488,(R Z7302 u16 16),Z318⟩,⟨Z1044,Z4582,Z1044,Z1044⟩,⟨Z1770,Z5367,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6474,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3679,(R Z7455 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u56 Z1217 56),(R Z4799 u87 87),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1950,Z5497,Z1950,Z1950⟩,⟨(R u49 Z2700 49),Z6794,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4010,Z7612,(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1403,(R Z4938 u87 87),Z1403,Z1403⟩,⟨(R Z2096 u120 120),Z5711,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2983,(R (R Z6924 u16 16) u70 70),Z2983,Z2983⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 (R u107 Z3042 107) 127),(R (R Z6962 u70 70) u94 94),(R u1 Z11 1)⟩,⟨(R Z776 u111 111),Z4088,Z7667,(R Z776 u111 111)⟩,⟨(R Z1435 u26 26),(R Z4977 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2197,Z5753,Z2197,Z2197⟩⟩,⟨⟨Z175,Z3320,Z7111,Z175⟩,⟨Z994,(R Z4392 u87 87),Z994,Z994⟩,⟨Z1601,Z5270,Z1601,Z1601⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z6066 u70 70) u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z357,Z3540,(R Z7359 u16 16),Z357⟩,⟨Z1106,Z4668,Z1106,Z1106⟩,⟨Z1833,Z5401,Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6634,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3761,Z7507,(R u107 Z557 107)⟩,⟨(R Z1279 u26 26),Z4844,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2025,(R Z5546 u87 87),Z2025,Z2025⟩,⟨(R (R u118 Z2784 118) u120 120),Z6824,(R (R u118 Z2784 118) u120 120),(R (R u118 Z2784 118) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3099 u128 128),(R (R Z6983 u70 70) u94 94),(R u65 Z32 65)⟩,⟨Z821,Z4216,Z7743,Z821⟩,⟨(R u90 Z1455 90),Z5018,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2229 107),Z5780,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z194,Z3373,Z7146,Z194⟩,⟨Z1015,Z4504,Z1015,Z1015⟩,⟨(R u64 Z1638 64),Z5300,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6258 u16 16) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z389,Z3591,Z7399,Z389⟩,⟨Z1155,Z4740,Z1155,Z1155⟩,⟨Z1870,Z5444,Z1870,Z1870⟩,⟨(R u113 Z2613 113),Z6734,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z603,Z3829,Z7546,Z603⟩,⟨(R u90 Z1343 90),Z4869,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u56 Z2052 56),(R Z5578 u87 87),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6857,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 (R u109 Z3147 109) 127),Z7047,(R u65 Z69 65)⟩,⟨Z906,Z4280,Z7835,Z906⟩,⟨Z1503,Z5048,Z1503,Z1503⟩,⟨(R u43 Z2249 43),Z5825,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R Z269 u14 14),Z3432,(R Z7229 u94 94),(R Z269 u14 14)⟩,⟨Z1031,Z4556,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5335 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2492 49),Z6418,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3637,Z7426,(R u65 Z440 65)⟩,⟨Z1201,Z4782,Z1201,Z1201⟩,⟨Z1889,Z5476,Z1889,Z1889⟩,⟨Z2669,(R Z6768 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3868,(R Z7588 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1383,Z4892,Z1383,Z1383⟩,⟨(R u56 Z2068 56),Z5684,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2949,(R Z6893 u70 70),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7082,(R u65 Z130 65)⟩,⟨Z959,Z4332,Z959,Z959⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5224 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2299 45),Z5978,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z328,Z3495,(R Z7312 u16 16),Z328⟩,⟨Z1067,Z4604,Z1067,Z1067⟩,⟨Z1779,Z5373,Z1779,Z1779⟩,⟨(R u113 Z2516 113),Z6514,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3684,Z7462,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1222,Z4807,Z1222,Z1222⟩,⟨(R Z1966 u54 54),(R Z5521 u87 87),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6799,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z746 u16 16),Z4026,Z7635,(R Z746 u16 16)⟩,⟨Z1409,Z4947,Z1409,Z1409⟩,⟨(R Z2101 u120 120),Z5718,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u90 Z2987 90),(R Z6935 u70 70),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3057 64),(R Z6966 u70 70),(R u65 Z19 65)⟩,⟨(R u78 Z807 78),Z4102,Z7676,(R u78 Z807 78)⟩,⟨(R u90 Z1442 90),Z4997,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2204,Z5759,Z2204,Z2204⟩⟩,⟨⟨Z181,Z3325,Z7118,Z181⟩,⟨Z998,(R Z4404 u87 87),Z998,Z998⟩,⟨(R u127 Z1608 127),Z5275,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u45 Z2332 45),Z6118,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z365,Z3550,(R (R Z7364 u16 16) u94 94),Z365⟩,⟨(R Z1117 u54 54),Z4688,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1847,Z5415,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z6716 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z579,Z3769,(R Z7522 u94 94),Z579⟩,⟨(R u90 Z1286 90),Z4853,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2032,(R Z5556 u87 87),Z2032,Z2032⟩,⟨(R u56 Z2790 56),(R Z6839 u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3103 u128 128),(R Z6996 u70 70),(R u1 Z37 1)⟩,⟨Z830,Z4232,(R Z7771 u94 94),Z830⟩,⟨Z1464,Z5026,Z1464,Z1464⟩,⟨(R u107 Z2234 107),Z5791,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z218,Z3382,Z7158,Z218⟩,⟨Z1019,Z4518,Z1019,Z1019⟩,⟨Z1656,Z5310,Z1656,Z1656⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6314 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z399,Z3601,Z7405,Z399⟩,⟨Z1159,Z4744,Z1159,Z1159⟩,⟨Z1876,Z5454,Z1876,Z1876⟩,⟨Z2626,(R Z6739 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z609,Z3843,Z7567,Z609⟩,⟨(R u90 Z1353 90),Z4874,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2056,Z5654,Z2056,Z2056⟩,⟨(R u56 Z2859 56),Z6866,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3171 64),(R (R Z7059 u16 16) u94 94),(R u1 Z89 1)⟩,⟨Z921,Z4302,Z921,Z921⟩,⟨Z1507,Z5199,Z1507,Z1507⟩,⟨(R u107 Z2269 107),Z5835,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R Z273 u14 14),Z3437,(R Z7259 u94 94),(R Z273 u14 14)⟩,⟨Z1035,Z4560,Z1035,Z1035⟩,⟨Z1745,Z5353,Z1745,Z1745⟩,⟨(R u49 Z2499 49),Z6438,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z474,Z3652,(R Z7435 u94 94),Z474⟩,⟨Z1206,Z4788,Z1206,Z1206⟩,⟨(R u45 Z1905 45),Z5483,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2676 u120 120),(R Z6773 u16 16),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u109 Z660 109),Z3974,(R Z7597 u94 94),(R u109 Z660 109)⟩,⟨Z1389,(R Z4923 u87 87),Z1389,Z1389⟩,⟨Z2079,Z5695,Z2079,Z2079⟩,⟨(R Z2971 u26 26),(R Z6904 u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨Z150,(R u64 Z3277 64),Z7087,Z150⟩,⟨Z971,Z4350,Z971,Z971⟩,⟨Z1573,(R Z5233 u87 87),Z1573,Z1573⟩,⟨(R u45 Z2310 45),(R Z5994 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z335,Z3501,(R Z7322 u16 16),Z335⟩,⟨(R Z1089 u87 87),Z4616,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1784,Z5379,Z1784,Z1784⟩,⟨(R u113 Z2520 113),Z6542,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z512,Z3712,Z7474,Z512⟩,⟨Z1244,(R Z4814 u87 87),Z1244,Z1244⟩,⟨(R u118 Z1975 118),(R Z5529 u87 87),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u113 Z2725 113),Z6806,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z750,Z4038,Z7645,Z750⟩,⟨Z1413,Z4956,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5723,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2991 90),(R Z6939 u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3070 64),(R Z6972 u70 70),(R u65 Z23 65)⟩,⟨Z813,Z4112,Z7705,Z813⟩,⟨Z1447,Z5007,Z1447,Z1447⟩,⟨(R u43 Z2213 43),Z5765,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z186,Z3341,Z7130,Z186⟩,⟨Z1002,(R Z4416 u87 87),Z1002,Z1002⟩,⟨(R Z1619 u87 87),Z5286,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2356 109),(R Z6134 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3559,(R Z7372 u16 16),(R Z377 u16 16)⟩,⟨(R u118 Z1134 118),Z4703,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1856,(R Z5422 u87 87),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R (R Z6722 u70 70) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z589,Z3793,(R Z7531 u94 94),Z589⟩,⟨Z1296,Z4859,Z1296,Z1296⟩,⟨(R Z2043 u111 111),(R Z5563 u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2813 u63 63),Z6845,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 Z3124 45),(R (R Z7004 u70 70) u94 94),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4244,(R Z7782 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1471,Z5033,Z1471,Z1471⟩,⟨(R (R u107 Z2241 107) u111 111),Z5802,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R u65 Z237 65),Z3395,Z7165,(R u65 Z237 65)⟩,⟨Z1023,Z4532,Z1023,Z1023⟩,⟨(R (R Z1673 u94 94) u128 128),Z5318,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2479,Z6362,Z2479,Z2479⟩⟩,⟨⟨(R Z403 u70 70),Z3606,Z7413,(R Z403 u70 70)⟩,⟨Z1163,Z4749,Z1163,Z1163⟩,⟨Z1881,Z5462,Z1881,Z1881⟩,⟨(R u56 Z2646 56),Z6743,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z615,Z3854,Z7571,Z615⟩,⟨(R (R u90 Z1358 90) u94 94),Z4880,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2060,Z5663,Z2060,Z2060⟩,⟨(R u49 Z2895 49),Z6875,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3207 u94 94) u128 128),Z7068,(R u65 Z115 65)⟩,⟨(R u90 Z927 90),(R Z4314 u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1515 u94 94),(R Z5208 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2273 107),Z5845,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z308,Z3463,(R Z7297 u16 16),Z308⟩,⟨Z1039,Z4570,Z1039,Z1039⟩,⟨Z1755,Z5360,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R Z6458 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3660,Z7445,(R (R Z485 u14 14) u26 26)⟩,⟨(R u56 Z1210 56),Z4793,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z1930 109),Z5491,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2680 u120 120),(R Z6784 u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u78 Z710 78),Z3988,(R Z7602 u94 94),(R u78 Z710 78)⟩,⟨Z1393,Z4932,Z1393,Z1393⟩,⟨Z2086,Z5705,Z2086,Z2086⟩,⟨(R u90 Z2976 90),(R (R Z6919 u16 16) u70 70),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨Z159,(R u64 (R u56 Z3281 56) 64),Z7097,Z159⟩,⟨(R Z985 u87 87),Z4359,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1578,Z5255,Z1578,Z1578⟩,⟨(R u109 Z2316 109),(R Z6030 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z348,Z3512,(R Z7332 u16 16),Z348⟩,⟨(R Z1094 u87 87),Z4632,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z1802 43),Z5387,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2525 49),Z6562,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3721,Z7493,(R u43 Z530 43)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z4819 u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z1991 u70 70),(R Z5535 u87 87),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u118 Z2770 118),Z6812,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z756,Z4056,(R Z7652 u94 94),Z756⟩,⟨Z1421,Z4963,Z1421,Z1421⟩,⟨Z2172,Z5733,Z2172,Z2172⟩,⟨(R u43 Z3009 43),(R Z6944 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u107 Z3035 107),(R Z6959 u70 70),(R u1 Z5 1)⟩,⟨(R Z773 u111 111),Z4080,(R Z7658 u94 94),(R Z773 u111 111)⟩,⟨Z1432,(R Z4972 u87 87),Z1432,Z1432⟩,⟨Z2178,Z5744,Z2178,Z2178⟩⟩,⟨⟨Z165,Z3317,Z7108,Z165⟩,⟨Z991,(R Z4380 u87 87),Z991,Z991⟩,⟨Z1589,Z5266,Z1589,Z1589⟩,⟨(R u109 Z2325 109),(R Z6054 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z353,Z3524,(R Z7355 u16 16),Z353⟩,⟨Z1100,Z4662,Z1100,Z1100⟩,⟨(R u107 Z1827 107),Z5395,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6594 u94 94),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u107 Z551 107),Z3758,Z7504,(R u107 Z551 107)⟩,⟨(R Z1275 u26 26),Z4839,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2020,(R Z5543 u87 87),Z2020,Z2020⟩,⟨(R (R u118 Z2781 118) u120 120),Z6821,(R (R u118 Z2781 118) u120 120),(R (R u118 Z2781 118) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3093,(R Z6977 u70 70),(R u65 Z28 65)⟩,⟨(R u78 Z818 78),(R Z4200 u87 87),(R Z7736 u94 94),(R u78 Z818 78)⟩,⟨(R u90 Z1452 90),Z5014,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2225 43),Z5774,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z191,Z3359,(R Z7139 u94 94),Z191⟩,⟨Z1007,Z4494,Z1007,Z1007⟩,⟨Z1630,Z5295,Z1630,Z1630⟩,⟨(R u109 Z2361 109),(R Z6242 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z386,Z3581,(R Z7386 u16 16),Z386⟩,⟨Z1152,Z4735,Z1152,Z1152⟩,⟨Z1864,(R Z5428 u87 87),Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z6728 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z597,Z3825,Z7540,Z597⟩,⟨(R u90 Z1337 90),Z4865,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2049,(R Z5572 u87 87),Z2049,Z2049⟩,⟨(R u56 Z2846 56),(R Z6851 u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3141 109),(R Z7022 u70 70),(R u65 Z63 65)⟩,⟨Z883,Z4268,Z7803,Z883⟩,⟨Z1484,Z5042,Z1484,Z1484⟩,⟨(R u43 Z2246 43),Z5817,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z260,Z3415,Z7215,Z260⟩,⟨Z1028,Z4546,Z1028,Z1028⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5328 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2486 u111 111) u128 128),Z6406,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z423 1),Z3632,Z7420,(R u1 Z423 1)⟩,⟨Z1168,Z4778,Z1168,Z1168⟩,⟨Z1886,Z5468,Z1886,Z1886⟩,⟨Z2663,(R Z6764 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u45 Z633 45),Z3861,(R Z7579 u94 94),(R u45 Z633 45)⟩,⟨Z1365,Z4887,Z1365,Z1365⟩,⟨(R u56 Z2065 56),Z5677,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2937 113),(R Z6888 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u127 (R Z3258 u111 111) 127) u128 128),Z7076,(R u65 Z126 65)⟩,⟨Z954,Z4329,Z954,Z954⟩,⟨Z1528,Z5219,Z1528,Z1528⟩,⟨(R u107 Z2278 107),Z5866,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z320,Z3489,(R Z7308 u16 16),Z320⟩,⟨Z1063,Z4584,Z1063,Z1063⟩,⟨Z1774,Z5368,Z1774,Z1774⟩,⟨(R u113 Z2513 113),Z6486,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3680,(R Z7456 u94 94),(R u78 Z498 78)⟩,⟨(R u56 Z1219 56),Z4803,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1956,Z5500,Z1956,Z1956⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6795,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4012,Z7613,(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1404,Z4940,Z1404,Z1404⟩,⟨(R Z2098 u120 120),Z5712,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2984,(R (R Z6927 u16 16) u70 70),Z2984,Z2984⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u107 Z3044 107) 127),(R Z6963 u70 70),(R u1 Z12 1)⟩,⟨(R u78 Z804 78),Z4092,Z7668,(R u78 Z804 78)⟩,⟨(R Z1439 u26 26),Z4991,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2201,Z5754,Z2201,Z2201⟩⟩,⟨⟨Z177,Z3321,Z7112,Z177⟩,⟨Z995,(R Z4396 u87 87),Z995,Z995⟩,⟨(R u127 Z1602 127),Z5271,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨Z2329,(R Z6082 u70 70),Z2329,Z2329⟩⟩,⟨⟨Z359,Z3543,(R Z7360 u16 16),Z359⟩,⟨Z1107,Z4676,Z1107,Z1107⟩,⟨Z1837,Z5406,Z1837,Z1837⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6682,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u107 Z558 107),Z3763,Z7510,(R u107 Z558 107)⟩,⟨(R u90 Z1281 90),Z4846,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2026,(R Z5548 u87 87),Z2026,Z2026⟩,⟨(R u118 Z2785 118),Z6826,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3100 u128 128),(R (R Z6992 u70 70) u94 94),(R u65 Z34 65)⟩,⟨Z822,Z4220,Z7748,Z822⟩,⟨Z1457,Z5019,Z1457,Z1457⟩,⟨(R u107 Z2230 107),Z5781,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3375,Z7152,(R u1 Z195 1)⟩,⟨Z1016,Z4508,Z1016,Z1016⟩,⟨(R u64 Z1640 64),Z5301,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6270 u16 16),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z396,Z3594,Z7400,Z396⟩,⟨Z1156,Z4741,Z1156,Z1156⟩,⟨Z1873,Z5449,Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z6735,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z604,Z3830,Z7547,Z604⟩,⟨(R u90 Z1347 90),Z4870,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2053,(R Z5579 u87 87),Z2053,Z2053⟩,⟨(R u56 Z2850 56),Z6858,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 Z3150 109),(R Z7055 u16 16),(R u65 Z70 65)⟩,⟨(R Z907 u26 26),Z4288,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1504,Z5049,Z1504,Z1504⟩,⟨(R u43 Z2250 43),Z5826,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z270,Z3433,Z7231,Z270⟩,⟨Z1032,Z4557,Z1032,Z1032⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5337 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2494 49),Z6422,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3639,Z7428,(R u65 Z446 65)⟩,⟨Z1203,Z4784,Z1203,Z1203⟩,⟨Z1890,Z5478,Z1890,Z1890⟩,⟨Z2670,(R Z6769 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3875,Z7591,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1385,Z4895,Z1385,Z1385⟩,⟨(R u56 Z2069 56),Z5685,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2958,(R Z6895 u70 70),Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z139,(R u127 (R Z3263 u111 111) 127),Z7084,Z139⟩,⟨Z960,Z4334,Z960,Z960⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5225 u87 87),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2301 45),Z5982,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z330,Z3496,(R Z7314 u16 16),Z330⟩,⟨Z1068,Z4610,Z1068,Z1068⟩,⟨Z1780,Z5374,Z1780,Z1780⟩,⟨(R u113 Z2517 113),Z6522,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3688,Z7463,(R u78 Z503 78)⟩,⟨Z1238,Z4808,Z1238,Z1238⟩,⟨(R Z1967 u54 54),(R Z5522 u87 87),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u113 Z2718 113),Z6800,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4028,Z7637,(R Z747 u16 16)⟩,⟨Z1410,Z4949,Z1410,Z1410⟩,⟨Z2102,Z5719,Z2102,Z2102⟩,⟨(R u90 Z2988 90),(R Z6936 u70 70),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3063 64),(R Z6968 u70 70),(R u65 Z20 65)⟩,⟨Z808,Z4103,Z7680,Z808⟩,⟨(R u90 Z1443 90),Z4999,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2206,Z5761,Z2206,Z2206⟩⟩,⟨⟨Z183,Z3326,Z7120,Z183⟩,⟨Z999,(R Z4410 u87 87),Z999,Z999⟩,⟨(R u127 Z1611 127),Z5280,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 Z2334 45),Z6122,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z366,Z3553,(R (R Z7365 u16 16) u94 94),Z366⟩,⟨Z1122,Z4698,Z1122,Z1122⟩,⟨Z1849,(R Z5419 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R Z6717 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3771,Z7525,(R Z586 u16 16)⟩,⟨(R u90 Z1287 90),Z4854,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2034,(R Z5557 u87 87),Z2034,Z2034⟩,⟨(R u56 Z2793 56),Z6840,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3104 u128 128),(R (R Z7001 u70 70) u94 94),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4234,(R Z7773 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1466,Z5027,Z1466,Z1466⟩,⟨(R u107 Z2238 107),Z5793,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3388,Z7160,(R u65 Z231 65)⟩,⟨Z1020,Z4520,Z1020,Z1020⟩,⟨Z1657,(R Z5313 u87 87),Z1657,Z1657⟩,⟨Z2435,Z6350,Z2435,Z2435⟩⟩,⟨⟨(R Z400 u70 70),Z3602,Z7406,(R Z400 u70 70)⟩,⟨Z1160,Z4745,Z1160,Z1160⟩,⟨Z1877,Z5457,Z1877,Z1877⟩,⟨Z2628,Z6740,Z2628,Z2628⟩⟩,⟨⟨Z610,Z3845,Z7568,Z610⟩,⟨(R (R u90 Z1354 90) u94 94),Z4876,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u56 Z2057 56),Z5658,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6869,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3174 64),(R Z7060 u16 16),(R u1 Z91 1)⟩,⟨(R u90 Z923 90),Z4304,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1510,Z5203,Z1510,Z1510⟩,⟨(R u107 Z2270 107),Z5840,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z300,Z3439,(R Z7293 u16 16),Z300⟩,⟨Z1036,Z4562,Z1036,Z1036⟩,⟨Z1748,Z5354,Z1748,Z1748⟩,⟨(R u49 Z2505 49),Z6442,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3653,Z7436,(R (R Z480 u14 14) u26 26)⟩,⟨Z1207,Z4789,Z1207,Z1207⟩,⟨(R u109 Z1918 109),Z5485,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2677 u120 120),(R Z6774 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),Z3976,(R Z7598 u94 94),(R u109 Z663 109)⟩,⟨Z1390,Z4926,Z1390,Z1390⟩,⟨Z2080,Z5696,Z2080,Z2080⟩,⟨(R Z2972 u26 26),(R Z6905 u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨Z152,(R u64 (R u56 Z3278 56) 64),Z7089,Z152⟩,⟨Z982,Z4352,Z982,Z982⟩,⟨Z1574,Z5247,Z1574,Z1574⟩,⟨(R u45 Z2312 45),Z6005,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z341,Z3503,(R (R Z7323 u16 16) u94 94),Z341⟩,⟨(R Z1090 u87 87),Z4624,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u43 Z1789 43),Z5380,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),Z6546,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3715,Z7477,(R u43 Z519 43)⟩,⟨(R Z1248 u87 87),(R Z4816 u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u118 Z1981 118),(R Z5530 u87 87),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u113 Z2726 113),Z6808,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z752,Z4040,Z7646,Z752⟩,⟨Z1418,Z4957,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5726,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2992 90),(R Z6940 u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3076,(R (R Z6973 u70 70) u94 94),(R u65 Z24 65)⟩,⟨(R u78 Z814 78),Z4114,Z7706,(R u78 Z814 78)⟩,⟨Z1448,Z5009,Z1448,Z1448⟩,⟨(R u43 Z2214 43),Z5766,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z187,Z3351,Z7131,Z187⟩,⟨Z1003,Z4470,Z1003,Z1003⟩,⟨Z1625,Z5287,Z1625,Z1625⟩,⟨(R u109 Z2357 109),Z6145,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3572,(R Z7375 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4704,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1858,(R Z5423 u87 87),Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z6723 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3794,(R Z7532 u94 94),(R Z590 u16 16)⟩,⟨Z1299,Z4860,Z1299,Z1299⟩,⟨(R Z2044 u111 111),(R Z5566 u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2827 127),Z6846,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 Z3125 45),(R (R Z7006 u70 70) u94 94),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4246,(R Z7784 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1473,Z5034,Z1473,Z1473⟩,⟨Z2242,Z5805,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z239 65),Z3397,Z7170,(R u65 Z239 65)⟩,⟨Z1024,Z4534,Z1024,Z1024⟩,⟨(R (R Z1674 u94 94) u128 128),Z5321,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z6366 u94 94),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨(R Z405 u70 70),Z3613,(R Z7414 u94 94),(R Z405 u70 70)⟩,⟨Z1164,Z4768,Z1164,Z1164⟩,⟨Z1882,Z5464,Z1882,Z1882⟩,⟨(R u56 Z2647 56),Z6745,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z616,Z3855,Z7572,Z616⟩,⟨(R (R u90 Z1359 90) u94 94),Z4881,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u56 Z2061 56),Z5667,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u49 Z2902 49),Z6876,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3248 127),Z7069,(R u65 Z116 65)⟩,⟨Z932,(R Z4316 u87 87),Z932,Z932⟩,⟨(R Z1516 u94 94),Z5212,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2274 107),Z5850,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z309,Z3464,(R (R Z7298 u16 16) u94 94),Z309⟩,⟨Z1040,Z4572,Z1040,Z1040⟩,⟨Z1756,Z5361,Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z6466,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3671,Z7447,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u56 Z1211 56),Z4794,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z1931 109),Z5492,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z6786,Z2681,Z2681⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R Z3994 u87 87),(R Z7603 u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1397,Z4934,Z1397,Z1397⟩,⟨Z2088,Z5708,Z2088,Z2088⟩,⟨Z2978,(R (R Z6920 u16 16) u70 70),Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z160,(R u64 (R u56 Z3282 56) 64),(R Z7098 u94 94),Z160⟩,⟨Z986,Z4360,Z986,Z986⟩,⟨Z1580,Z5256,Z1580,Z1580⟩,⟨(R u109 Z2317 109),(R (R Z6038 u16 16) u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3517,(R Z7333 u16 16),(R Z349 u87 87)⟩,⟨Z1095,Z4638,Z1095,Z1095⟩,⟨Z1807,Z5388,Z1807,Z1807⟩,⟨(R u49 Z2526 49),(R Z6574 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3733,Z7494,(R u43 Z531 43)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z4820 u87 87),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z1996,(R Z5537 u87 87),Z1996,Z1996⟩,⟨(R u118 Z2777 118),Z6813,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z758,Z4058,(R Z7653 u94 94),Z758⟩,⟨Z1422,Z4964,Z1422,Z1422⟩,⟨Z2174,Z5735,Z2174,Z2174⟩,⟨(R Z3021 u63 63),(R (R Z6950 u70 70) u94 94),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R u107 Z3037 107) 127),(R Z6960 u70 70),(R u1 Z8 1)⟩,⟨(R Z774 u111 111),Z4082,Z7661,(R Z774 u111 111)⟩,⟨Z1433,(R Z4974 u87 87),Z1433,Z1433⟩,⟨Z2179,Z5745,Z2179,Z2179⟩⟩,⟨⟨Z173,Z3318,(R Z7109 u94 94),Z173⟩,⟨Z992,(R Z4384 u87 87),Z992,Z992⟩,⟨(R Z1597 u63 63),Z5268,(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u109 Z2326 109),(R Z6058 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z354,Z3525,(R Z7356 u16 16),Z354⟩,⟨Z1101,Z4664,Z1101,Z1101⟩,⟨(R u107 Z1828 107),Z5398,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z6605,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3759,Z7505,(R u107 Z554 107)⟩,⟨(R Z1276 u26 26),Z4842,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2021,(R Z5544 u87 87),Z2021,Z2021⟩,⟨(R (R u118 Z2782 118) u120 120),Z6822,(R (R u118 Z2782 118) u120 120),(R (R u118 Z2782 118) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3094,(R Z6979 u70 70),(R u65 Z29 65)⟩,⟨(R u78 Z819 78),Z4212,(R Z7738 u94 94),(R u78 Z819 78)⟩,⟨(R u90 Z1453 90),Z5015,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2226 107),Z5776,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z192,Z3363,(R Z7140 u94 94),Z192⟩,⟨Z1008,Z4496,Z1008,Z1008⟩,⟨(R u64 Z1632 64),Z5296,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6246 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z387,Z3582,(R Z7390 u16 16),Z387⟩,⟨Z1153,(R Z4737 u87 87),Z1153,Z1153⟩,⟨Z1866,(R Z5429 u87 87),Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z6732 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z599,Z3826,Z7541,Z599⟩,⟨(R u90 Z1341 90),Z4866,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2050,(R Z5574 u87 87),Z2050,Z2050⟩,⟨(R u56 Z2847 56),(R Z6853 u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R u109 Z3143 109) 127),(R Z7024 u70 70),(R u65 Z64 65)⟩,⟨(R Z904 u26 26),Z4270,Z7818,(R Z904 u26 26)⟩,⟨Z1490,Z5044,Z1490,Z1490⟩,⟨(R u43 Z2247 43),Z5818,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z263,Z3417,(R Z7218 u94 94),Z263⟩,⟨Z1029,Z4548,Z1029,Z1029⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5330 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),Z6410,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3633,Z7424,(R u65 Z434 65)⟩,⟨Z1172,Z4779,Z1172,Z1172⟩,⟨Z1887,Z5470,Z1887,Z1887⟩,⟨Z2664,(R Z6766 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u45 Z634 45),Z3864,Z7580,(R u45 Z634 45)⟩,⟨Z1367,Z4889,Z1367,Z1367⟩,⟨(R u56 Z2066 56),Z5678,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2942,(R Z6889 u70 70),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u127 (R Z3260 u111 111) 127) u128 128),Z7077,(R u65 Z127 65)⟩,⟨Z957,Z4330,Z957,Z957⟩,⟨(R (R Z1540 u14 14) u26 26),Z5220,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨Z2294,Z5915,Z2294,Z2294⟩⟩,⟨⟨Z323,Z3491,(R Z7310 u16 16),Z323⟩,⟨Z1064,Z4592,Z1064,Z1064⟩,⟨Z1775,Z5370,Z1775,Z1775⟩,⟨(R u113 Z2514 113),Z6494,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3682,(R Z7458 u94 94),(R u90 Z499 90)⟩,⟨(R u56 Z1220 56),Z4804,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1961,Z5501,Z1961,Z1961⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6796,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z4016,Z7618,(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1407,Z4942,Z1407,Z1407⟩,⟨(R Z2099 u120 120),Z5714,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u90 Z2985 90),(R Z6933 u70 70),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u107 Z3045 107),(R Z6964 u70 70),(R u1 Z14 1)⟩,⟨(R u78 Z805 78),Z4096,Z7673,(R u78 Z805 78)⟩,⟨(R u90 Z1440 90),Z4992,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2202,Z5756,Z2202,Z2202⟩⟩,⟨⟨Z179,Z3322,Z7113,Z179⟩,⟨Z996,(R Z4398 u87 87),Z996,Z996⟩,⟨Z1604,Z5272,Z1604,Z1604⟩,⟨(R u45 Z2330 45),(R Z6094 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z360,Z3545,(R (R Z7362 u16 16) u94 94),Z360⟩,⟨Z1109,Z4682,Z1109,Z1109⟩,⟨Z1840,Z5409,Z1840,Z1840⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6713 u70 70),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z559,Z3764,Z7512,Z559⟩,⟨(R u90 Z1283 90),Z4847,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2028,(R Z5549 u87 87),Z2028,Z2028⟩,⟨(R (R u118 Z2786 118) u120 120),Z6833,(R (R u118 Z2786 118) u120 120),(R (R u118 Z2786 118) u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R Z3101 u128 128),(R Z6994 u70 70),Z35⟩,⟨Z823,Z4224,Z7749,Z823⟩,⟨Z1458,Z5023,Z1458,Z1458⟩,⟨(R u107 Z2232 107),Z5786,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3376,Z7153,(R u1 Z200 1)⟩,⟨Z1017,Z4514,Z1017,Z1017⟩,⟨(R u64 Z1643 64),Z5304,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6298,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z397,Z3598,(R Z7402 u94 94),Z397⟩,⟨Z1157,Z4742,Z1157,Z1157⟩,⟨Z1874,Z5451,Z1874,Z1874⟩,⟨(R u113 Z2616 113),Z6736,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z605,Z3831,Z7552,Z605⟩,⟨(R u90 Z1348 90),Z4871,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2054,(R Z5584 u87 87),Z2054,Z2054⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6863,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 Z3151 109),(R Z7056 u16 16),(R u65 Z71 65)⟩,⟨(R Z908 u26 26),Z4294,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1505,Z5054,Z1505,Z1505⟩,⟨(R u43 Z2251 43),Z5829,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z271 u14 14),Z3434,Z7232,(R Z271 u14 14)⟩,⟨Z1033,Z4558,Z1033,Z1033⟩,⟨Z1731,(R Z5338 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2495 49),Z6426,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z459,Z3641,Z7429,Z459⟩,⟨Z1204,(R Z4785 u87 87),Z1204,Z1204⟩,⟨(R u45 Z1892 45),Z5479,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2674,(R (R Z6770 u16 16) u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3881,Z7592,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1387,Z4896,Z1387,Z1387⟩,⟨Z2076,Z5688,Z2076,Z2076⟩,⟨(R Z2968 u26 26),(R Z6896 u70 70),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨Z141,(R u64 (R u56 Z3275 56) 64),Z7085,Z141⟩,⟨Z962,Z4336,Z962,Z962⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5230 u87 87),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2306 45),Z5986,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z331,Z3498,(R Z7315 u16 16),Z331⟩,⟨Z1076,Z4612,Z1076,Z1076⟩,⟨Z1781,Z5376,Z1781,Z1781⟩,⟨(R u113 Z2518 113),Z6526,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3707,Z7468,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1239,Z4810,Z1239,Z1239⟩,⟨(R Z1969 u54 54),(R Z5525 u87 87),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u113 Z2719 113),Z6801,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4030,(R Z7643 u94 94),(R Z748 u16 16)⟩,⟨Z1411,Z4950,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5720,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2989,(R (R Z6937 u70 70) u94 94),Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3065 64),(R Z6969 u70 70),(R u65 Z21 65)⟩,⟨Z809,Z4104,Z7689,Z809⟩,⟨Z1445,Z5000,Z1445,Z1445⟩,⟨(R u43 Z2211 43),Z5762,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z184,Z3328,(R Z7128 u94 94),Z184⟩,⟨Z1000,(R Z4412 u87 87),Z1000,Z1000⟩,⟨(R u127 Z1614 127),Z5282,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2335 45),Z6126,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z369,Z3555,(R (R Z7367 u16 16) u94 94),Z369⟩,⟨(R u118 Z1125 118),Z4700,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1850,(R Z5420 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z6718 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3773,Z7526,(R Z587 u16 16)⟩,⟨Z1292,Z4856,Z1292,Z1292⟩,⟨Z2038,(R Z5560 u87 87),Z2038,Z2038⟩,⟨(R u56 Z2794 56),Z6842,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3105,(R (R Z7002 u70 70) u94 94),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4236,(R Z7776 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1467,Z5030,Z1467,Z1467⟩,⟨(R u107 Z2239 107),Z5797,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3392,Z7161,(R u65 Z232 65)⟩,⟨Z1021,Z4524,Z1021,Z1021⟩,⟨Z1659,Z5316,Z1659,Z1659⟩,⟨(R Z2457 u16 16),Z6354,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z401 u70 70),Z3603,Z7411,(R Z401 u70 70)⟩,⟨Z1161,Z4746,Z1161,Z1161⟩,⟨Z1879,Z5459,Z1879,Z1879⟩,⟨(R u56 Z2640 56),Z6741,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z612,Z3847,(R Z7569 u94 94),Z612⟩,⟨(R (R u90 Z1355 90) u94 94),Z4877,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2058,Z5660,Z2058,Z2058⟩,⟨(R u56 (R Z2863 u54 54) 56),Z6871,(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u118 Z3189 118),(R Z7063 u16 16),(R u1 Z100 1)⟩,⟨(R u90 Z924 90),Z4306,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1513 u94 94),Z5205,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2271 107),Z5841,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z302,Z3460,(R Z7294 u16 16),Z302⟩,⟨Z1037,Z4564,Z1037,Z1037⟩,⟨Z1749,Z5357,Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6450,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3654,Z7439,(R Z481 u14 14)⟩,⟨(R u56 Z1208 56),Z4790,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 Z1924 109),Z5486,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2678,Z6779,Z2678,Z2678⟩⟩,⟨⟨(R u109 Z664 109),Z3984,(R Z7599 u94 94),(R u109 Z664 109)⟩,⟨Z1391,Z4927,Z1391,Z1391⟩,⟨Z2082,Z5699,Z2082,Z2082⟩,⟨Z2973,(R (R Z6908 u70 70) u94 94),Z2973,Z2973⟩⟩⟩,⟨⟨⟨Z156,(R u64 (R u56 Z3279 56) 64),Z7090,Z156⟩,⟨(R Z983 u87 87),Z4357,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1575,Z5248,Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z6006,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z344,Z3505,(R Z7324 u16 16),Z344⟩,⟨(R Z1091 u87 87),Z4626,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z1793 43),Z5384,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2522,Z6550,Z2522,Z2522⟩⟩,⟨⟨(R u43 Z522 43),Z3716,Z7489,(R u43 Z522 43)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z4817 u87 87),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u118 Z1983 118),(R Z5532 u87 87),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R u118 Z2768 118),(R Z6809 u94 94),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z753,Z4042,Z7647,Z753⟩,⟨Z1419,Z4960,Z1419,Z1419⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5729,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2993,(R Z6941 u70 70),Z2993,Z2993⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3080,(R Z6974 u70 70),(R u65 Z25 65)⟩,⟨(R u78 Z815 78),Z4116,Z7707,(R u78 Z815 78)⟩,⟨Z1449,Z5010,Z1449,Z1449⟩,⟨(R u43 Z2216 43),Z5769,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z188,Z3352,Z7132,Z188⟩,⟨Z1004,Z4472,Z1004,Z1004⟩,⟨Z1626,Z5289,Z1626,Z1626⟩,⟨(R u109 Z2358 109),Z6150,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3574,(R Z7377 u16 16),(R Z379 u16 16)⟩,⟨Z1149,Z4722,Z1149,Z1149⟩,⟨Z1859,(R Z5424 u87 87),Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R Z6724 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z591 u16 16),Z3797,(R Z7533 u94 94),(R Z591 u16 16)⟩,⟨Z1306,Z4861,Z1306,Z1306⟩,⟨(R Z2046 u111 111),(R Z5567 u87 87),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2830 127),(R Z6848 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R u109 Z3134 109) 127),(R (R Z7007 u70 70) u94 94),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4248,(R Z7788 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1474,Z5037,Z1474,Z1474⟩,⟨(R u43 Z2243 43),Z5808,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R Z244 u70 70),Z3399,(R Z7176 u16 16),(R Z244 u70 70)⟩,⟨Z1025,Z4536,Z1025,Z1025⟩,⟨(R (R Z1675 u94 94) u128 128),Z5322,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R Z2483 u111 111),Z6374,(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z406,Z3614,Z7415,Z406⟩,⟨Z1165,Z4769,Z1165,Z1165⟩,⟨Z1883,Z5465,Z1883,Z1883⟩,⟨Z2648,Z6752,Z2648,Z2648⟩⟩,⟨⟨Z617,Z3858,Z7573,Z617⟩,⟨Z1360,Z4883,Z1360,Z1360⟩,⟨Z2062,Z5669,Z2062,Z2062⟩,⟨(R u113 Z2921 113),(R (R Z6885 u16 16) u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3250 127),Z7072,(R u65 Z117 65)⟩,⟨Z936,Z4322,Z936,Z936⟩,⟨(R Z1517 u94 94),Z5213,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2275 107),Z5854,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z310,Z3465,(R Z7299 u16 16),Z310⟩,⟨Z1041,Z4578,Z1041,Z1041⟩,⟨Z1768,Z5363,Z1768,Z1768⟩,⟨(R u113 Z2510 113),Z6469,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3672,(R Z7453 u94 94),(R u78 Z492 78)⟩,⟨Z1213,Z4796,Z1213,Z1213⟩,⟨Z1939,Z5494,Z1939,Z1939⟩,⟨(R u49 Z2694 49),Z6787,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z3996 u87 87),Z7606,(R u78 (R Z719 u70 70) 78)⟩,⟨Z1400,Z4935,Z1400,Z1400⟩,⟨Z2090,Z5709,Z2090,Z2090⟩,⟨(R u90 Z2979 90),(R (R Z6922 u16 16) u70 70),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨Z161,(R u64 Z3283 64),Z7101,Z161⟩,⟨(R Z988 u87 87),Z4362,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1583,Z5258,Z1583,Z1583⟩,⟨(R u109 Z2322 109),(R Z6042 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3519,(R (R Z7334 u16 16) u94 94),(R Z350 u87 87)⟩,⟨Z1096,Z4640,Z1096,Z1096⟩,⟨(R u107 Z1815 107),Z5391,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z6578 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3735,Z7496,(R u107 Z545 107)⟩,⟨(R Z1253 u120 120),(R Z4821 u87 87),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2006,(R Z5539 u87 87),Z2006,Z2006⟩,⟨(R u118 Z2778 118),Z6818,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z764,Z4060,(R Z7654 u94 94),Z764⟩,⟨Z1423,(R Z4967 u87 87),Z1423,Z1423⟩,⟨Z2175,Z5736,Z2175,Z2175⟩,⟨(R u107 Z3028 107),(R Z6953 u70 70),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u107 Z3041 107),(R Z6961 u70 70),(R u1 Z9 1)⟩,⟨(R Z775 u111 111),Z4084,Z7662,(R Z775 u111 111)⟩,⟨(R Z1434 u26 26),(R Z4976 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2196,Z5750,Z2196,Z2196⟩⟩,⟨⟨Z174,Z3319,Z7110,Z174⟩,⟨Z993,(R Z4388 u87 87),Z993,Z993⟩,⟨Z1599,Z5269,Z1599,Z1599⟩,⟨(R u109 Z2327 109),(R Z6062 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z356,Z3531,(R Z7357 u16 16),Z356⟩,⟨Z1103,Z4666,Z1103,Z1103⟩,⟨(R u107 Z1830 107),Z5400,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2551 113),Z6606,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3760,Z7506,(R u107 Z556 107)⟩,⟨(R Z1278 u26 26),Z4843,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2022,(R Z5545 u87 87),Z2022,Z2022⟩,⟨(R (R u118 Z2783 118) u120 120),Z6823,(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3098,(R Z6980 u70 70),(R u65 Z30 65)⟩,⟨Z820,Z4214,Z7742,Z820⟩,⟨(R u90 Z1454 90),Z5016,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2228 107),Z5777,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z193,Z3372,(R Z7142 u94 94),Z193⟩,⟨Z1009,Z4502,Z1009,Z1009⟩,⟨Z1636,Z5298,Z1636,Z1636⟩,⟨(R u109 Z2363 109),(R Z6254 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z388,Z3585,Z7398,Z388⟩,⟨Z1154,Z4739,Z1154,Z1154⟩,⟨Z1869,Z5443,Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z6733,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z602,Z3827,Z7544,Z602⟩,⟨(R u90 Z1342 90),Z4868,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2051,(R Z5575 u87 87),Z2051,Z2051⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6856,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R u109 Z3145 109) 127),(R Z7028 u70 70),(R u65 Z65 65)⟩,⟨(R Z905 u26 26),Z4272,Z7825,(R Z905 u26 26)⟩,⟨Z1492,Z5045,Z1492,Z1492⟩,⟨(R u43 Z2248 43),Z5823,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R Z268 u14 14),Z3418,Z7228,(R Z268 u14 14)⟩,⟨Z1030,Z4554,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5331 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6414 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3635,(R Z7425 u94 94),(R u65 Z437 65)⟩,⟨Z1173,Z4781,Z1173,Z1173⟩,⟨Z1888,Z5471,Z1888,Z1888⟩,⟨Z2668,(R Z6767 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3866,Z7583,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1371,Z4891,Z1371,Z1371⟩,⟨Z2067,Z5681,Z2067,Z2067⟩,⟨Z2946,(R (R Z6892 u70 70) u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u127 (R Z3261 u111 111) 127) u128 128),Z7079,(R u65 Z128 65)⟩,⟨Z958,Z4331,Z958,Z958⟩,⟨(R Z1541 u26 26),(R Z5223 u87 87),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2297 45),Z5974,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z326,Z3493,(R (R Z7311 u16 16) u94 94),Z326⟩,⟨Z1065,Z4596,Z1065,Z1065⟩,⟨Z1778,Z5371,Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R Z6498 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3683,(R Z7459 u94 94),(R u90 Z501 90)⟩,⟨(R u56 Z1221 56),Z4806,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z1964 u54 54),Z5506,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6797 u94 94),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z724,Z4024,(R Z7634 u94 94),Z724⟩,⟨Z1408,Z4946,Z1408,Z1408⟩,⟨(R Z2100 u120 120),Z5715,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2986,(R Z6934 u70 70),Z2986,Z2986⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3052,(R Z6965 u70 70),(R u1 Z18 1)⟩,⟨(R u78 Z806 78),Z4100,Z7675,(R u78 Z806 78)⟩,⟨(R u90 Z1441 90),Z4996,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2203,Z5758,Z2203,Z2203⟩⟩,⟨⟨Z180,Z3324,Z7115,Z180⟩,⟨Z997,(R Z4400 u87 87),Z997,Z997⟩,⟨(R u127 Z1605 127),Z5274,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 Z2331 45),Z6110,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z363,Z3546,(R (R Z7363 u16 16) u94 94),Z363⟩,⟨Z1112,Z4684,Z1112,Z1112⟩,⟨Z1841,Z5410,Z1841,Z1841⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6715 u16 16) u70 70),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z565,Z3765,Z7517,Z565⟩,⟨(R u90 Z1284 90),Z4849,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2029,(R Z5554 u87 87),Z2029,Z2029⟩,⟨Z2787,Z6834,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3102,(R Z6995 u70 70),(R u1 Z36 1)⟩,⟨Z828,Z4228,(R Z7770 u94 94),Z828⟩,⟨Z1459,Z5024,Z1459,Z1459⟩,⟨(R u107 Z2233 107),Z5789,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3378,Z7155,(R u1 Z206 1)⟩,⟨Z1018,Z4516,Z1018,Z1018⟩,⟨(R Z1646 u16 16),Z5305,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6302,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z398,Z3599,Z7403,Z398⟩,⟨Z1158,Z4743,Z1158,Z1158⟩,⟨Z1875,Z5452,Z1875,Z1875⟩,⟨(R u113 Z2617 113),Z6738,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z608,Z3842,Z7555,Z608⟩,⟨(R u90 Z1349 90),Z4873,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u56 Z2055 56),Z5653,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6864,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3158,(R Z7058 u16 16),Z88⟩,⟨(R u90 Z920 90),Z4296,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1506,Z5193,Z1506,Z1506⟩,⟨(R u43 Z2252 43),Z5830,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R Z272 u14 14),Z3436,Z7233,(R Z272 u14 14)⟩,⟨Z1034,Z4559,Z1034,Z1034⟩,⟨Z1742,Z5352,Z1742,Z1742⟩,⟨(R u49 Z2496 49),Z6430,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z463,Z3649,Z7432,Z463⟩,⟨(R u56 Z1205 56),Z4787,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 Z1898 45),Z5482,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2675 u120 120),(R Z6771 u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u109 Z659 109),Z3892,Z7594,(R u109 Z659 109)⟩,⟨Z1388,Z4901,Z1388,Z1388⟩,⟨Z2077,Z5691,Z2077,Z2077⟩,⟨(R Z2970 u26 26),(R Z6898 u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨Z147,(R u64 Z3276 64),(R Z7086 u94 94),Z147⟩,⟨Z970,Z4348,Z970,Z970⟩,⟨Z1572,(R Z5232 u87 87),Z1572,Z1572⟩,⟨(R u45 Z2308 45),Z5990,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z333,Z3500,(R Z7320 u16 16),Z333⟩,⟨Z1077,Z4614,Z1077,Z1077⟩,⟨Z1782,Z5377,Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z6534 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3708,Z7469,(R u90 Z505 90)⟩,⟨Z1241,Z4811,Z1241,Z1241⟩,⟨(R u118 Z1972 118),(R Z5527 u87 87),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u113 Z2720 113),Z6804,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z749 u16 16),Z4032,Z7644,(R Z749 u16 16)⟩,⟨Z1412,(R Z4952 u87 87),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5722,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2990 90),(R Z6938 u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3067,(R Z6971 u70 70),(R u65 Z22 65)⟩,⟨Z811,Z4110,(R Z7700 u94 94),Z811⟩,⟨Z1446,Z5002,Z1446,Z1446⟩,⟨(R u43 Z2212 43),Z5763,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z185,Z3339,Z7129,Z185⟩,⟨Z1001,(R Z4414 u87 87),Z1001,Z1001⟩,⟨(R u127 Z1617 127),Z5283,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 Z2337 45),Z6130,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z372,Z3557,(R Z7371 u16 16),Z372⟩,⟨(R u118 Z1128 118),Z4702,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1853,(R Z5421 u87 87),Z1853,Z1853⟩,⟨Z2575,(R Z6719 u70 70),Z2575,Z2575⟩⟩,⟨⟨(R Z588 u16 16),Z3774,Z7529,(R Z588 u16 16)⟩,⟨Z1293,Z4857,Z1293,Z1293⟩,⟨Z2041,(R Z5561 u87 87),Z2041,Z2041⟩,⟨(R u56 Z2797 56),Z6843,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 Z3115 45),(R (R Z7003 u70 70) u94 94),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4242,(R Z7777 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1468,Z5031,Z1468,Z1468⟩,⟨(R u107 Z2240 107),Z5799,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3394,Z7164,(R u65 Z233 65)⟩,⟨Z1022,Z4528,Z1022,Z1022⟩,⟨Z1668,Z5317,Z1668,Z1668⟩,⟨Z2476,Z6358,Z2476,Z2476⟩⟩,⟨⟨(R Z402 u70 70),Z3604,Z7412,(R Z402 u70 70)⟩,⟨Z1162,Z4748,Z1162,Z1162⟩,⟨Z1880,Z5461,Z1880,Z1880⟩,⟨(R u56 Z2645 56),Z6742,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z614,Z3848,Z7570,Z614⟩,⟨(R (R u90 Z1356 90) u94 94),Z4878,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u56 Z2059 56),Z5661,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2893,Z6872,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u118 Z3201 118),(R Z7065 u16 16),(R u1 Z102 1)⟩,⟨(R u90 Z926 90),Z4308,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1514 u94 94),Z5206,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2272 107),Z5844,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z305,Z3462,(R Z7295 u16 16),Z305⟩,⟨Z1038,Z4568,Z1038,Z1038⟩,⟨Z1754,Z5358,Z1754,Z1754⟩,⟨(R u113 Z2507 113),Z6454,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3656,(R Z7444 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1209,Z4792,Z1209,Z1209⟩,⟨(R u109 Z1925 109),Z5489,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2679 u120 120),Z6781,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u78 Z698 78),Z3986,(R Z7600 u94 94),(R u78 Z698 78)⟩,⟨Z1392,Z4930,Z1392,Z1392⟩,⟨Z2084,Z5700,Z2084,Z2084⟩,⟨Z2975,(R (R Z6917 u16 16) u70 70),Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z158,(R u64 Z3280 64),Z7095,Z158⟩,⟨(R Z984 u87 87),Z4358,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1577,Z5253,Z1577,Z1577⟩,⟨(R u109 Z2315 109),Z6007,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3506,(R Z7327 u16 16),(R Z347 u87 87)⟩,⟨Z1093,Z4628,Z1093,Z1093⟩,⟨(R u43 Z1801 43),Z5385,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2524 49),Z6558,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3719,(R Z7492 u94 94),(R u43 Z525 43)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z4818 u87 87),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u118 Z1986 118),(R Z5533 u87 87),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u118 Z2769 118),Z6811,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z755,Z4044,Z7649,Z755⟩,⟨Z1420,Z4961,Z1420,Z1420⟩,⟨Z2155,Z5730,Z2155,Z2155⟩,⟨Z2999,(R Z6943 u70 70),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3087,(R Z6975 u70 70),(R u65 Z26 65)⟩,⟨(R u78 Z816 78),Z4192,Z7713,(R u78 Z816 78)⟩,⟨(R u90 Z1450 90),Z5012,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2222 43),Z5771,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z189,Z3353,(R Z7137 u94 94),Z189⟩,⟨Z1005,Z4476,Z1005,Z1005⟩,⟨Z1627,Z5290,Z1627,Z1627⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6162,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z384,Z3575,(R Z7378 u16 16),Z384⟩,⟨Z1150,Z4724,Z1150,Z1150⟩,⟨Z1862,(R Z5425 u87 87),Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R Z6725 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z593,Z3800,(R Z7534 u94 94),Z593⟩,⟨(R u90 Z1335 90),Z4862,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2047 u111 111),(R Z5569 u87 87),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6849 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3137 109),(R Z7010 u70 70),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4258 u87 87),Z7797,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1475,Z5039,Z1475,Z1475⟩,⟨(R u43 Z2244 43),Z5809,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z250,Z3412,(R Z7182 u16 16),Z250⟩,⟨Z1026,Z4542,Z1026,Z1026⟩,⟨(R Z1676 u128 128),Z5324,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R (R Z2484 u111 111) u128 128),Z6378,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z3618,Z7417,(R u1 Z414 1)⟩,⟨Z1166,(R Z4770 u87 87),Z1166,Z1166⟩,⟨Z1884,Z5466,Z1884,Z1884⟩,⟨Z2652,Z6758,Z2652,Z2652⟩⟩,⟨⟨Z618,Z3859,Z7575,Z618⟩,⟨Z1361,Z4884,Z1361,Z1361⟩,⟨(R u56 Z2063 56),Z5670,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2928 113),(R Z6886 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3252 127),(R Z7073 u94 94),(R u65 Z118 65)⟩,⟨Z941,Z4326,Z941,Z941⟩,⟨Z1521,Z5215,Z1521,Z1521⟩,⟨(R u107 Z2276 107),Z5855,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z315,Z3467,(R Z7301 u16 16),Z315⟩,⟨Z1042,Z4580,Z1042,Z1042⟩,⟨Z1769,Z5364,Z1769,Z1769⟩,⟨(R u113 Z2511 113),Z6470,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3675,(R Z7454 u94 94),(R u78 Z496 78)⟩,⟨(R u56 Z1216 56),Z4797,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1943,Z5496,Z1943,Z1943⟩,⟨(R u49 Z2699 49),Z6788,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4008,Z7607,(R (R u78 Z720 78) u94 94)⟩,⟨Z1401,Z4937,Z1401,Z1401⟩,⟨Z2093,Z5710,Z2093,Z2093⟩,⟨(R u90 Z2982 90),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨Z162,(R u64 (R u56 Z3284 56) 64),Z7102,Z162⟩,⟨Z989,Z4364,Z989,Z989⟩,⟨Z1584,Z5263,Z1584,Z1584⟩,⟨(R u109 Z2323 109),(R Z6046 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3521,(R Z7338 u16 16),(R Z351 u87 87)⟩,⟨Z1097,Z4652,Z1097,Z1097⟩,⟨(R u107 Z1818 107),Z5392,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R Z6582 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3737,Z7502,(R u107 Z547 107)⟩,⟨Z1254,(R Z4823 u87 87),Z1254,Z1254⟩,⟨Z2017,(R Z5540 u87 87),Z2017,Z2017⟩,⟨(R u118 Z2779 118),Z6819,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z767,(R Z4068 u87 87),(R Z7655 u94 94),Z767⟩,⟨Z1430,(R Z4969 u87 87),Z1430,Z1430⟩,⟨Z2176,Z5740,Z2176,Z2176⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z6954 u70 70),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41493 ok41493)
