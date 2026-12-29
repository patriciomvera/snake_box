import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s31564 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 206149) (lf 16386952846444) (lf 3589)) (node (lf 49109675) (lf 16521179750484) (lf 49109675) (lf 49109675)) (node (lf 8389164252630158) (lf 16519547359272) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32408718029) (lf 16246166313022) (lf 32408718029) (lf 32408718029))) (node (node (lf 4758337232222555140) (lf 199555) (lf 8177090283216934) (lf 4758337232222555140)) (node (lf 6588486161) (lf 17336668023824) (lf 6588486161) (lf 6588486161)) (node (lf 8599858840176788) (lf 28476211254) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32409232049) (lf 12112897269768) (lf 32409232049) (lf 32409232049))) (node (node (lf 21647138441) (lf 34134096920) (lf 15970863194172) (lf 21647138441)) (node (lf 11126791401141292) (lf 23102248984) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 59095765) (lf 17347405463616) (lf 59095765) (lf 59095765)) (node (lf 65918651) (lf 15964957591564) (lf 65918651) (lf 65918651))) (node (node (lf 57750676) (lf 15418170064954) (lf 57750676) (lf 57750676)) (node (lf 5912387943877871624) (lf 17475986549790) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62245573) (lf 15352396292104) (lf 62245573) (lf 62245573)) (node (lf 208143) (lf 6908250634084366) (lf 208143) (lf 208143)))) (node (node (node (lf 99975) (lf 216399) (lf 8315216164049956) (lf 99975)) (node (lf 14641550861) (lf 17488621141116) (lf 14641550861) (lf 14641550861)) (node (lf 15192072781) (lf 23102254124) (lf 15192072781) (lf 15192072781)) (node (lf 17075330639) (lf 16785836349448) (lf 17075330639) (lf 17075330639))) (node (node (lf 13904191757451) (lf 10877022256144) (lf 16240641865770) (lf 13904191757451)) (node (lf 63267473) (lf 17474107506704) (lf 63267473) (lf 63267473)) (node (lf 126675) (lf 14043757707322) (lf 126675) (lf 126675)) (node (lf 65922739) (lf 16785836374024) (lf 65922739) (lf 65922739))) (node (node (lf 39660179) (lf 16518888349726) (lf 8317831799152708) (lf 39660179)) (node (lf 34275686047) (lf 17342305170456) (lf 34275686047) (lf 34275686047)) (node (lf 130783) (lf 8458844703336520) (lf 130783) (lf 130783)) (node (lf 17419646130396) (lf 16790399767564) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 42286737) (lf 27700010048) (lf 42286737) (lf 42286737)) (node (lf 8177645701663880) (lf 8880226900676638) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62770855) (lf 14522665423892) (lf 62770855) (lf 62770855)) (node (lf 213279) (lf 12116141563924) (lf 213279) (lf 213279)))) (node (node (node (lf 18098693) (lf 211297) (lf 16789594470436) (lf 18098693)) (node (lf 16241464267940) (lf 10877018848272) (lf 16241464267940) (lf 16241464267940)) (node (lf 30253883025) (lf 15416273436716) (lf 30253883025) (lf 30253883025)) (node (lf 66969323) (lf 12116138418184) (lf 66969323) (lf 66969323))) (node (node (lf 9501844199707654) (lf 14175560042000) (lf 15966568216624) (lf 9501844199707654)) (node (lf 84629) (lf 8458424870280208) (lf 84629) (lf 84629)) (node (lf 59093717) (lf 8951011720338490) (lf 59093717) (lf 59093717)) (node (lf 125669) (lf 8389841758244872) (lf 125669) (lf 125669))) (node (node (lf 8139287) (lf 34142485544) (lf 8139287) (lf 8139287)) (node (lf 5840188786643076100) (lf 16520084232216) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 6381115388755739682) (lf 8881057708419148) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 33356353) (lf 13494536666124) (lf 33356353) (lf 33356353))) (node (node (lf 5263725831013024772) (lf 14183098522696) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 10891856397) (lf 8954169058195486) (lf 10891856397) (lf 10891856397)) (node (lf 63296201) (lf 14522670142502) (lf 63296201) (lf 63296201)) (node (lf 208167) (lf 12116681580580) (lf 208167) (lf 208167)))) (node (node (node (lf 52236935) (lf 203117) (lf 12116923801638) (lf 52236935)) (node (lf 44912271) (lf 16512031150096) (lf 44912271) (lf 44912271)) (node (lf 8459670569717904) (lf 7895890987624492) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 15195742769) (lf 6203875186985992) (lf 15195742769) (lf 15195742769))) (node (node (lf 7258857692533894) (lf 21918923800) (lf 8389847126954032) (lf 7258857692533894)) (node (lf 16524801579) (lf 21223193624) (lf 16524801579) (lf 16524801579)) (node (lf 128735) (lf 14183613110336) (lf 128735) (lf 128735)) (node (lf 119513) (lf 22053668876) (lf 119513) (lf 119513))) (node (node (lf 15482395) (lf 27431573558) (lf 15482395) (lf 15482395)) (node (lf 5876288089845695494) (lf 21223198750) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 117349) (lf 8459670947676244) (lf 117349) (lf 117349)) (node (lf 205711) (lf 21512091662) (lf 205711) (lf 205711))) (node (node (lf 5513169417) (lf 17344739735628) (lf 5513169417) (lf 5513169417)) (node (lf 16247379040970) (lf 13768878748712) (lf 16247379040970) (lf 16247379040970)) (node (lf 16806894157) (lf 28366108720) (lf 16806894157) (lf 16806894157)) (node (lf 205107) (lf 16791216646192) (lf 205107) (lf 205107))))) (node (node (node (node (lf 9735) (lf 213321) (lf 11429460593700) (lf 9735)) (node (lf 61699755) (lf 16522790363232) (lf 61699755) (lf 61699755)) (node (lf 13040393805) (lf 17482160576552) (lf 13040393805) (lf 13040393805)) (node (lf 32408705709) (lf 9776422983688) (lf 32408705709) (lf 32408705709))) (node (node (lf 13763258682500) (lf 219517) (lf 12117460672554) (lf 13763258682500)) (node (lf 15179471377) (lf 7471888054907920) (lf 15179471377) (lf 15179471377)) (node (lf 42567) (lf 34124365878) (lf 42567) (lf 42567)) (node (lf 32407659185) (lf 8174887233413128) (lf 32407659185) (lf 32407659185))) (node (node (lf 28093784719) (lf 13425303909406) (lf 16248963387452) (lf 28093784719)) (node (lf 8740697655) (lf 15416273426456) (lf 8740697655) (lf 8740697655)) (node (lf 58043085) (lf 17488603052096) (lf 58043085) (lf 58043085)) (node (lf 32828013) (lf 11704602217484) (lf 32828013) (lf 32828013))) (node (node (lf 10069198377858070) (lf 17343529416762) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 31325523593) (lf 8457052359783454) (lf 31325523593) (lf 31325523593)) (node (lf 60132005) (lf 28364526604) (lf 60132005) (lf 60132005)) (node (lf 216337) (lf 13488094214158) (lf 216337) (lf 216337)))) (node (node (node (lf 83603) (lf 212309) (lf 6908253586874404) (lf 83603)) (node (lf 8200149517) (lf 19341520912) (lf 8200149517) (lf 8200149517)) (node (lf 13040390673) (lf 12804924929068) (lf 13040390673) (lf 13040390673)) (node (lf 12886153900117070) (lf 5991119685426184) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 9432437527680004) (lf 26210233360) (lf 8175853869497386) (lf 9432437527680004)) (node (lf 10770410849977362) (lf 7895062595801104) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 114327) (lf 16517668307002) (lf 114327) (lf 114327)) (node (lf 16807938645) (lf 8316586795498504) (lf 16807938645) (lf 16807938645))) (node (node (lf 7400970914441363) (lf 17480961031198) (lf 8319482677219408) (lf 7400970914441363)) (node (lf 17071677) (lf 27669331992) (lf 17071677) (lf 17071677)) (node (lf 30255981217) (lf 8881881805275208) (lf 30255981217) (lf 30255981217)) (node (lf 33349183) (lf 14317294477324) (lf 33349183) (lf 33349183))) (node (node (lf 18979) (lf 30115938368) (lf 18979) (lf 18979)) (node (lf 28088907) (lf 8880501778585630) (lf 28088907) (lf 28088907)) (node (lf 119401) (lf 29974151206) (lf 119401) (lf 119401)) (node (lf 220447) (lf 5851895635134484) (lf 220447) (lf 220447)))) (node (node (node (lf 51712645) (lf 218465) (lf 8316590553594916) (lf 51712645)) (node (lf 31721609892) (lf 7188488930737168) (lf 31721609892) (lf 31721609892)) (node (lf 28105347729) (lf 7261747651579948) (lf 28105347729) (lf 28105347729)) (node (lf 66969295) (lf 15964429144072) (lf 66969295) (lf 66969295))) (node (node (lf 27821153931) (lf 15415078076432) (lf 6909217270168624) (lf 27821153931)) (node (lf 32795871380) (lf 8458837187143696) (lf 32795871380) (lf 32795871380)) (node (lf 115417) (lf 8881879926227002) (lf 115417) (lf 115417)) (node (lf 66448085) (lf 11289062546444) (lf 66448085) (lf 66448085))) (node (node (lf 41758355) (lf 14179340426284) (lf 41758355) (lf 41758355)) (node (lf 30789702341) (lf 17482429013016) (lf 30789702341) (lf 30789702341)) (node (lf 117443) (lf 8952251086848076) (lf 117443) (lf 117443)) (node (lf 32825953) (lf 16380765699084) (lf 32825953) (lf 32825953))) (node (node (lf 60119717) (lf 15420057501768) (lf 60119717) (lf 60119717)) (node (lf 5984586550283113540) (lf 13766999693352) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 28628523) (lf 15348110221354) (lf 28628523) (lf 28628523)) (node (lf 203051) (lf 16239850215460) (lf 203051) (lf 203051)))) (node (node (node (lf 43855495) (lf 201071) (lf 13078997006374) (lf 43855495)) (node (lf 62740111) (lf 6556132301101072) (lf 62740111) (lf 62740111)) (node (lf 108227) (lf 8881878047178796) (lf 108227) (lf 108227)) (node (lf 29678161) (lf 7329775102217224) (lf 29678161) (lf 29678161))) (node (node (lf 10876100109) (lf 42762264) (lf 8316592432643122) (lf 10876100109)) (node (lf 33738815147) (lf 17475986537496) (lf 33738815147) (lf 33738815147)) (node (lf 108187) (lf 17344721098816) (lf 108187) (lf 108187)) (node (lf 32831035) (lf 41973772) (lf 32831035) (lf 32831035))) (node (node (lf 95899) (lf 32263430198) (lf 95899) (lf 95899)) (node (lf 60661447) (lf 6556134180149278) (lf 60661447) (lf 60661447)) (node (lf 27576869) (lf 8953351672225876) (lf 27576869) (lf 27576869)) (node (lf 222127) (lf 5992632319232014) (lf 222127) (lf 222127))) (node (node (lf 14103629321) (lf 14596229081166) (lf 14103629321) (lf 14103629321)) (node (lf 14919441935) (lf 26862452776) (lf 14919441935) (lf 14919441935)) (node (lf 6561611630829422668) (lf 14317295280176) (lf 6561611630829422668) (lf 6561611630829422668)) (node (lf 203069) (lf 26348652604) (lf 203069) (lf 203069))))) (node (node (node (node (lf 69253) (lf 211277) (lf 8314941286140964) (lf 69253)) (node (lf 8200149547) (lf 17484863044704) (lf 8200149547) (lf 8200149547)) (node (lf 15187877449) (lf 16521157978152) (lf 15187877449) (lf 15187877449)) (node (lf 34019318445) (lf 11700575672328) (lf 34019318445) (lf 34019318445))) (node (node (lf 3938827) (lf 199041) (lf 8174891796815914) (lf 3938827)) (node (lf 15183667729) (lf 8949631693648912) (lf 15183667729) (lf 15183667729)) (node (lf 60951) (lf 16521157978166) (lf 60951) (lf 60951)) (node (lf 16593399685296) (lf 7330599735944200) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 28097979017) (lf 13770109259806) (lf 16799526607932) (lf 28097979017)) (node (lf 17062723127) (lf 16804888) (lf 17062723127) (lf 17062723127)) (node (lf 113357) (lf 8458294947518536) (lf 113357) (lf 113357)) (node (lf 16807942717) (lf 12117457523724) (lf 16807942717) (lf 16807942717))) (node (node (lf 21650814607) (lf 17480968371258) (lf 21650814607) (lf 21650814607)) (node (lf 31329718981) (lf 14177439088670) (lf 31329718981) (lf 31329718981)) (node (lf 27577895) (lf 55343116) (lf 27577895) (lf 27577895)) (node (lf 206101) (lf 16374323247118) (lf 206101) (lf 206101)))) (node (node (node (lf 3412485) (lf 210263) (lf 8597103459721252) (lf 3412485)) (node (lf 14645746213) (lf 14175560019984) (lf 14645746213) (lf 14645746213)) (node (lf 28105874121) (lf 7894104281216044) (lf 28105874121) (lf 28105874121)) (node (lf 63299307) (lf 6905913366551560) (lf 63299307) (lf 63299307))) (node (node (lf 9434640309031940) (lf 21915271184) (lf 8177090820087850) (lf 9434640309031940)) (node (lf 63796915) (lf 7262018771392528) (lf 63796915) (lf 63796915)) (node (lf 8670640303869078) (lf 8458018190561338) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66448115) (lf 8176261622958088) (lf 66448115) (lf 66448115))) (node (node (lf 9716662359303172) (lf 42762280) (lf 8601232533936208) (lf 9716662359303172)) (node (lf 99907) (lf 33855406104) (lf 99907) (lf 99907)) (node (lf 15491736379552) (lf 8954174695340104) (lf 15491736379552) (lf 15491736379552)) (node (lf 34290392767) (lf 14317562913804) (lf 34290392767) (lf 34290392767))) (node (node (lf 84643) (lf 33865660480) (lf 84643) (lf 84643)) (node (lf 53843595) (lf 8458839066191902) (lf 53843595) (lf 53843595)) (node (lf 12674084653010984) (lf 29980442686) (lf 12674084653010984) (lf 12674084653010984)) (node (lf 204069) (lf 12114507882516) (lf 204069) (lf 204069)))) (node (node (node (lf 69127) (lf 202083) (lf 8317827504185380) (lf 69127)) (node (lf 62743211) (lf 8877338803584016) (lf 62743211) (lf 62743211)) (node (lf 32405562057) (lf 8880228779724844) (lf 32405562057) (lf 32405562057)) (node (lf 29679213) (lf 11288263542792) (lf 29679213) (lf 29679213))) (node (node (lf 41755279) (lf 16512031163920) (lf 7331842055243824) (lf 41755279)) (node (lf 10915272581735446) (lf 8881874289082384) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 42523) (lf 8954172816291898) (lf 42523) (lf 42523)) (node (lf 130807) (lf 13075775757324) (lf 130807) (lf 130807))) (node (node (lf 19244814706696) (lf 17340436379692) (lf 19244814706696) (lf 19244814706696)) (node (lf 7473132551373956) (lf 16522768597016) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 118467) (lf 8881057976854606) (lf 118467) (lf 118467)) (node (lf 26405223055424) (lf 16793889441804) (lf 26405223055424) (lf 26405223055424))) (node (node (lf 85543) (lf 17344202864712) (lf 85543) (lf 85543)) (node (lf 31864494795) (lf 15416273426472) (lf 31864494795) (lf 31864494795)) (node (lf 62248651) (lf 14525355555882) (lf 62248651) (lf 62248651)) (node (lf 198961) (lf 22858987562) (lf 198961) (lf 198961)))) (node (node (node (lf 3359904263) (lf 215409) (lf 16240104994854) (lf 3359904263)) (node (lf 62750351) (lf 7259819748120592) (lf 62750351) (lf 62750351)) (node (lf 15725791765) (lf 8954170937243692) (lf 15725791765) (lf 15725791765)) (node (lf 15194169905) (lf 6204150064894984) (lf 15194169905) (lf 15194169905))) (node (node (lf 6581131785) (lf 27691621400) (lf 16243326221372) (lf 6581131785)) (node (lf 17205419664538) (lf 26862440472) (lf 17205419664538) (lf 17205419664538)) (node (lf 8811378329097370) (lf 16520352668736) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 66976507) (lf 31717382156) (lf 66976507) (lf 66976507))) (node (node (lf 49100435) (lf 26221248570) (lf 49100435) (lf 49100435)) (node (lf 102985) (lf 8456090287101982) (lf 102985) (lf 102985)) (node (lf 30722629) (lf 8954177916565600) (lf 30722629) (lf 30722629)) (node (lf 199949) (lf 8314800894396430) (lf 199949) (lf 199949))) (node (node (lf 14105727497) (lf 16520374444110) (lf 14105727497) (lf 14105727497)) (node (lf 6020685853485732878) (lf 30089969704) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 6561611630827837484) (lf 28371355708) (lf 6561611630827837484) (lf 6561611630827837484)) (node (lf 211265) (lf 31985818684) (lf 211265) (lf 211265))))) (node (node (node (node (lf 99973) (lf 221517) (lf 6696735035905060) (lf 99973)) (node (lf 6051088909) (lf 17487010528368) (lf 6051088909) (lf 6051088909)) (node (lf 15187877393) (lf 17484844941352) (lf 15187877393) (lf 15187877393)) (node (lf 8882986311850156) (lf 13074970449928) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 44899979) (lf 34142485539) (lf 13079533877290) (lf 44899979)) (node (lf 10703754299201552) (lf 14587878473744) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 111303) (lf 17349552955446) (lf 111303) (lf 111303)) (node (lf 30729779) (lf 14311925774344) (lf 30729779) (lf 30729779))) (node (node (lf 14317315498638) (lf 14590448019486) (lf 8319480261300286) (lf 14317315498638)) (node (lf 17062196767) (lf 24981304344) (lf 17062196767) (lf 17062196767)) (node (lf 65119) (lf 7895482428857416) (lf 65119) (lf 65119)) (node (lf 17419646130396) (lf 14316489167884) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 7821947101064334) (lf 27431573568) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8177645701663940) (lf 17338547077150) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 64869095) (lf 29972569102) (lf 64869095) (lf 64869095)) (node (lf 217369) (lf 8316587600804878) (lf 217369) (lf 217369)))) (node (node (node (lf 5511685) (lf 221527) (lf 14315683870756) (lf 5511685)) (node (lf 31856089771) (lf 17336668008464) (lf 31856089771) (lf 31856089771)) (node (lf 30253883081) (lf 13766999703596) (lf 30253883081) (lf 30253883081)) (node (lf 34288819919) (lf 8383657005292552) (lf 34288819919) (lf 34288819919))) (node (node (lf 4165213703) (lf 14040688531472) (lf 7330605104653360) (lf 4165213703)) (node (lf 125619) (lf 8880499899537424) (lf 125619) (lf 125619)) (node (lf 23374361) (lf 8880505536682042) (lf 23374361) (lf 23374361)) (node (lf 66448115) (lf 8317823746088968) (lf 66448115) (lf 66448115))) (node (node (lf 76421) (lf 32255041576) (lf 76421) (lf 76421)) (node (lf 102083) (lf 16519547359256) (lf 102083) (lf 102083)) (node (lf 58981) (lf 8880645391555660) (lf 58981) (lf 58981)) (node (lf 17556546632894) (lf 31165806604) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 84517) (lf 34134096960) (lf 84517) (lf 84517)) (node (lf 105037) (lf 8881876168130590) (lf 105037) (lf 105037)) (node (lf 61198025) (lf 28362962980) (lf 61198025) (lf 61198025)) (node (lf 200999) (lf 13488899520532) (lf 200999) (lf 200999)))) (node (node (node (lf 18632199) (lf 207209) (lf 8390120394250276) (lf 18632199)) (node (lf 50160271) (lf 19344150544) (lf 50160271) (lf 50160271)) (node (lf 8459670569720008) (lf 8950872402335788) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 15195755089) (lf 8174062599686152) (lf 15195755089) (lf 15195755089))) (node (node (lf 54337163) (lf 17343518406672) (lf 8177091625394224) (lf 54337163)) (node (lf 8471737899) (lf 8954167179147280) (lf 8471737899) (lf 8471737899)) (node (lf 113363) (lf 15420031537216) (lf 113363) (lf 113363)) (node (lf 126709) (lf 11702186289164) (lf 126709) (lf 126709))) (node (node (lf 19253271211016) (lf 26221245494) (lf 19253271211016) (lf 19253271211016)) (node (lf 101959) (lf 17486992433176) (lf 101959) (lf 101959)) (node (lf 120483) (lf 8952251355283534) (lf 120483) (lf 120483)) (node (lf 199939) (lf 16386939738124) (lf 199939) (lf 199939))) (node (node (lf 10351222038742022) (lf 14183643782220) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 31867640517) (lf 16804904) (lf 31867640517) (lf 31867640517)) (node (lf 62772907) (lf 16246161070122) (lf 62772907) (lf 62772907)) (node (lf 208177) (lf 13492681738288) (lf 208177) (lf 208177)))) (node (node (node (lf 9804456457) (lf 207221) (lf 8175853332626470) (lf 9804456457)) (node (lf 16380783053966) (lf 8948669620967440) (lf 16380783053966) (lf 16380783053966)) (node (lf 32939281045) (lf 17342305170486) (lf 32939281045) (lf 32939281045)) (node (lf 32409246417) (lf 7330049980126216) (lf 32409246417) (lf 32409246417))) (node (node (lf 9575649051678728) (lf 32255041560) (lf 15969252575292) (lf 9575649051678728)) (node (lf 16794286651) (lf 33855393816) (lf 16794286651) (lf 16794286651)) (node (lf 32817757) (lf 16521157978176) (lf 32817757) (lf 32817757)) (node (lf 66975475) (lf 22027454476) (lf 66975475) (lf 66975475))) (node (node (lf 42022036) (lf 14044994508858) (lf 42022036) (lf 42022036)) (node (lf 14114132489) (lf 21223205918) (lf 14114132489) (lf 14114132489)) (node (lf 64344805) (lf 14523467587592) (lf 64344805) (lf 64344805)) (node (lf 197903) (lf 7330050785432590) (lf 197903) (lf 197903))) (node (node (lf 10492234943190562) (lf 17345008171086) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 32132931215) (lf 14045636759592) (lf 32132931215) (lf 32132931215)) (node (lf 34019333837) (lf 32804497468) (lf 34019333837) (lf 34019333837)) (node (lf 198981) (lf 16793095694398) (lf 198981) (lf 198981)))))) (node (node (node (node (node (lf 5637) (lf 209221) (lf 16799269709932) (lf 5637)) (node (lf 45438603) (lf 17483244043348) (lf 45438603) (lf 45438603)) (node (lf 8389164117101710) (lf 17344184225832) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32408717997) (lf 16383605267518) (lf 32408717997) (lf 32408717997))) (node (node (lf 27015844487) (lf 201607) (lf 8599302751428646) (lf 27015844487)) (node (lf 15179471401) (lf 12801166832656) (lf 15179471401) (lf 15179471401)) (node (lf 8600133718083732) (lf 30089969718) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32408720081) (lf 6697143594672136) (lf 32408720081) (lf 32408720081))) (node (node (lf 23794622089) (lf 34142485528) (lf 16245742149692) (lf 23794622089)) (node (lf 21732013667372) (lf 13766999693336) (lf 21732013667372) (lf 21732013667372)) (node (lf 59095757) (lf 17484844941376) (lf 59095757) (lf 59095757)) (node (lf 8954181570909370) (lf 16239836547084) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 57753748) (lf 15419384053818) (lf 57753748) (lf 57753748)) (node (lf 28104298181) (lf 12803045880862) (lf 28104298181) (lf 28104298181)) (node (lf 62245541) (lf 58540044) (lf 62245541) (lf 62245541)) (node (lf 211217) (lf 7330463102296078) (lf 211217) (lf 211217)))) (node (node (node (lf 75403) (lf 221519) (lf 8385584908751908) (lf 75403)) (node (lf 8200149541) (lf 10877012553744) (lf 8200149541) (lf 8200149541)) (node (lf 13040392721) (lf 15416273431596) (lf 13040392721) (lf 13040392721)) (node (lf 12886153900119142) (lf 11014210853896) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 10339228171) (lf 13421542128656) (lf 16378081343530) (lf 10339228171)) (node (lf 32392960657) (lf 7191375148781584) (lf 32392960657) (lf 32392960657)) (node (lf 108183) (lf 14181197185082) (lf 108183) (lf 108183)) (node (lf 8813030826419378) (lf 6909211901459464) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 40708755) (lf 17339227109406) (lf 8388200543854660) (lf 40708755)) (node (lf 66944671) (lf 17479744648216) (lf 66944671) (lf 66944671)) (node (lf 114335) (lf 8881057171548232) (lf 114335) (lf 114335)) (node (lf 34021169372) (lf 23638073356) (lf 34021169372) (lf 34021169372))) (node (node (lf 59064991) (lf 28496930880) (lf 59064991) (lf 59064991)) (node (lf 8177645701662856) (lf 8950595645378590) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 64868007) (lf 28358768660) (lf 64868007) (lf 64868007)) (node (lf 215327) (lf 21513664532) (lf 215327) (lf 215327)))) (node (node (node (lf 18106885) (lf 213345) (lf 6909215659555876) (lf 18106885)) (node (lf 16241464267940) (lf 6555170228419600) (lf 16241464267940) (lf 16241464267940)) (node (lf 32401366673) (lf 16515789258796) (lf 32401366673) (lf 32401366673)) (node (lf 34288291535) (lf 21510518792) (lf 34288291535) (lf 34288291535))) (node (node (lf 9505142734590982) (lf 14182422453264) (lf 16241447172144) (lf 9505142734590982)) (node (lf 125605) (lf 8880637338491920) (lf 125605) (lf 125605)) (node (lf 56994505) (lf 8458842824288314) (lf 56994505) (lf 56994505)) (node (lf 125653) (lf 8390116636153864) (lf 125653) (lf 125653))) (node (node (lf 14430743) (lf 13425307579436) (lf 14430743) (lf 14430743)) (node (lf 5840189336398889988) (lf 17344721098776) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 118501) (lf 8951426453121100) (lf 118501) (lf 118501)) (node (lf 33350241) (lf 14319173532684) (lf 33350241) (lf 33350241))) (node (node (lf 10280713976038404) (lf 14183106911304) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 14651005453) (lf 23099627560) (lf 14651005453) (lf 14651005453)) (node (lf 16524007557320) (lf 29974100006) (lf 16524007557320) (lf 16524007557320)) (node (lf 216361) (lf 22053681188) (lf 216361) (lf 216361)))) (node (node (node (lf 39657095) (lf 207213) (lf 6697147621204006) (lf 39657095)) (node (lf 62740135) (lf 17336668016656) (lf 62740135) (lf 62740135)) (node (lf 8459670569193616) (lf 8881053413451820) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 29678185) (lf 11425702497288) (lf 29678185) (lf 29678185))) (node (node (lf 74257) (lf 26213891096) (lf 8390122004863024) (lf 74257)) (node (lf 8471209515) (lf 13765120637976) (lf 8471209515) (lf 8471209515)) (node (lf 114331) (lf 14595931543616) (lf 114331) (lf 114331)) (node (lf 33081643224) (lf 22322105356) (lf 33081643224) (lf 33081643224))) (node (node (lf 81563) (lf 30107549750) (lf 81563) (lf 81563)) (node (lf 54366919) (lf 13765120643102) (lf 54366919) (lf 54366919)) (node (lf 28627557) (lf 8881883415887956) (lf 28627557) (lf 28627557)) (node (lf 206083) (lf 14315163262990) (lf 206083) (lf 206083))) (node (node (lf 14103629349) (lf 17482170301516) (lf 14103629349) (lf 14103629349)) (node (lf 16247378252996) (lf 15418152481832) (lf 16247378252996) (lf 16247378252996)) (node (lf 16806894125) (lf 29976721456) (lf 16806894125) (lf 16806894125)) (node (lf 210231) (lf 23932729394) (lf 210231) (lf 210231))))) (node (node (node (node (lf 9739) (lf 214345) (lf 6696460157996068) (lf 9739)) (node (lf 8245948021818506) (lf 17347415701600) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 15187877453) (lf 15420836846632) (lf 15187877453) (lf 15187877453)) (node (lf 34019330765) (lf 10188741416968) (lf 34019330765) (lf 34019330765))) (node (node (lf 26879528068) (lf 211867) (lf 6697148158074922) (lf 26879528068)) (node (lf 8737018385) (lf 7894100523119632) (lf 8737018385) (lf 8737018385)) (node (lf 42519) (lf 17481623703606) (lf 42519) (lf 42519)) (node (lf 16593399697616) (lf 8315624722817032) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 28097979023) (lf 21918941214) (lf 16386402865212) (lf 28097979023)) (node (lf 8740697631) (lf 16515789248536) (lf 8740697631) (lf 8740697631)) (node (lf 66435797) (lf 7262026287585352) (lf 66435797) (lf 66435797)) (node (lf 32827965) (lf 22295890956) (lf 32827965) (lf 32827965))) (node (node (lf 10069198377858062) (lf 17479744648227) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 29180138181) (lf 8949633572697118) (lf 29180138181) (lf 29180138181)) (node (lf 8601235784829092) (lf 29975139340) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 220433) (lf 14312731080718) (lf 220433) (lf 220433)))) (node (node (node (lf 99987) (lf 214357) (lf 7330466055086116) (lf 99987)) (node (lf 14645748269) (lf 12801165242384) (lf 14645748269) (lf 14645748269)) (node (lf 15187874321) (lf 7049679344792620) (lf 15187874321) (lf 15187874321)) (node (lf 12886153764588622) (lf 6202225919532040) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 9434636550935556) (lf 12803737941008) (lf 8316591358901290) (lf 9434636550935556)) (node (lf 10774259678340642) (lf 8458012553416720) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 126663) (lf 17342305173562) (lf 126663) (lf 126663)) (node (lf 25580319073380) (lf 8386955540200456) (lf 25580319073380) (lf 25580319073380))) (node (node (lf 76309) (lf 23128201256) (lf 8389851421921360) (lf 76309)) (node (lf 17071665) (lf 28476211224) (lf 17071665) (lf 17071665)) (node (lf 15491736383696) (lf 8952250549977160) (lf 15491736383696) (lf 15491736383696)) (node (lf 6885977045520137278) (lf 15966568210444) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 20003) (lf 32255041600) (lf 20003) (lf 20003)) (node (lf 20223499) (lf 8950870523287582) (lf 20223499) (lf 20223499)) (node (lf 15194165801) (lf 28364587050) (lf 15194165801) (lf 15194165801)) (node (lf 198949) (lf 11427313110036) (lf 198949) (lf 198949)))) (node (node (node (lf 43330181) (lf 220075) (lf 7331840444631076) (lf 43330181)) (node (lf 46487207) (lf 7258857675439120) (lf 46487207) (lf 46487207)) (node (lf 32405562061) (lf 7472853885685804) (lf 32405562061) (lf 32405562061)) (node (lf 8953355324476622) (lf 5851894024521736) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 21378702983) (lf 15412515341840) (lf 7331429738380336) (lf 21378702983)) (node (lf 8470160935) (lf 8881049655355408) (lf 8470160935) (lf 8470160935)) (node (lf 111305) (lf 8952248670928954) (lf 111305) (lf 111305)) (node (lf 31254071) (lf 11701380979724) (lf 31254071) (lf 31254071))) (node (node (lf 41758343) (lf 14182429793324) (lf 41758343) (lf 41758343)) (node (lf 30791799493) (lf 16521157978136) (lf 30791799493) (lf 30791799493)) (node (lf 117411) (lf 8882981853782092) (lf 117411) (lf 117411)) (node (lf 32825921) (lf 14319978842124) (lf 32825921) (lf 32825921))) (node (node (lf 30781295237) (lf 16519560749128) (lf 30781295237) (lf 30781295237)) (node (lf 5984022775292528652) (lf 14041878648872) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 29152811) (lf 14523744937002) (lf 29152811) (lf 29152811)) (node (lf 204075) (lf 22322116646) (lf 204075) (lf 204075)))) (node (node (node (lf 52252295) (lf 203119) (lf 13491315439654) (lf 52252295)) (node (lf 50155151) (lf 11839094151184) (lf 50155151) (lf 50155151)) (node (lf 124627) (lf 8952246791880748) (lf 124627) (lf 124627)) (node (lf 29678129) (lf 8174200038640648) (lf 29678129) (lf 29678129))) (node (node (lf 6581132809) (lf 51150872) (lf 13494536666172) (lf 6581132809)) (node (lf 33737762475) (lf 23097004056) (lf 33737762475) (lf 33737762475)) (node (lf 128715) (lf 17482160576576) (lf 128715) (lf 128715)) (node (lf 33355323) (lf 25543343116) (lf 33355323) (lf 33355323))) (node (node (lf 41760403) (lf 34134096950) (lf 41760403) (lf 41760403)) (node (lf 54365831) (lf 11840973199390) (lf 54365831) (lf 54365831)) (node (lf 30726757) (lf 8954176305952852) (lf 30726757) (lf 30726757)) (node (lf 198921) (lf 6203738553337870) (lf 198921) (lf 198921))) (node (node (lf 6587435529) (lf 15420854419534) (lf 6587435529) (lf 6587435529)) (node (lf 14918915599) (lf 27400372264) (lf 14918915599) (lf 14918915599)) (node (lf 6561611630829422636) (lf 15971284734000) (lf 6561611630829422636) (lf 6561611630829422636)) (node (lf 205117) (lf 27959271484) (lf 205117) (lf 205117))))) (node (node (node (node (lf 71301) (lf 212301) (lf 8385310030842916) (lf 71301)) (node (lf 6588487181) (lf 17349563185264) (lf 6588487181) (lf 6588487181)) (node (lf 10892382737) (lf 17345794844712) (lf 10892382737) (lf 10892382737)) (node (lf 8882986311862476) (lf 12112894105608) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 11278859) (lf 201089) (lf 8315629286219818) (lf 11278859)) (node (lf 10700453749739536) (lf 13763241607184) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 6165082517612825622) (lf 16522768597046) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 16593398636720) (lf 8315762161771528) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 28097987217) (lf 14040692201502) (lf 7331843934292030) (lf 28097987217)) (node (lf 17062723103) (lf 32241642520) (lf 17062723103) (lf 17062723103)) (node (lf 129757) (lf 8880507415730248) (lf 129757) (lf 129757)) (node (lf 6849877879488034876) (lf 22832763916) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 21650812559) (lf 26886312000) (lf 21650812559) (lf 21650812559)) (node (lf 31325522569) (lf 14589757521950) (lf 31325522569) (lf 31325522569)) (node (lf 29150759) (lf 58488844) (lf 29150759) (lf 29150759)) (node (lf 211225) (lf 16786641680398) (lf 211225) (lf 211225)))) (node (node (node (lf 5509637) (lf 213335) (lf 12254094320676) (lf 5509637)) (node (lf 14641547789) (lf 14587878453264) (lf 14641547789) (lf 14641547789)) (node (lf 30253883085) (lf 8457054238831660) (lf 30253883085) (lf 30253883085)) (node (lf 34288819943) (lf 7328125834763272) (lf 34288819943) (lf 34288819943))) (node (node (lf 9434640309819908) (lf 19344949264) (lf 8317828309491754) (lf 9434640309819908)) (node (lf 16655124874386) (lf 7473125005498384) (lf 16655124874386) (lf 16655124874386)) (node (lf 111193) (lf 8880230658773050) (lf 111193) (lf 111193)) (node (lf 64349909) (lf 8316999112361992) (lf 64349909) (lf 64349909))) (node (node (lf 18977855382532) (lf 51150888) (lf 8390129521055848) (lf 18977855382532)) (node (lf 35395) (lf 34124365848) (lf 35395) (lf 35395)) (node (lf 15491735330976) (lf 7473270497516620) (lf 15491735330976) (lf 15491735330976)) (node (lf 17557085609182) (lf 25517651980) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 85667) (lf 33855407680) (lf 85667) (lf 85667)) (node (lf 61710027) (lf 8881051534403614) (lf 61710027) (lf 61710027)) (node (lf 12674084652486696) (lf 14522669618212) (lf 12674084652486696) (lf 12674084652486696)) (node (lf 207141) (lf 7330463907602452) (lf 207141) (lf 207141)))) (node (node (node (lf 3936775) (lf 207203) (lf 8599302482993188) (lf 3936775)) (node (lf 50160295) (lf 8947707548285968) (lf 50160295) (lf 50160295)) (node (lf 30253879953) (lf 8950597524426796) (lf 30253879953) (lf 30253879953)) (node (lf 15195757137) (lf 6696318960945160) (lf 15195757137) (lf 15195757137))) (node (node (lf 54338191) (lf 16518884679696) (lf 8176266991667248) (lf 54338191)) (node (lf 10915272581729302) (lf 8952243033784336) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 38427) (lf 14045636759616) (lf 38427) (lf 38427)) (node (lf 126695) (lf 14312731057164) (lf 126695) (lf 126695))) (node (node (lf 9857674860046344) (lf 17343525746732) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8036082504795268) (lf 17347405463576) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 118435) (lf 8951426721556558) (lf 118435) (lf 118435)) (node (lf 26404951474240) (lf 16245742149644) (lf 26404951474240) (lf 26404951474240))) (node (node (lf 10347921624810502) (lf 17481633430600) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 31863445189) (lf 16515789248552) (lf 31863445189) (lf 31863445189)) (node (lf 62248619) (lf 14526160865322) (lf 62248619) (lf 62248619)) (node (lf 201009) (lf 16240655521834) (lf 201009) (lf 201009)))) (node (node (node (lf 9802355207) (lf 218023) (lf 16377544472614) (lf 9802355207)) (node (lf 13080367549582) (lf 7893138450438160) (lf 13080367549582) (lf 13080367549582)) (node (lf 6128983214411523140) (lf 24981304374) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 29663793) (lf 11700580406280) (lf 29663793) (lf 29663793))) (node (node (lf 10876099081) (lf 27700010008) (lf 16380765699132) (lf 10876099081)) (node (lf 17205419660442) (lf 27400359960) (lf 17205419660442) (lf 17205419660442)) (node (lf 113245) (lf 17344989535296) (lf 113245) (lf 113245)) (node (lf 66451187) (lf 11429454825484) (lf 66451187) (lf 66451187))) (node (node (lf 49100427) (lf 13768902611002) (lf 49100427) (lf 49100427)) (node (lf 14114132549) (lf 8878302755313694) (lf 14114132549) (lf 14114132549)) (node (lf 30722597) (lf 8954180064049264) (lf 30722597) (lf 30722597)) (node (lf 203021) (lf 11426507803662) (lf 203021) (lf 203021))) (node (node (lf 10417878186084360) (lf 17344989535267) (lf 10417878186084360) (lf 10417878186084360)) (node (lf 6020685853485730830) (lf 32241647656) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34020383467) (lf 29981968444) (lf 34020383467) (lf 34020383467)) (node (lf 215361) (lf 32791128124) (lf 215361) (lf 215361))))) (node (node (node (node (lf 71303) (lf 210255) (lf 6907841270010916) (lf 71303)) (node (lf 14641550885) (lf 17488603052067) (lf 14641550885) (lf 14641550885)) (node (lf 13040392777) (lf 17349552955432) (lf 13040392777) (lf 13040392777)) (node (lf 8882779749193900) (lf 13487288883208) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 53288587) (lf 21915250704) (lf 13491852310570) (lf 53288587)) (node (lf 10703754299199504) (lf 15412515340304) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 126681) (lf 17486992433206) (lf 126681) (lf 126681)) (node (lf 64875251) (lf 15961199507464) (lf 64875251) (lf 64875251))) (node (node (lf 14317315498632) (lf 14594742986782) (lf 8389849006002238) (lf 14317315498632)) (node (lf 17062194719) (lf 13768878748696) (lf 17062194719) (lf 17062194719)) (node (lf 48671) (lf 8458432386473032) (lf 48671) (lf 48671)) (node (lf 34022746348) (lf 15965762901004) (lf 34022746348) (lf 34022746348))) (node (node (lf 7824008820896918) (lf 27669332003) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 7614145052117128) (lf 17475986554910) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61198023) (lf 14522663851022) (lf 61198023) (lf 61198023)) (node (lf 218393) (lf 8386956345506830) (lf 218393) (lf 218393)))) (node (node (node (lf 9705989) (lf 210267) (lf 15964957603876) (lf 9705989)) (node (lf 31855040165) (lf 17474107486224) (lf 31855040165) (lf 31855040165)) (node (lf 32401366729) (lf 14041878659116) (lf 32401366729) (lf 32401366729)) (node (lf 66970351) (lf 10188751906824) (lf 66970351) (lf 66970351))) (node (node (lf 10611335695) (lf 14038120564240) (lf 13080339183664) (lf 10611335695)) (node (lf 47008405) (lf 8950868644239376) (lf 47008405) (lf 47008405)) (node (lf 25473609) (lf 8950874281383994) (lf 25473609) (lf 25473609)) (node (lf 66448101) (lf 8388192490790920) (lf 66448101) (lf 66448101))) (node (node (lf 109205) (lf 32263430184) (lf 109205) (lf 109205)) (node (lf 104131) (lf 17344184225816) (lf 104131) (lf 104131)) (node (lf 54887) (lf 8951014136257612) (lf 54887) (lf 54887)) (node (lf 8989227831901374) (lf 31703726092) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 13566757381) (lf 34124367424) (lf 13566757381) (lf 13566757381)) (node (lf 10891859469) (lf 8952244912832542) (lf 10891859469) (lf 10891859469)) (node (lf 63296229) (lf 29973575716) (lf 63296229) (lf 63296229)) (node (lf 202023) (lf 14313536387092) (lf 202023) (lf 202023)))) (node (node (node (lf 37556871) (lf 209257) (lf 11704606938150) (lf 37556871)) (node (lf 62750385) (lf 14175560028176) (lf 62750385) (lf 62750385)) (node (lf 7895689420968080) (lf 8458428628376620) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 15195755057) (lf 8314800089090056) (lf 15195755057) (lf 15195755057))) (node (node (lf 41754247) (lf 17476662393872) (lf 8317829114798128) (lf 41754247)) (node (lf 8202774059) (lf 21216902168) (lf 8202774059) (lf 8202774059)) (node (lf 113355) (lf 16519547359296) (lf 113355) (lf 113355)) (node (lf 126697) (lf 12114504722444) (lf 126697) (lf 126697))) (node (node (lf 19253271209992) (lf 42762294) (lf 19253271209992) (lf 19253271209992)) (node (lf 20746823) (lf 17488603052056) (lf 20746823) (lf 20746823)) (node (lf 124611) (lf 8882982122217550) (lf 124611) (lf 124611)) (node (lf 201987) (lf 16799258171404) (lf 201987) (lf 201987))) (node (node (lf 60640903) (lf 14595960645708) (lf 60640903) (lf 60640903)) (node (lf 8318658068976836) (lf 32241642536) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 65918635) (lf 16383600024618) (lf 65918635) (lf 65918635)) (node (lf 197939) (lf 14317315465264) (lf 197939) (lf 197939)))) (node (node (node (lf 9808650761) (lf 209269) (lf 8316590822030374) (lf 9808650761)) (node (lf 16380781481102) (lf 19344157712) (lf 16380781481102) (lf 16380781481102)) (node (lf 8600134121530564) (lf 17479744648246) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32409246385) (lf 8174474916549640) (lf 32409246385) (lf 32409246385))) (node (node (lf 9575653213215756) (lf 32263430168) (lf 16244131530812) (lf 9575653213215756)) (node (lf 16793237037) (lf 34124353560) (lf 16793237037) (lf 16793237037)) (node (lf 24422989) (lf 17345794844736) (lf 24422989) (lf 24422989)) (node (lf 66975467) (lf 13078728558604) (lf 66975467) (lf 66975467))) (node (node (lf 29569922196) (lf 14181219474490) (lf 29569922196) (lf 29569922196)) (node (lf 5912387943877872708) (lf 15414394383390) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61196997) (lf 28355622920) (lf 61196997) (lf 61196997)) (node (lf 200975) (lf 8315213211259918) (lf 200975) (lf 200975))) (node (node (lf 10492233063875594) (lf 17482447125582) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8389164252632262) (lf 14183076237352) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34019333805) (lf 32807643196) (lf 34019333805) (lf 34019333805)) (node (lf 200005) (lf 14319999819844) (lf 200005) (lf 200005)))))) (node (node (node (node (node (lf 9733) (lf 209223) (lf 5992772710976548) (lf 9733)) (node (lf 61692587) (lf 17483252431956) (lf 61692587) (lf 61692587)) (node (lf 107089) (lf 17481623703592) (lf 107089) (lf 107089)) (node (lf 34020383437) (lf 16797532743742) (lf 34020383437) (lf 34020383437))) (node (node (lf 19363335300) (lf 212349) (lf 8319477040074790) (lf 19363335300)) (node (lf 8737020433) (lf 7049675586696208) (lf 8737020433) (lf 8737020433)) (node (lf 45639) (lf 32241647670) (lf 45639) (lf 45639)) (node (lf 32408720049) (lf 6908249828777992) (lf 32408720049) (lf 32408720049))) (node (node (lf 28089589385) (lf 11841668929566) (lf 16383181627452) (lf 28089589385)) (node (lf 21732014455340) (lf 14179318126616) (lf 21732014455340) (lf 21732014455340)) (node (lf 66437853) (lf 17349552955456) (lf 66437853) (lf 66437853)) (node (lf 129661) (lf 16377276024844) (lf 129661) (lf 129661))) (node (node (lf 81439) (lf 16517681700922) (lf 81439) (lf 81439)) (node (lf 31325523653) (lf 7049677465744414) (lf 31325523653) (lf 31325523653)) (node (lf 64342725) (lf 28362950668) (lf 64342725) (lf 64342725)) (node (lf 213265) (lf 7330600541250574) (lf 213265) (lf 213265)))) (node (node (node (lf 83595) (lf 201041) (lf 12116655366180) (lf 83595)) (node (lf 6588484109) (lf 19337850896) (lf 6588484109) (lf 6588484109)) (node (lf 15187876369) (lf 17340426120236) (lf 15187876369) (lf 15187876369)) (node (lf 12885191691914318) (lf 5780013451320328) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 10339228165) (lf 21915258896) (lf 16790399776810) (lf 10339228165)) (node (lf 32258742416) (lf 7261743893483536) (lf 32258742416) (lf 32258742416)) (node (lf 114375) (lf 14593515618362) (lf 114375) (lf 114375)) (node (lf 125557) (lf 7331424369671176) (lf 125557) (lf 125557))) (node (node (lf 47000211) (lf 17343522076702) (lf 8599306777960516) (lf 47000211)) (node (lf 34141467806) (lf 26862452760) (lf 34141467806) (lf 34141467806)) (node (lf 115297) (lf 8951425916250184) (lf 115297) (lf 115297)) (node (lf 130687) (lf 13080339177484) (lf 130687) (lf 130687))) (node (node (lf 59064977) (lf 28505319488) (lf 59064977) (lf 59064977)) (node (lf 104011) (lf 7473126884546590) (lf 104011) (lf 104011)) (node (lf 60657319) (lf 29969381396) (lf 60657319) (lf 60657319)) (node (lf 217375) (lf 13078214245396) (lf 217375) (lf 217375)))) (node (node (node (lf 39129733) (lf 215393) (lf 7331428127767588) (lf 39129733)) (node (lf 31721609898) (lf 10877021469712) (lf 31721609898) (lf 31721609898)) (node (lf 30253882057) (lf 17340426125356) (lf 30253882057) (lf 30253882057)) (node (lf 66969319) (lf 13078211099656) (lf 66969319) (lf 66969319))) (node (node (lf 9505144613639174) (lf 14590444349456) (lf 16378886649904) (lf 9505144613639174)) (node (lf 125589) (lf 8951006083193872) (lf 125589) (lf 125589)) (node (lf 111317) (lf 8951424037201978) (lf 111317) (lf 111317)) (node (lf 34021427925) (lf 8601222870259720) (lf 34021427925) (lf 34021427925))) (node (node (lf 8138259) (lf 23128211500) (lf 8138259) (lf 8138259)) (node (lf 5840189336935760900) (lf 17482160576536) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120549) (lf 8459669873934412) (lf 120549) (lf 120549)) (node (lf 33350209) (lf 15968447265804) (lf 33350209) (lf 33350209))) (node (node (lf 10280714512909316) (lf 14595423774792) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 12502469133) (lf 12804923349032) (lf 12502469133) (lf 12502469133)) (node (lf 120427) (lf 15349988228134) (lf 120427) (lf 120427)) (node (lf 197931) (lf 14315704852516) (lf 197931) (lf 197931)))) (node (node (node (lf 43851399) (lf 209261) (lf 7330466323521574) (lf 43851399)) (node (lf 50157199) (lf 17474107494416) (lf 50157199) (lf 50157199)) (node (lf 43603) (lf 8951422158153772) (lf 43603) (lf 43603)) (node (lf 15195230801) (lf 6696456399899656) (lf 15195230801) (lf 15195230801))) (node (node (lf 2285640201) (lf 51145752) (lf 8601228238968880) (lf 2285640201)) (node (lf 25684698795) (lf 16513910193176) (lf 25684698795) (lf 25684698795)) (node (lf 108235) (lf 15420568410176) (lf 108235) (lf 108235)) (node (lf 128635) (lf 22858978316) (lf 128635) (lf 128635))) (node (node (lf 79507) (lf 30115938358) (lf 79507) (lf 79507)) (node (lf 60658375) (lf 17475986542622) (lf 60658375) (lf 60658375)) (node (lf 30724709) (lf 8952252160589908) (lf 30724709) (lf 30724709)) (node (lf 207763) (lf 16239308625934) (lf 207763) (lf 207763))) (node (node (lf 6587436553) (lf 17482178690124) (lf 6587436553) (lf 6587436553)) (node (lf 16247379040964) (lf 17342305170472) (lf 16247379040964) (lf 16247379040964)) (node (lf 15195216429) (lf 13080347835440) (lf 15195216429) (lf 15195216429)) (node (lf 214327) (lf 16241729263666) (lf 214327) (lf 214327))))) (node (node (node (node (lf 34323) (lf 216393) (lf 7329778860313636) (lf 34323)) (node (lf 88621) (lf 17347424090208) (lf 88621) (lf 88621)) (node (lf 10892384785) (lf 17344989535272) (lf 10892384785) (lf 10892384785)) (node (lf 34019330733) (lf 21510494216) (lf 34019330733) (lf 34019330733))) (node (node (lf 26881364614) (lf 215423) (lf 6908254392180778) (lf 26881364614)) (node (lf 15183667753) (lf 8457050480735248) (lf 15183667753) (lf 15183667753)) (node (lf 60999) (lf 14595931543606) (lf 60999) (lf 60999)) (node (lf 16593399697584) (lf 8385993467518984) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 23798817417) (lf 26213908510) (lf 16386939738172) (lf 23798817417)) (node (lf 17062723131) (lf 17340426115096) (lf 17062723131) (lf 17062723131)) (node (lf 113365) (lf 7473132521691208) (lf 113365) (lf 113365)) (node (lf 32823869) (lf 14315952294924) (lf 32823869) (lf 32823869))) (node (node (lf 10069198377856014) (lf 17479754382394) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 31327621829) (lf 13765120655390) (lf 31327621829) (lf 31327621829)) (node (lf 118375) (lf 28366102540) (lf 118375) (lf 118375)) (node (lf 198933) (lf 15962004813838) (lf 198933) (lf 198933)))) (node (node (node (lf 6836920372497540) (lf 217429) (lf 8174890991509540) (lf 6836920372497540)) (node (lf 14642600461) (lf 19344142352) (lf 14642600461) (lf 14642600461)) (node (lf 15192072721) (lf 7190416834196524) (lf 15192072721) (lf 15192072721)) (node (lf 34288819947) (lf 9776435043336) (lf 34288819947) (lf 34288819947))) (node (node (lf 4830535838627795972) (lf 13425300239376) (lf 7331841249937450) (lf 4830535838627795972)) (node (lf 10774259677545490) (lf 8880225021628432) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 102039) (lf 17479744651322) (lf 102039) (lf 102039)) (node (lf 13097123365570644) (lf 8598061774306312) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 11415071251) (lf 26217568296) (lf 8600957656027216) (lf 11415071251)) (node (lf 17070641) (lf 30089969688) (lf 17070641) (lf 17070641)) (node (lf 7931769028452512) (lf 8882981316911176) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 34291445487) (lf 16241447165964) (lf 34291445487) (lf 34291445487))) (node (node (lf 22051) (lf 32263430208) (lf 22051) (lf 22051)) (node (lf 54368971) (lf 8880639217540126) (lf 54368971) (lf 54368971)) (node (lf 12674084653025320) (lf 29975199786) (lf 12674084653025320) (lf 12674084653025320)) (node (lf 199973) (lf 6204151675507732) (lf 199973) (lf 199973)))) (node (node (node (lf 51718789) (lf 221537) (lf 8176265381054500) (lf 51718789)) (node (lf 50160299) (lf 7469963909544976) (lf 50160299) (lf 50160299)) (node (lf 30253882001) (lf 7895066353897516) (lf 30253882001) (lf 30253882001)) (node (lf 123505) (lf 5992631513925640) (lf 123505) (lf 123505))) (node (node (lf 38084231) (lf 15419373043728) (lf 8175854674803760) (lf 38084231)) (node (lf 10911423350197270) (lf 8951418400057360) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 47691) (lf 8882979437862970) (lf 47691) (lf 47691)) (node (lf 33353271) (lf 12113699413004) (lf 33353271) (lf 33353271))) (node (node (lf 21246059654) (lf 15416291016748) (lf 21246059654) (lf 21246059654)) (node (lf 30791801541) (lf 17345794844696) (lf 30791801541) (lf 30791801541)) (node (lf 120551) (lf 8953350598484044) (lf 120551) (lf 120551)) (node (lf 32817729) (lf 15969252575244) (lf 32817729) (lf 32817729))) (node (node (lf 60115589) (lf 16519569137736) (lf 60115589) (lf 60115589)) (node (lf 5984586550283113484) (lf 14179318126632) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62773995) (lf 28364535850) (lf 62773995) (lf 62773995)) (node (lf 207147) (lf 14315973287974) (lf 207147) (lf 207147)))) (node (node (node (lf 6977933276680327) (lf 205711) (lf 14315952306214) (lf 6977933276680327)) (node (lf 62750375) (lf 7048713514014736) (lf 62750375) (lf 62750375)) (node (lf 108179) (lf 8882977558814764) (lf 108179) (lf 108179)) (node (lf 29676113) (lf 8314937528044552) (lf 29676113) (lf 29676113))) (node (node (lf 10876100105) (lf 27423184920) (lf 14319173532732) (lf 10876100105)) (node (lf 13081846043802) (lf 24979722264) (lf 13081846043802) (lf 13081846043802)) (node (lf 104091) (lf 14596199980096) (lf 104091) (lf 104091)) (node (lf 32302651) (lf 27959271436) (lf 32302651) (lf 32302651))) (node (node (lf 41760395) (lf 34142485558) (lf 41760395) (lf 41760395)) (node (lf 60657287) (lf 7470927861274654) (lf 60657287) (lf 60657287)) (node (lf 28625477) (lf 8882984538136672) (lf 28625477) (lf 28625477)) (node (lf 206089) (lf 11289068849166) (lf 206089) (lf 206089))) (node (node (lf 14105727525) (lf 15420862808142) (lf 14105727525) (lf 14105727525)) (node (lf 6020685853485732934) (lf 27669332008) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 6561189211801688108) (lf 16797529073712) (lf 6561189211801688108) (lf 6561189211801688108)) (node (lf 208189) (lf 31180509244) (lf 208189) (lf 208189))))) (node (node (node (node (lf 75397) (lf 215373) (lf 6204153822991396) (lf 75397)) (node (lf 14642600491) (lf 17349571573872) (lf 14642600491) (lf 14642600491)) (node (lf 15192072783) (lf 16522768597032) (lf 15192072783) (lf 15192072783)) (node (lf 8882986311862444) (lf 12250333583368) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 11279883) (lf 21915272720) (lf 8597104265027626) (lf 11279883)) (node (lf 10703754299201576) (lf 14038120562704) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 111315) (lf 17347405463606) (lf 111315) (lf 111315)) (node (lf 16593130201264) (lf 13074970474504) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 12116140825736) (lf 14044987168798) (lf 8177093504442430) (lf 12116140825736)) (node (lf 8471211551) (lf 33855400984) (lf 8471211551) (lf 8471211551)) (node (lf 49759) (lf 8950876160432200) (lf 49759) (lf 49759)) (node (lf 34023009005) (lf 13079533868044) (lf 34023009005) (lf 34023009005))) (node (node (lf 25677872791) (lf 26894700608) (lf 25677872791) (lf 25677872791)) (node (lf 31327621769) (lf 15414394388510) (lf 31327621769) (lf 31327621769)) (node (lf 27037223) (lf 28369779724) (lf 27037223) (lf 27037223)) (node (lf 213273) (lf 7331425174977550) (lf 213273) (lf 213273)))) (node (node (node (lf 9703941) (lf 214359) (lf 13078728570916) (lf 9703941)) (node (lf 14645746189) (lf 15412515319824) (lf 14645746189) (lf 14645746189)) (node (lf 32401366733) (lf 8879266707043372) (lf 32401366733) (lf 32401366733)) (node (lf 32409243343) (lf 8172550771186696) (lf 32409243343) (lf 32409243343))) (node (node (lf 73231) (lf 26210238480) (lf 8319477576945706) (lf 73231)) (node (lf 91813) (lf 7895337473710096) (lf 91813) (lf 91813)) (node (lf 25473621) (lf 8950599403475002) (lf 25473621) (lf 25473621)) (node (lf 125683) (lf 8387367857063944) (lf 125683) (lf 125683))) (node (node (lf 76435) (lf 27700010024) (lf 76435) (lf 76435)) (node (lf 36419) (lf 14595394670616) (lf 36419) (lf 36419)) (node (lf 52837) (lf 7895482965728332) (lf 52837) (lf 52837)) (node (lf 17557085600958) (lf 26324531212) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 87715) (lf 33874049088) (lf 87715) (lf 87715)) (node (lf 54367883) (lf 8951420279105566) (lf 54367883) (lf 54367883)) (node (lf 63296231) (lf 14523474927652) (lf 63296231) (lf 63296231)) (node (lf 208165) (lf 8315626333429780) (lf 208165) (lf 208165)))) (node (node (node (lf 10228231) (lf 199017) (lf 8319476771639332) (lf 10228231)) (node (lf 46485135) (lf 11839088906256) (lf 46485135) (lf 46485135)) (node (lf 32401363601) (lf 7895341231806508) (lf 32401363601) (lf 32401363601)) (node (lf 15195757105) (lf 6907425195051016) (lf 15195757105) (lf 15195757105))) (node (node (lf 41754251) (lf 17339223439376) (lf 8317004481071152) (lf 41754251)) (node (lf 95803) (lf 8882973800718352) (lf 95803) (lf 95803)) (node (lf 6237280849675981850) (lf 14183076237376) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66973427) (lf 16236883745804) (lf 66973427) (lf 66973427))) (node (node (lf 19253271211028) (lf 17477875334188) (lf 19253271211028) (lf 19253271211028)) (node (lf 8036632260609156) (lf 17484844941336) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 124651) (lf 8459670142369870) (lf 124651) (lf 124651)) (node (lf 197891) (lf 16383181627404) (lf 197891) (lf 197891))) (node (node (lf 10351222039006754) (lf 17481641819208) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 31864494789) (lf 17340426115112) (lf 31864494789) (lf 31864494789)) (node (lf 65920747) (lf 14527771484202) (lf 65920747) (lf 65920747)) (node (lf 203057) (lf 23664293936) (lf 203057) (lf 203057)))) (node (node (node (lf 9804452357) (lf 199029) (lf 16789862905894) (lf 9804452357)) (node (lf 16378902432910) (lf 8456088408053776) (lf 16378902432910) (lf 16378902432910)) (node (lf 6128138514200037396) (lf 15418152481846) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6633282059200667696) (lf 6696731277808648) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 10884489741) (lf 28505319448) (lf 16793084132412) (lf 10884489741)) (node (lf 17205014647962) (lf 28476198936) (lf 17205014647962) (lf 17205014647962)) (node (lf 25475669) (lf 17482429013056) (lf 25475669) (lf 25475669)) (node (lf 66451179) (lf 11704333781004) (lf 66451179) (lf 66451179))) (node (node (lf 42284693) (lf 13770116599866) (lf 42284693) (lf 42284693)) (node (lf 10890807817) (lf 8948671500015646) (lf 10890807817) (lf 10890807817)) (node (lf 26511909) (lf 29972566024) (lf 26511909) (lf 26511909)) (node (lf 206093) (lf 7329775907523598) (lf 206093) (lf 206093))) (node (node (lf 87595) (lf 17344999782478) (lf 87595) (lf 87595)) (node (lf 28105873039) (lf 33855406120) (lf 28105873039) (lf 28105873039)) (node (lf 32408721101) (lf 28374507580) (lf 32408721101) (lf 32408721101)) (node (lf 219457) (lf 13494560786494) (lf 219457) (lf 219457))))) (node (node (node (node (lf 75399) (lf 213327) (lf 7330053738222628) (lf 75399)) (node (lf 8199099917) (lf 17488612752508) (lf 8199099917) (lf 8199099917)) (node (lf 15187876425) (lf 17486992433192) (lf 15187876425) (lf 15187876425)) (node (lf 8882986310277292) (lf 14311925749768) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 44906123) (lf 19344928784) (lf 14316489177130) (lf 44906123)) (node (lf 46488209) (lf 16512031162384) (lf 46488209) (lf 46488209)) (node (lf 111255) (lf 17488603052086) (lf 111255) (lf 111255)) (node (lf 64349875) (lf 16236078462984) (lf 64349875) (lf 64349875))) (node (node (lf 75283) (lf 15419376713758) (lf 8600955240108094) (lf 75283)) (node (lf 50165407) (lf 14181197181976) (lf 50165407) (lf 50165407)) (node (lf 115423) (lf 8880644854684744) (lf 115423) (lf 115423)) (node (lf 34022746332) (lf 16240641856524) (lf 34022746332) (lf 34022746332))) (node (node (lf 7824008820896910) (lf 27691621440) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8177095005538440) (lf 7261745772531742) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61197991) (lf 15349981936654) (lf 61197991) (lf 61197991)) (node (lf 220441) (lf 7331837491841038) (lf 220441) (lf 220441)))) (node (node (node (lf 18094597) (lf 212315) (lf 16239836559396) (lf 18094597)) (node (lf 31856089765) (lf 10877015178256) (lf 31856089765) (lf 31856089765)) (node (lf 28105872017) (lf 14179318136876) (lf 28105872017) (lf 28105872017)) (node (lf 63299279) (lf 6695219449309192) (lf 63299279) (lf 63299279))) (node (node (lf 10611334667) (lf 14044983498768) (lf 13492657616944) (lf 10611334667)) (node (lf 64317093) (lf 7473262444452880) (lf 64317093) (lf 64317093)) (node (lf 25473561) (lf 8458430507424826) (lf 25473561) (lf 25473561)) (node (lf 66448085) (lf 8599298724896776) (lf 66448085) (lf 66448085))) (node (node (lf 55913093) (lf 33865660456) (lf 55913093) (lf 55913093)) (node (lf 100933) (lf 17481623703576) (lf 100933) (lf 100933)) (node (lf 58983) (lf 7895895282591820) (lf 58983) (lf 58983)) (node (lf 33356401) (lf 31972685836) (lf 33356401) (lf 33356401))) (node (node (lf 10276865685341188) (lf 34142485568) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 10354461197) (lf 8882975679766558) (lf 10354461197) (lf 10354461197)) (node (lf 32407669449) (lf 15349987703844) (lf 32407669449) (lf 32407669449)) (node (lf 204071) (lf 16237689075732) (lf 204071) (lf 204071)))) (node (node (node (lf 39654023) (lf 199021) (lf 8174478943081510) (lf 39654023)) (node (lf 62743183) (lf 14587878461456) (lf 62743183) (lf 62743183)) (node (lf 8458639374389392) (lf 8880641096588332) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 29679185) (lf 8385168833792008) (lf 29679185) (lf 29679185))) (node (node (lf 54337159) (lf 17474107508240) (lf 8599304093605936) (lf 54337159)) (node (lf 8202774043) (lf 11840967949336) (lf 8202774043) (lf 8202774043)) (node (lf 128733) (lf 17344184225856) (lf 128733) (lf 128733)) (node (lf 125673) (lf 19879962636) (lf 125673) (lf 125673))) (node (node (lf 79387) (lf 51150902) (lf 79387) (lf 79387)) (node (lf 27038279) (lf 11840967954462) (lf 27038279) (lf 27038279)) (node (lf 100003) (lf 8953350866919502) (lf 100003) (lf 100003)) (node (lf 203659) (lf 11291506264078) (lf 203659) (lf 203659))) (node (node (lf 30913938566) (lf 15420594372684) (lf 30913938566) (lf 30913938566)) (node (lf 15146256012484) (lf 34124360744) (lf 15146256012484) (lf 15146256012484)) (node (lf 61707947) (lf 16795916888106) (lf 61707947) (lf 61707947)) (node (lf 199987) (lf 15966582919216) (lf 199987) (lf 199987)))) (node (node (node (lf 9808654857) (lf 203659) (lf 8598065800838182) (lf 9808654857)) (node (lf 90673) (lf 14587878468624) (lf 90673) (lf 90673)) (node (lf 7755433910044820) (lf 26862452790) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32409244369) (lf 8315212405953544) (lf 32409244369) (lf 32409244369))) (node (node (lf 9575653213215752) (lf 33865660440) (lf 16381571008572) (lf 9575653213215752)) (node (lf 16794286637) (lf 23099627544) (lf 16794286637) (lf 16794286637)) (node (lf 32815701) (lf 17483234322496) (lf 32815701) (lf 32815701)) (node (lf 66975419) (lf 13491046991884) (lf 66975419) (lf 66975419))) (node (node (lf 29569922196) (lf 14182433463354) (lf 29569922196) (lf 29569922196)) (node (lf 5911824443228325896) (lf 16513910205470) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 61196965) (lf 29966235656) (lf 61196965) (lf 61196965)) (node (lf 203023) (lf 12113702576142) (lf 203023) (lf 203023))) (node (node (lf 5372024290913567754) (lf 15421668114516) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 7825252091006094) (lf 14595394670632) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 31871310509) (lf 14319174328382) (lf 31871310509) (lf 31871310509)) (node (lf 202053) (lf 15970877886544) (lf 202053) (lf 202053)))))) (node (node (node (node (node (lf 5639) (lf 211273) (lf 6203878945082404) (lf 5639)) (node (lf 49108619) (lf 16522781974624) (lf 49108619) (lf 49108619)) (node (lf 10892384841) (lf 15420568410152) (lf 10892384841) (lf 10892384841)) (node (lf 34020383405) (lf 15352412020804) (lf 34020383405) (lf 34020383405))) (node (node (lf 13763258682500) (lf 213919) (lf 8389845784776742) (lf 13763258682500)) (node (lf 15183667757) (lf 7260781820802064) (lf 15183667757) (lf 15183667757)) (node (lf 45591) (lf 33855406134) (lf 45591) (lf 45591)) (node (lf 32408707761) (lf 7330462296989704) (lf 32408707761) (lf 32408707761))) (node (node (lf 23798817423) (lf 13423424854046) (lf 16795500060732) (lf 23798817423)) (node (lf 97855) (lf 14591636559896) (lf 97855) (lf 97855)) (node (lf 115421) (lf 17486992433216) (lf 115421) (lf 115421)) (node (lf 32831037) (lf 16789594458124) (lf 32831037) (lf 32831037))) (node (node (lf 10069194215795726) (lf 16518895689786) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 28104298121) (lf 7894102402167838) (lf 28104298121) (lf 28104298121)) (node (lf 64342693) (lf 29973563404) (lf 64342693) (lf 64342693)) (node (lf 215313) (lf 13075775780878) (lf 215313) (lf 215313)))) (node (node (node (lf 99979) (lf 211285) (lf 6697147352768548) (lf 99979)) (node (lf 14642600485) (lf 11839088898064) (lf 14642600485) (lf 14642600485)) (node (lf 15192072777) (lf 17477865597996) (lf 15192072777) (lf 15192072777)) (node (lf 12886153900119118) (lf 5850382196022280) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 10346570253) (lf 19344936976) (lf 7331428933073962) (lf 10346570253)) (node (lf 91699) (lf 7472850127589392) (lf 91699) (lf 91699)) (node (lf 126687) (lf 15418152484922) (lf 126687) (lf 126687)) (node (lf 16807945813) (lf 8175849306094600) (lf 16807945813) (lf 16807945813))) (node (node (lf 47001235) (lf 17476666063902) (lf 8601230923323460) (lf 47001235)) (node (lf 8740698673) (lf 27400372248) (lf 8740698673) (lf 8740698673)) (node (lf 12391577405141072) (lf 8459669337063496) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 33353327) (lf 13492657610764) (lf 33353327) (lf 33353327))) (node (node (lf 30107057296) (lf 30107549760) (lf 30107057296) (lf 30107057296)) (node (lf 20748875) (lf 8458289310373918) (lf 20748875) (lf 20748875)) (node (lf 8671741968485542) (lf 29973626916) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 218399) (lf 16239310198804) (lf 218399) (lf 218399)))) (node (node (node (lf 43324037) (lf 217441) (lf 8175853064191012) (lf 43324037)) (node (lf 31720821924) (lf 7047751441333264) (lf 31720821924) (lf 31720821924)) (node (lf 32401365705) (lf 17477865603116) (lf 32401365705) (lf 32401365705)) (node (lf 62770895) (lf 13490527963144) (lf 62770895) (lf 62770895))) (node (node (lf 38084235) (lf 14594739316752) (lf 16791205083184) (lf 38084235)) (node (lf 64309909) (lf 7895887229528080) (lf 64309909) (lf 64309909)) (node (lf 59093705) (lf 8459667458015290) (lf 59093705) (lf 59093705)) (node (lf 66448101) (lf 21512068108) (lf 66448101) (lf 66448101))) (node (node (lf 14433815) (lf 26217578540) (lf 14433815) (lf 14433815)) (node (lf 28642218693) (lf 17344989535256) (lf 28642218693) (lf 28642218693)) (node (lf 124645) (lf 8881882342146124) (lf 124645) (lf 124645)) (node (lf 33342017) (lf 16243326221324) (lf 33342017) (lf 33342017))) (node (node (lf 45435525) (lf 15420049113160) (lf 45435525) (lf 45435525)) (node (lf 14649952781) (lf 23102249000) (lf 14649952781) (lf 14649952781)) (node (lf 29153899) (lf 14523476500522) (lf 29153899) (lf 29153899)) (node (lf 199979) (lf 15964972306468) (lf 199979) (lf 199979)))) (node (node (node (lf 52240007) (lf 197999) (lf 8174891259944998) (lf 52240007)) (node (lf 62750379) (lf 11839091529744) (lf 62750379) (lf 62750379)) (node (lf 109267) (lf 8459665578967084) (lf 109267) (lf 109267)) (node (lf 15195230769) (lf 6907562634005512) (lf 15195230769) (lf 15195230769))) (node (node (lf 6581132813) (lf 26221245464) (lf 16241715607602) (lf 6581132813)) (node (lf 25684694683) (lf 17338547059736) (lf 25684694683) (lf 25684694683)) (node (lf 128723) (lf 16520084232256) (lf 128723) (lf 128723)) (node (lf 33356411) (lf 23664287756) (lf 33356411) (lf 33356411))) (node (node (lf 79499) (lf 32255041590) (lf 79499) (lf 79499)) (node (lf 52792967) (lf 11840970577950) (lf 52792967) (lf 52792967)) (node (lf 27576901) (lf 8882982927523924) (lf 27576901) (lf 27576901)) (node (lf 209815) (lf 5851894829828110) (lf 209815) (lf 209815))) (node (node (lf 14105727527) (lf 14596220692558) (lf 14105727527) (lf 14105727527)) (node (lf 106063) (lf 17479744648232) (lf 106063) (lf 106063)) (node (lf 16805829165) (lf 15349990849584) (lf 16805829165) (lf 16805829165)) (node (lf 198973) (lf 25543343164) (lf 198973) (lf 198973))))) (node (node (node (node (lf 4650039322884967428) (lf 221513) (lf 8174203796737060) (lf 4650039322884967428)) (node (lf 6588487205) (lf 17484854656096) (lf 6588487205) (lf 6588487205)) (node (lf 13040393801) (lf 17482429013032) (lf 13040393801) (lf 13040393801)) (node (lf 31869737645) (lf 11288257239048) (lf 31869737645) (lf 31869737645))) (node (node (lf 26881364612) (lf 221567) (lf 7330466860392490) (lf 26881364612)) (node (lf 15179469329) (lf 8879262948946960) (lf 15179469329) (lf 15179469329)) (node (lf 36375) (lf 17344989535286) (lf 36375) (lf 36375)) (node (lf 8495820645179568) (lf 6697281033626632) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 28093784713) (lf 13765814292510) (lf 16799258171452) (lf 28093784713)) (node (lf 8740695583) (lf 17477865592856) (lf 8740695583) (lf 8740695583)) (node (lf 66435789) (lf 7895344989902920) (lf 66435789) (lf 66435789)) (node (lf 32815677) (lf 16240104983564) (lf 32815677) (lf 32815677))) (node (node (lf 5155429569463331854) (lf 17479744652858) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 28104297097) (lf 14039999610910) (lf 28104297097) (lf 28104297097)) (node (lf 29151847) (lf 29976715276) (lf 29151847) (lf 29151847)) (node (lf 205077) (lf 16236883769358) (lf 205077) (lf 205077)))) (node (node (node (lf 68101) (lf 221525) (lf 8315628480913444) (lf 68101)) (node (lf 8199096845) (lf 14038120542224) (lf 8199096845) (lf 8199096845)) (node (lf 6056784125626454032) (lf 7260785578898476) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 32409245391) (lf 6694807132445704) (lf 32409245391) (lf 32409245391))) (node (node (lf 9434640309819914) (lf 19344147984) (lf 8176266186360874) (lf 9434640309819914)) (node (lf 49112723) (lf 8950593766330384) (lf 49112723) (lf 49112723)) (node (lf 126615) (lf 7895068232945722) (lf 126615) (lf 126615)) (node (lf 25580319066196) (lf 7331836686534664) (lf 25580319066196) (lf 25580319066196))) (node (node (lf 11415071237) (lf 25007256616) (lf 8390126299830352) (lf 11415071237)) (node (lf 21998972991536) (lf 32241647640) (lf 21998972991536) (lf 21998972991536)) (node (lf 15491736383648) (lf 8953350061613128) (lf 15491736383648) (lf 15491736383648)) (node (lf 34291441343) (lf 16791205077004) (lf 34291441343) (lf 34291441343))) (node (node (lf 26147) (lf 33855406115) (lf 26147) (lf 26147)) (node (lf 61709003) (lf 8951007962242078) (lf 61709003) (lf 61709003)) (node (lf 6489131342348980264) (lf 58540092) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 202021) (lf 11702191019028) (lf 202021) (lf 202021)))) (node (node (node (lf 51726981) (lf 197987) (lf 8177090014781476) (lf 51726981)) (node (lf 46487183) (lf 8455126335372304) (lf 46487183) (lf 46487183)) (node (lf 32401365649) (lf 8458016311513132) (lf 32401365649) (lf 32401365649)) (node (lf 15195757161) (lf 6203737748031496) (lf 15195757161) (lf 15195757161))) (node (node (lf 27821153927) (lf 16514589712400) (lf 8386960908909616) (lf 27821153927)) (node (lf 10915272581735462) (lf 8459661820870672) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 47643) (lf 8953348182564922) (lf 47643) (lf 47643)) (node (lf 126707) (lf 19074653196) (lf 126707) (lf 126707))) (node (node (lf 3361483273) (lf 15419380383788) (lf 3361483273) (lf 3361483273)) (node (lf 8036632798268098) (lf 17483234322456) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124647) (lf 8954175232211020) (lf 124647) (lf 124647)) (node (lf 29672001) (lf 16244131530764) (lf 29672001) (lf 29672001))) (node (node (lf 15691169481860) (lf 17344194476104) (lf 15691169481860) (lf 15691169481860)) (node (lf 5984586550283110412) (lf 14591636559912) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 65919723) (lf 29975148586) (lf 65919723) (lf 65919723)) (node (lf 208171) (lf 12117486886954) (lf 208171) (lf 208171)))) (node (node (node (lf 70153) (lf 209263) (lf 15965226039334) (lf 70153)) (node (lf 62738063) (lf 7189451003418640) (lf 62738063) (lf 62738063)) (node (lf 109141) (lf 8953346303516716) (lf 109141) (lf 109141)) (node (lf 29676081) (lf 8385306272746504) (lf 29676081) (lf 29676081))) (node (node (lf 10884489743) (lf 27431573528) (lf 15968447265852) (lf 10884489743)) (node (lf 17205419664554) (lf 16797720) (lf 17205419664554) (lf 17205419664554)) (node (lf 128667) (lf 15420836846656) (lf 128667) (lf 128667)) (node (lf 32298555) (lf 31180509196) (lf 32298555) (lf 32298555))) (node (node (lf 49102491) (lf 25007259706) (lf 49102491) (lf 49102491)) (node (lf 8106588688450694) (lf 7893140329486366) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 28625445) (lf 8953353282838624) (lf 28625445) (lf 28625445)) (node (lf 198925) (lf 6696319766251534) (lf 198925) (lf 198925))) (node (node (lf 14103628297) (lf 16520366055502) (lf 14103628297) (lf 14103628297)) (node (lf 6020121941324106766) (lf 28476211240) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6561611424266754092) (lf 29980392508) (lf 6561611424266754092) (lf 6561611424266754092)) (node (lf 209815) (lf 31717382204) (lf 209815) (lf 209815))))) (node (node (node (node (lf 83589) (lf 216397) (lf 11704338502692) (lf 83589)) (node (lf 8199099941) (lf 17487002139760) (lf 8199099941) (lf 8199099941)) (node (lf 13040393745) (lf 17347405463592) (lf 13040393745) (lf 13040393745)) (node (lf 8460567284127916) (lf 18269345800) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 40705675) (lf 32263430179) (lf 8315766725174314) (lf 40705675)) (node (lf 10703752284622864) (lf 14175560040464) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 114393) (lf 17484844941366) (lf 114393) (lf 114393)) (node (lf 124531) (lf 13487288907784) (lf 124531) (lf 124531))) (node (node (lf 14317311564936) (lf 14182426123294) (lf 8317830993846334) (lf 14317311564936)) (node (lf 17062196791) (lf 34124360728) (lf 17062196791) (lf 17062196791)) (node (lf 48719) (lf 7473269960645704) (lf 48719) (lf 48719)) (node (lf 34021432029) (lf 13491852301324) (lf 34021432029) (lf 34021432029))) (node (node (lf 25677872783) (lf 27423184960) (lf 25677872783) (lf 25677872783)) (node (lf 31329718921) (lf 16513910210590) (lf 31329718921) (lf 31329718921)) (node (lf 62771943) (lf 29980392460) (lf 62771943) (lf 62771943)) (node (lf 214297) (lf 8175850111400974) (lf 214297) (lf 214297)))) (node (node (node (lf 18092549) (lf 217431) (lf 13491047004196) (lf 18092549)) (node (lf 23801976485) (lf 16512031141904) (lf 23801976485) (lf 23801976485)) (node (lf 28105874065) (lf 8949635451745324) (lf 28105874065) (lf 28105874065)) (node (lf 63299303) (lf 8313288260590600) (lf 63299303) (lf 63299303))) (node (node (lf 4165213707) (lf 13763241608720) (lf 8389846321647658) (lf 4165213707)) (node (lf 91797) (lf 8458287431325712) (lf 91797) (lf 91797)) (node (lf 23374409) (lf 8458293068470330) (lf 23374409) (lf 23374409)) (node (lf 34021435093) (lf 8177086256685064) (lf 34021435093) (lf 34021435093))) (node (node (lf 55913107) (lf 30107549736) (lf 55913107) (lf 55913107)) (node (lf 101059) (lf 15420031537176) (lf 101059) (lf 101059)) (node (lf 54885) (lf 8458432923343948) (lf 54885) (lf 54885)) (node (lf 17557083503806) (lf 27938289676) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 91811) (lf 34124365859) (lf 91811) (lf 91811)) (node (lf 8247326714725514) (lf 8459663699918878) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32407670473) (lf 15348108648484) (lf 32407670473) (lf 32407670473)) (node (lf 197927) (lf 13076581087252) (lf 197927) (lf 197927)))) (node (node (node (lf 10231303) (lf 202089) (lf 8389845516341284) (lf 10231303)) (node (lf 62743207) (lf 12801165250576) (lf 62743207) (lf 62743207)) (node (lf 32405562001) (lf 8880503657633836) (lf 32405562001) (lf 32405562001)) (node (lf 29679209) (lf 7329637663262728) (lf 29679209) (lf 29679209))) (node (node (lf 27824823947) (lf 17336668030480) (lf 8598479459878960) (lf 27824823947)) (node (lf 8471737907) (lf 8953342545420304) (lf 8471737907) (lf 8471737907)) (node (lf 114397) (lf 14595394670656) (lf 114397) (lf 114397)) (node (lf 66973415) (lf 16374323223564) (lf 66973415) (lf 66973415))) (node (node (lf 9857674860046344) (lf 17480964701228) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8036632797480068) (lf 17349552955416) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 120515) (lf 8881882610581582) (lf 120515) (lf 120515)) (node (lf 199555) (lf 16248963387404) (lf 199555) (lf 199555))) (node (node (lf 10351220159693830) (lf 14183635393612) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 31867642573) (lf 17477865592872) (lf 31867642573) (lf 31867642573)) (node (lf 62772939) (lf 15971283161130) (lf 62772939) (lf 62772939)) (node (lf 207153) (lf 13080364874800) (lf 207153) (lf 207153)))) (node (node (node (lf 5509489161) (lf 205173) (lf 7331428396203046) (lf 5509489161)) (node (lf 16380783056014) (lf 8878300876265488) (lf 16380783056014) (lf 16380783056014)) (node (lf 6128983214411523092) (lf 16517668303926) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32409246441) (lf 6907837511914504) (lf 32409246441) (lf 32409246441))) (node (node (lf 10884489737) (lf 30115938328) (lf 14319978842172) (lf 10884489737)) (node (lf 8740173357) (lf 32241635352) (lf 8740173357) (lf 8740173357)) (node (lf 25475661) (lf 15421642156096) (lf 25475661) (lf 25475661)) (node (lf 66451131) (lf 12116652214284) (lf 66451131) (lf 66451131))) (node (node (lf 58016405) (lf 14043780519994) (lf 58016405) (lf 58016405)) (node (lf 14112033289) (lf 12803044305950) (lf 14112033289) (lf 14112033289)) (node (lf 62247653) (lf 14522662278152) (lf 62247653) (lf 62247653)) (node (lf 208141) (lf 11701385712654) (lf 208141) (lf 208141))) (node (node (lf 10488934528992266) (lf 17344989535299) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 32132931271) (lf 34124365864) (lf 32132931271) (lf 32132931271)) (node (lf 32408721069) (lf 29985120316) (lf 32408721069) (lf 32408721069)) (node (lf 222127) (lf 16243339876414) (lf 222127) (lf 222127))))) (node (node (node (node (lf 83591) (lf 215375) (lf 8174478674646052) (lf 83591)) (node (lf 14645746219) (lf 17488603052099) (lf 14645746219) (lf 14645746219)) (node (lf 10891858449) (lf 17488603052072) (lf 10891858449) (lf 10891858449)) (node (lf 122479) (lf 16236078438408) (lf 122479) (lf 122479))) (node (node (lf 53302923) (lf 11222518873104) (lf 15965762910250) (lf 53302923)) (node (lf 63267501) (lf 17336668028944) (lf 63267501) (lf 63267501)) (node (lf 108231) (lf 13768878751802) (lf 108231) (lf 108231)) (node (lf 64874163) (lf 16373517940744) (lf 64874163) (lf 64874163))) (node (node (lf 13380115) (lf 16514593382430) (lf 8177094309748804) (lf 13380115)) (node (lf 66944699) (lf 16517668303896) (lf 66944699) (lf 66944699)) (node (lf 114383) (lf 8951013599386696) (lf 114383) (lf 114383)) (node (lf 34022742236) (lf 16378081334284) (lf 34022742236) (lf 34022742236))) (node (node (lf 7824008685366414) (lf 27669333568) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8177644761352328) (lf 8458014432464926) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 64872167) (lf 15352397864974) (lf 64872167) (lf 64872167)) (node (lf 210207) (lf 8388193296097294) (lf 210207) (lf 210207)))) (node (node (node (lf 9710085) (lf 207763) (lf 16377276037156) (lf 9710085)) (node (lf 23667758244) (lf 6062589015505936) (lf 23667758244) (lf 23667758244)) (node (lf 32405562063) (lf 14591636570156) (lf 32405562063) (lf 32405562063)) (node (lf 34288293583) (lf 7328538151626760) (lf 34288293583) (lf 34288293583))) (node (node (lf 10611334663) (lf 14178127485968) (lf 14317294483504) (lf 10611334663)) (node (lf 64317077) (lf 7895474912664592) (lf 64317077) (lf 64317077)) (node (lf 23368217) (lf 8880642975636538) (lf 23368217) (lf 23368217)) (node (lf 129781) (lf 8319473013542920) (lf 129781) (lf 129781))) (node (node (lf 77335) (lf 34134096936) (lf 77335) (lf 77335)) (node (lf 11428729413) (lf 14595931543576) (lf 11428729413) (lf 11428729413)) (node (lf 58987) (lf 8458845240207436) (lf 58987) (lf 58987)) (node (lf 33356385) (lf 32779565068) (lf 33356385) (lf 33356385))) (node (node (lf 10280714513697314) (lf 14045667956808) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 14651005509) (lf 8953344424468510) (lf 14651005509) (lf 14651005509)) (node (lf 61197001) (lf 16246159497252) (lf 61197001) (lf 61197001)) (node (lf 207143) (lf 11704364717092) (lf 207143) (lf 207143)))) (node (node (node (lf 43848327) (lf 200045) (lf 8315216432485414) (lf 43848327)) (node (lf 50157223) (lf 15412515328016) (lf 50157223) (lf 50157223)) (node (lf 8459670569719952) (lf 8951009841290284) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 29679153) (lf 5992768952880136) (lf 29679153) (lf 29679153))) (node (node (lf 54345359) (lf 17480957361168) (lf 8319478382252080) (lf 54345359)) (node (lf 16524801587) (lf 12803044293656) (lf 16524801587) (lf 16524801587)) (node (lf 113307) (lf 17481623703616) (lf 113307) (lf 113307)) (node (lf 125657) (lf 16237689055244) (lf 125657) (lf 125657))) (node (node (lf 8140307) (lf 26894700598) (lf 8140307) (lf 8140307)) (node (lf 19172871) (lf 12803044298782) (lf 19172871) (lf 19172871)) (node (lf 8530729332999330) (lf 8954175500646478) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 204035) (lf 12116139991054) (lf 204035) (lf 204035))) (node (node (lf 6587436581) (lf 16520106008652) (lf 6587436581) (lf 6587436581)) (node (lf 16245767640260) (lf 24981304360) (lf 16245767640260) (lf 16245767640260)) (node (lf 121453) (lf 15348380230704) (lf 121453) (lf 121453)) (node (lf 202035) (lf 16241460828208) (lf 202035) (lf 202035)))) (node (node (node (lf 4757210232804084740) (lf 215971) (lf 7331840713066534) (lf 4757210232804084740)) (node (lf 8737020457) (lf 16512031157264) (lf 8737020457) (lf 8737020457)) (node (lf 8600134121530516) (lf 27400372278) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409244337) (lf 8385581150655496) (lf 32409244337) (lf 32409244337))) (node (node (lf 9575653213214728) (lf 33874049048) (lf 16793889441852) (lf 9575653213214728)) (node (lf 21723960603692) (lf 12804923349016) (lf 21723960603692) (lf 21723960603692)) (node (lf 32815693) (lf 16522768597056) (lf 32815693) (lf 32815693)) (node (lf 65922747) (lf 14315683858444) (lf 65922747) (lf 65922747))) (node (node (lf 57753754) (lf 14594750326842) (lf 57753754) (lf 57753754)) (node (lf 5912387943877872648) (lf 17338547072030) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64346853) (lf 14527762571272) (lf 64346853) (lf 64346853)) (node (lf 206095) (lf 6697144399978510) (lf 206095) (lf 206095))) (node (node (lf 10492234942923786) (lf 16521171361876) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8389164252632206) (lf 15420031537192) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34020383461) (lf 15971288404030) (lf 34020383461) (lf 34020383461)) (node (lf 204101) (lf 16798732839016) (lf 204101) (lf 204101)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a63530179cae11183520fda3762e585b28d49d752f8dd0e2f891023d58eae74c63731129c393abc05e72b84463ab857275e62730179cae3b4c07670e4eaf0d48ae60df4be37349d0e0db805e72b8f6e3e2856e15c9c7e74c9d7a111a3863ab9cf2385805e72b835201f837a3d890da43b8ae63b48be20fd4ed30499c393abc05e72b83527439d32111807e0de8f5e43e90c22b98eae2ec8ba63b4a2713abc05e72b83527439d32111807e0de8f5e43e8fd23b98f5a4418fa670ea38e71981321058eae12484d27529d761938b2614a83ae32d800e75b8aee8dc627375c9d7689c8b8e2f54eaf0179cae7439d32111807e3aba38f04881ce05463870179cae0d49d0e1119c7e01f837a3d790fa3f49cd216aa38a8e19cf18e2cf8a3db83f20fb8a7600383ad8e1c5aa1729d4a19385fd8e0c5aa0179cae0d4a33a73c85ca7529d321938e22180637f3d7a37b43e8fd217f63770d4841e0fb63730179cae01f84ca1059d4a1069c3a74c864e182816214a8e0a1dca36f3268c258daccee2e1636703583b943dc09a8ae4ecf3b390f58d8cfaa42bd0fa42b42e72e68c290b8c2e60b880598cbc35a16c864e8c750f30d68f6e3e283ae00383f53b8d1063b850eb2878e392f7dd723888bdd42ec5b674c4fdb3e48eba8b94f3b2e59d753b4ce2275c4eab3aa801d3acceb20074ecb2c18c290eac3560ea83ae16580ae7528eaf1329c65356d0fa430470b26188fd15ec7b21e989e1017c57a743805e70e845274c405f74c858675e870a017809e757809671f8e162388ae23b28d5a08f8ead3b2cd323abc56a7484b930ac8ad73b48f391c2dd321619d7a15e9d0e1609c7e8cb9d722b58e2238d8cd6196856a748835e34c823e2e48eae3ed855a16d9cf23b29c3a01c860a3568fda43287093b2cafa0e48d2a6364d5b35682663b290f11c2e32e1609c7e1619d7a23788e2757866e1ab87721c24b931619d7a74ca32e75c8e222b5858271f90ba43a8d5a23788e2757866e2c486ae1dc870a2f78b9273c632f1609c7e74c858675e83622c1839e11d856a73c9d220d685b634c823e156a32e3ef90fa3e44e3738d89ba3914ccf19b86ad2f8ca7e355470b19b858675e9d3275c8e222b5857a74383626bf9b022f78be22e28c9a333a27275b8b2e2af8b86367870a35189d637c8c9613487f98d7cb2e2e1635b199868a3568fff3ffa35743690ed8d4c4da752634f2f5852a8d190bd30ecb920d681261e38c398d2cee28d1d1063e94c3b30e83f58bae2ea0fd50cb3b390c98d0d1023db633f0eb80ae7194ebb3ae8f758cecb920fc63372e78ba2278632f15ea32e74363333db91023e8632f70e812610983ed8cacf728c9d1063e34ec33b08fc18c8c2d2178631f049843a17f83ee8bf8fcd8c4c4b2719630f19b809e2c486a53c8c66e0278b121aa4ecb3b28f218c2ca1a24162ff4408f891f2cf724418fb915ec57a8bf47bf1f289b61ef50c78ad830115ee30a7578b1211e9d7274c9c3a11b9cf20e381262e4841a8c39c7e8c49d2215e9d7a2b59d7a3889c7e01c81262e4841a6bfa31e2f781624318eeb41f8ee98c7c66e1dc86a61aba31b261a31728688fd8c4c07219b81260d685b608f83fa3e28eae3b78f1a05882661dc88de1ab630f2e4835a15d858e7489d7a16d8ad63888d320fe8f8a3ab90ea355630b70e846e73c812611e9d722e4835a74c841a2b6878e01ea30a74885b60fea2eb8ba8f898c2c07a199857615e9c7e75e88e2058868a8c1cee68c0d0fa3fe62eb3aba2e98bfe2fa757a302017809671f856a1619d2275e9d320d7823e34c88e2099a2fe3c663038be9d5e0d8839e160856a1618ac22c19c7e7489d7a74c9d7208f88e20d78d323888d5a43aa2ff3ab8fb615685b616b9cf21269d498bec3620278b120e762f7430a2f343e8f5d8bbcbba04f84158bacede0584c3b2f68f8a44090b930ccc322a28c398b9c35a02b83ad8b8cf068b7d1163cf556388a8652880554b552a2de558883a2039581552e2e2558955620595498b8e2e2688881a68d62e3212883268562df215883e2099a6d558d56255b882255162db02a8b220eb62d728e8a5239989d61fd62d343990198b3ca3a26388a6296419706583318b2c3ce0ef9cb18b1ca3a8b0c99229743330b183318afca3e8a75b2f0d583520d6a0091c8c7221c289616cadb2a6cb8961380cbae32547473808dfe2af473b1d189321ce62bb19b88f22c286ad2ebcbae2ea89e18adc2ca0b380598acd0862d9d10e4144b632d98a6a2d842db0b681411e5c74e1e562af1da88058a6c98e28e88728a689b629562ab28f86c61d688621fe62a737ba2a310085e58a7c6c6200629b1b18a3a21c87f98a5cdfa39b629328e888a2818a558a3c75a1ed628b0ac904b3cf91163c945df3fd910641245db17789de17662872c78b9631262832fc8c162af627f2fd8c1a2af627b187a275329ccb2329a2110cdc2c60cd62770a3831189cdd7675c8caa743626f0d685b20fc626b0d48381) (ReplayFast.packedGroup 6 0x6bf9b021809cf20ea9cd20d984ae12a86ae75d9c6604a83fe3e490fa3ef90a2156801a2a08b1a2c783ba75b80d603483fb36da3850eac60273c823a748824e75e8d320179cae0dd9d4a0d485961558fc24368f7a3e583fa71984ba75d8b962c983a90fec12a02b83fa0ff460308e9d220939d7a34c805e72b8376752835212784961289c667349d7616580ae2c985561f283b1099ca720d48265093c05e72b86020938ad23b446030dd9d4a08e9d220179cae0d48a761ab9cd21658f3a75d84a212e9cf271985c602b83b23dc91063e3860274c4f3b08e9d220dd9d4a3ce8fbb16b9d313cec05e72b83521ab9cd229d823a748837675285962e59cf21279c6602b83b23dc91063ee8a7e15546af12584ae3ce9cf1093c376752823a748824e1ab859673484ae75d8b1e3b446af1ab9d7612b9cd22c88ed336e9d6d1abca7a0dd9d4a08e9d220179cae0d48b26734849612a9cf271985c604a83fe3e490fa099cfbe155424f89c805e72b9d32099823a748805e72b837675285ae0d4838a3d591023db8f8a0fca34673c9cd212785960939c650eac3b200383fd0ddc05e72b83aa73c86ae0dd43ab0ea805e72b849a12f9d0e0ef9cd10ddc3aa0179cae0d4837643e8f928cf9d0e0ef9cd213684d68c443770dd8f5e0179cae0d48ed10ddcfbe08e9d220179cae0d48a720dd9c7e08f90ba15643770179cae2b99d7a2ba9d5e0ea837629b8352026a2ba1dc9c3a049a2e90eac05e72b83520ea9cd212984be13684d67439cf275d9c66107a2e63e490fa3d7a2d53ddc3523d78f760e080020e943ab8e683aa73c805e72ba2d60df8f56719910213890f275d639b0ea9cf201786ae72b43ab08e9d220179cae12684ce7439d762c983aa3db91023d5a3728b5639771981ce70e638b04e89e18cfc4b63ce805e72b835212ca33d8d1c4961809cf13b4ced20e2633f75c9c6543ccb9643c631375d9c668b9cb9675c62d70179cae0d4a2d50dfc0ae0d4a2e60eb8a6a29d837e2f89d718b9c3523db8f7244091063d58f8e0df8a6e75c62d789c837989bc93224da2d53f5d0da3f55d7304a83f543ccb2643c4eaf28088fd388ca2638e46030179cae10b835289b83ee75d812a12e9c650feca760ec423b0179cae0fe9d7208e846274c423b0179cae8b983fa75c805e72b857275e8ae608e85aa0d4838a3d790fa3f48eae73c85ca74c9d4a38886521804eaf3d591023e283fa75c805e72b823a16a83528ce4be38bf8f550fec23a2f882d20fe4be308e85aa2f8805e72b83521759d3273c856e15c842e71f9d7a01f8ae60e28f564408f8a70ea3120fb43fb2f8805e72b9afe6c083fa1dc857a7579c3a2ba80868c4a33e3ab500341f90018cfc05e72b845e74c4eaf0179cae0d481623ab8ee58c4c1260489cf21279c650fec23a16a8be20fe841a11c85e673c9c3a8cf805e72b80760d48f9243e8f5e15ca3110fec3fa08e9d322e985ca2f8805e72b835212584a21279cd275d9c662c980ae8d18c2e2b08b022bb9d5e75b80860f183860eba3538d08f558d1dd76752805e72b9b023429d6e8a583c61948e525fb633f0179cae0d484b63ce83f18c4dd7a2b983898b9c07e15b9c7d3c7c3520e243fb73c9c3a0179cae74c842e08e85aa2f8835201d81263c78c323428cf675b9d762b483f93c7c05e72b807674c842e08e85aa2f89afe6c08e0a3c7a2e630b8ba228989e18b9c23a16a805e72b83522b0838a430cf5e43e8fd21814f1f049805e72b807674c842e0d48cf62ff8be675d8f1e0fecb968d183f93c7c05e72b9afe6c08aea2b49d5e75b857a3428c2d34bc6ca1d04bdf0f19cd12e2ce5268446af10c9c3908ec05e72b9d3208e82671179c39093c0ae0ec423b34b805e72b835215c9d7a2b9856e71f807e0e28f624368f1e3d790fa3b990c23d591023e29d320db9afe6c09c3a8b99cd22f783c675b856600a805608e824e09988de2389d5e1ab8af61aa87222cc8abd1abca8a2e287721ab62e72f884ae129849675d9d4a89b9cf12f7c56e71f805e72b835215c9d7a2b9807e0e28f564408f6e2f88bde8b98b261289d758b9c05e72b8352127a33d2f7dc3a3e28f6e74c805e72b835273c81260fda38a29d85b28b9a3127524b8b2e2805e72b8ae6058812673c8ba62f74d2f15c9d7a15b9c7e34b9d3143bc6ce0164d2f34b805e72b83522b9807e0e28f6243690ee8d4639304981618d4ce163554be30db805e72b9afe6c09d0e2f883be0f69cd275b8b3a0ee803a03580d28d4856634fa38737089618e0c66623886858d4dd0e0179cae2f883be734836e0f69d6e2ce83ba0329c66010835216a856215b857271f9d3275e807e2b9a3521119cf20e284123d58f5e2af910243e8aee3e28fd28e09d718d4c352107812a0fba3473e48eaf43e8f5e0e24be37438be23ab9d0e2f8805e72b84c612f9d767529d321118cbe8d14eaf73c9d320179cae1078eae3d591023e2a35204a9c6613784d675d9d4a89bcb9689b63473ab864e3d6a346)) (q (ReplayFast.packedGroup 6 0x18da2753fbe2d23cc4f173fb8f158e8cf5e3c35cdf7609cba0f19cdd8e7d11640d639b37ba39735f8e398e1c51a14594e90adc0ee03d96050a8c2b624382a18deca428de637f3d78fe55e1c8ce5e1468f233868d08ec8ce08e637b31d8e6d8ddca1e3028e318dccda62da8dc58dac9623718b821b763672908da239a470b2338a1636487095e1cd7a5e1634735f8dc58cfc8768af426f09e826d8c6c9ba26f85e18c5cd9223f6313233a3198c2c8ca19f88e53f1d1163f162eb320a2b98b5c58a0be62c31ad9063445906224962bb36a8dae2af6273233a31575eca3a228898e2955d7728982f9410d0e64105d2303c82b15ebc8ae29857ab23589e15e9cb3a2e157a322188015e6ca062258a555e5c91e0a9578f03c82a55e2cbe637a8e315e1ca1623f56bb069a2a93abc8ce3ab4f533fb8f5152ac9de38e4fcb43f8fc93e5d08a3d7d0fe3cb4a7b3698a6b3678abd0e0d78e29a96ba5e183825eb8a7a3a094aa5ea90425e490e65e28f4a3d74a6b29a978e0e08f965eb426f09b80595e4ca2674354ab0e097ae28c8e823a38e8a5ea97a25e98a0a28e8992295880a22b889621f88a252a97965e697921d381761ad87dd743cdee38e4a6b5e3838229a97ad0e0c3825e35cd31d68c721fd5c7f0a1862a7194f7b3de8f3d719c97a28a82c2412831170ecdf637c8abd6c0c8d637c8d456bfcaee2e1525b233a309495c8ce23f468f1a388f53e3ca2221b875a1ee4f5f0a38f35299caee30a46cf23388f50e0ca7a3e386ce0e08e225ea46cf3688a7a3d78dc62908f8e39986ce33b8cfa49597aa3a697a20d28a65495ca2638c4f8f3688a7a3d78dc6495925a37c85563788f8d5e7c34a2974f5f29e89925e88f5e3a697aa575cde238e504b41282a93fac2823cd4f5f5e88a263d746cf3fa96ba36886ce442ca421918c7639c46cf3fa910a5ae411f1b38961046c11a008811d442d7a63688a423a597aa378864639a50db37890bb2828e393fad4aa3688a7a495925a57582823fa8dfa3788df25e297aa17c86163cd8f3e4458fe219785225e98e9a5e8899237185572dd85553fad4aa57590da5ea82823688a4239a8e6618390ba3fa8f3e4458fe219785f218f9789436c28228d8da22908a7a39a860e3fa8f3e44590824368e3943ccb2e2bba369436c9e62828a1e5e89796211837542ec52231d97a53faca363cd831a5e28a4205d979a18f8c9239d4f8f0e097a93dbcc823228abd29ecf8e35f97aa29e97ae3fa97a2264978e3db8da2290925649688de42e8a0e0d1834a35a8d8229596ba52a90521558896228887e39c8e665e597921a7979a37e8df619f81765e28c3617c8d1a12c9f1142ecd7e5ea83825e350a335a8d822af50573688a423588d7637890553dbca7a5eb8a423fa8f6e5e8509735a8d824144feb3fa978d424ca2638f505739990533168c662af4feb3a697aa29e97ae3688a42495925a3788a2638f8e662e683f23198e9e5e94a6b3dd8a693ded11642041970a5819529ecf7a29e47cb25c88ca1f24fc34248fbb4258fe93edcdee3e8ca1e3028e3d3e5ce8e0d197a13e3cd865e74f8b2e08d253dece825e3464f28e864d3ddca3a3dbca0e8b04f5f3a697a93ced10e4424f3728d86160b083113b5c7023b4d05229fd10e4044a7b35f97a929cd0fe4154a6b3a397a11f2c8ee0aa86af414910e3ca464f26483a9180cb2e39945573688a422da8abe37d8c5a399455305d81f914cca423788da231d8e650fccd6235d8abd0eaca0a297438b3cf91163f843833a597a50ddc97a293424f021838108eca121a388f9006c1023db91023b540172d28b4625840130d98b4a8d9400b0179cae0069d0e8dc80d60069d0e08e9d220179cae0d4824e0049cd20029d6e0f6a2d63d591023e28fb60dd855a005a3760e243770069d0e0179cae0029d6e0f6a2d63d591023e28012734824e035835229f83f20e2400b0ea80d614c9c7e0dd80090e2dcf2130a395002c23a748805e72b8352155855a002838a2b98551155c23a7488d32154c58a75e43770069d0e0dd9d4a74c864e035a37a3ef45330ea805e72b835201f838a2b98dba75e43ab0dd9d4a0069d0e74c864e035a37d099d0963cd424f0069d0e0dd9d4a195824d004c01a743805e72b83be08e9d220dd9d4a16580d60d4a2d63d591023db8fb60e98012154424f035801a7438376752823a748805e72b83520939c660999cd213784c275d9cf22e583f23e391063e98cbe14c426716583be1498faa43e82663dd424f0069d0e0dd9d4a08e9d220179cae0d4824e73485960ef80ae149a3320e9424f035801a7438376752823a748805e72b83520ea9d761319cf204aa3763e48f8e43e91063d78fbe3e9824e75e8ae634c838a00285590eac35232f8e5214c8faa3e890fa4408f5e3ef90ce0ea838a002855a29f8a7a31143ab29a8a6e311424f0069d0e0179cae14983da3b440d70dd9d4a08e8fba748401b0dd9d4a08e9d223ee823a748824e75e8d320179cae2b98352) (ReplayFast.packedGroup 6 0x4406463190a45f37e8e69916d0423d2411f031811d915ce3e38e89e22bf8ba230b64531ab82a1317ca0a8e14927249a2d21bf47671d98c5e1fd644f19e87b9912ca0e75e64470b7833d910c08a0434ed31c08ed2239643f3d1903e440643b283a38590dcd7a38d643324786f9909c9868c5641f1b187f9906e3728fbe3da38e63e31d887b98edc6b61f763ab2bf8c298e1c992295637b1fd8932295635b09583018ceca22431631f19f88ea1e4a2ef40b905929fc9f619fa3e223a46f71bd8a7e1e462e726490bf28390bd0a4c29201662db1d687f58b2ca0e29862af1d387dd8a5c9a61f762930a4825189ec5be26a5d733788e6d41bcec641b5d1b2638a55745c6ae0a95cd3286827636494aa0c04f1b3aa8f1972bcc726c0cde2399588f1d387d909ec27a1a9588b02686a5621c7a227858832bd869d61fceb63b9587b1b18731445c98a44557a303089615e7cafe2c08dc62558731445ca02295510f2058bc2441c7921f6a39e408510328ba42543fc8ce8ed50fb2b8a359439c35a8c74c3b1108c39437c4fe8e150cf28f97a1093caea09350bf28e979d42dc35675c50a70f2a2c9427c3d28b6507f0d6a3390c5ca360c543a70d583a5156c35e15643af0d583ad0ecc3560ec43f70d683f50fbc35a0fb43ff0d683fd1a0c6661a0468719986851a2c6661a247df28b87dd23bc8ca23b48e723288e50c7ca360c7430f28d830d0c6ca360c64e5728c8e551f9ca2e1f947db28b87d91f8ca2e1f843870d483850dec3520de4eb743e8eb53acd1063ac4ff74418ff53d6d1063d6506b44190bd40bd0e640b4f134398f113e1d0e63e1500b43f9009409d10e41a4fdf443902526ad11626a46c33f786c141ecfde43750773f790b5401cfde4014eff41f8efd3b6d07e3b64a834408a813aad1023aa507344090cd3bcd1023bc4a834278a8141bd0a62a049ab41d89a941ad07a26a492741b8925419d072249500b41a89253afd06624946c340286c1007cebe0074eb73ad801d61dc28e0c4ca360c44a4f25e8a2b28a8a4d1a3c986284868d61cca3689e46032908601614cde28de58430d6a2e5065ca46065433329183315ebca428a556d728fa2ad1a7c66e1a746ab19b86a9351c8d6351425323682510e7c3620e743bb0d983b9298ca3a2984a5f28e8a5d296ca3a2964a5728e8a55241c8ce24148fb23388f9240c8ce240476f19d876d1a8c66e1a846a719b86a51feca3e1fe46df19c86dd105c36a10547ff28f87fd1fdca3e1fd480328f8801201ca3e2014e772908e75399ca423994e6f2908e6d580c05e72b45670db85650cdca460cd433b291833939aca4239a4e732908e71535c98e8fb528b378a365425cdaa6c050370daa2ed406c98e8a448f723d90953cfca0e28e834a5eb48f72838a3a5808382264979e2978a56535834620280ee5b58a3623d9d7a5e6887e61c987661e897e1ad874e05d87de40d91163c992893cbdd1a3289d1523dc3822838a3a264979e5359886147960203b854a2958a5e0d196d60a08f3e0469af261c8b56744897e202928a3cb8f3236e90fe4398f0e40681fa1c0817619e987a23d88668ea4f3f28d880a28ea29221c987661e874e05d81fa3c191163cf90360c3831a1f882c21838c3e39498528a5988d4a2c3464a282b1575c0921ee42f709582f50cfca460cf528f2898d7e575528b0a096d523fc98a28688ce09d88fd425d882906988a39f8e9262398863688a42907a41a62289f258083824a2928e610909661c80fa0dd880a20d881e734987661e86d2288875a31c87c21ee8e662c09c39425d602610a432425987d610c28661064333688b823618dc5425cda22e08dc63528a424a2928e1f28256425a42f26e89de0c0642b19f86f9425cda2371909639964270c389a61f748ff36188fd908cd4a371641f906988a27c96020e0892e24c899661c80fa39f8e92623988673498423e5c2860ddc97a28a82b23e58375734c80a20d881e61d9cd261e641b90696020e0a41e61c80fa2628dbe61f89ea289897a28a984238e8e360a18de20ac988e3cb8e8643f98864228c0a0dd883661d641f265a419719c282719641b289928a4a38d7e3918e3a6218de23a1988d905c996904cb823714e472898d7e8dc8e3a391a3d9903c21e046460336b8601902ce469008e3d901ca1a0bf631728688ce09da315900cbe68ae4e472ff8d8e39163ff28f86c625863fb0f4a0118fdcda244263f31c489618fbca3a281888a2964ffb2f68d5b3568ff95e6ca3a5e663eb1ad87961be8a7f29f90258f9cafa2e163e33b486f58f7ca360a083118f6cdea3798abd405d0fe40563d72af83f23678dc58f2cbfe8f263d30a18fbb25f82b13d3cf4e3ee865d8f3c0fa53663cb2f98abd8f1ca0a75e43ab28e83a93efd0fa3ef63c33d782a18efcb8234563bb8e7900d8a7ca4606fa29d23ac8ca23a63b723d868e1a58c2d8ecc6b61bf578726297858ebcb0638d63ab61d867e61f4ec7007907e3b163a722a8d2589dca36))) (q (q (ReplayFast.packedGroup 6 0x63d86165c0673f2908a46184861e5c566f39bc9bcd9cae72a3d9673b28e8a460d3673726b89c60bf673315d83019cbc0422af672b3ba81519c3c9c226ba3969c3672727189ae9c7c5820c057c75f18e8e5f366df2908a469b78a42291a71e5b0a72318c97ed9c7ca4229186169c6c61a5b2671718d862e5c167132908a3a60b8e8260c670f2908a3a9c2d7ea5fb8e7e5f8670752c94be3a394c99c0d7ea3a497e19bfc0aa9b266fb18a99599bdce9e3a28e966b866f31969bdd9bbca3a291834e6d866eb2e583f59b9ccb62c78b5d2f5cb8e2f566e302ba6c92f5cca23868bd59b7d7be5afa6db18997cd9b5c0ae0eb66d32908a3a6839a0a39f99fd9b3cb2e28f8a422e68cee32566cb2c983ad9b1cbfa2af66c302b8b220eb66bf16383019aec9c626b8301950c96a95066b753294be39f94c59acd7e25f688125f566af0eb8be32d7892341d8f81167cbe20fd459b167892216666ab26581158c1c07a1a0a30605566072c78ad2981a6a701da2699a8c71e8c3669f02ba69d8d2c52e8d281599a7cb229a5c52e8cc83ad69be696688881e69b5a172109a159a6c8162089a1d685c82a2139a159a5c81220d9a359a4cb9a309668f02ea6659a2c98a2858d7a1b34c6b31a86d21fd47271c98af602486a9946c81a946479f25b879d9a1caee2bf8dc5091c24604b80599a0ca220c0667f791a04a119a1851a9c0922bd87261a9667b2e98b0611d8c2d803c21e1ee5cc32c08b0a38d5c9773083da0f383e27255cc380383de0f19cc1803e00e7276677818845e797667399ca13e81d841e860667399c8422111a03d99ce05a10ba12199be66a81d9e72112a18199ae66a7958446780666b117845281666670228115998e66281c843279b666310e842e77f665f84e9e32117a03998ee65e98e9e2610d9df198ec44298e665f79da07a10ca141996e65a10e845e810665b78e842e78166570f183ce81266533789091845e116994a15610e9e8d994c43e11a9e29845e1e284c8442799604f845a04e10ba175993c3c60f3a04d992e2f23c764af25aa4ad3dec96a3de66472198a55990ddca10b9dc198fe07279b844a85f663b119a02d803c3d280366371f8a6332668a2998bce6e39c8dae70e662b28686cd989c2d20c0656f95b9085988c2d20bf661f89f8e3d986c9ba26f85e5985c76a016661320087fe25689da0cf423b2618239983c2c60bf43078ae8e71063c18e06680590bcc2f226f8305982dc3a8bace6a8ba8e6d96fc85296f66072d7a60341d8f6997fc9d61ed65fb24e895a1cf65f72b4a26a97ce3520eb650b36685a18a4e50a1a042d70b5a29197bc2c60be65eb3088e3d42cceda42c65e71d387e1978cc0e38f429710085d90a4c2960a4433b0688339977ca0697762c328ba2c1249ca2e1ad8925977c89a29865db2aa8c2d1e7c9f619f879d91fc6b691f65d78bc8ee5972e5ca976a5d6844845e78865db107844a1119e25975c42e10c9e45972e5ca8129dee10ea029972e5ca77a845280b65d3107844e111a141973c42e10da185972c4261089df1090c2420a6612b8639e5e10ea129412c282412a3dd971c09a33365c321d8d2596fc0f20dd647f03ca47d96ecb362cc896196dc9ea23b65b325a897225b966d95bcfde1e64af32bca56d96bc8621ee65ab0a182a9969c67e23a65a304a83ed967c87e298659b03ca59719f9d45964dd8e71181e27af658f1b188761d04d8f3638e35962cc0a8a3658730f8d1929ae4168dc8a693decf7a95065832878c0a1ed63cf03ba3cd95fc9962e0873195ec89e08b6577009810d8c7c96e8c7657304c805995bcaee38d656b06f8805959c7f22304ecb2e98ec9958cd0e295655f26d8a55956cc7a955c86a1ff655319d89e1953cc7639c654b31d97ad951c0f607e654327a8a2994fcc721fd653b19fa1ed94dcb2e70e653370e8e6594bca268e6652b3788e21949cafe948cb9a2af633b009a339926c17692687e1947c9a61e6651b05d81f1945c1760c3651328889e1921c2c2921560f944960e25e98c1944c97225a9611943c0ee3e5650b4018f69941cc8631f8abd940cb021a962ef05da3b51e7c8e68bb879d93fc9f61e5a2ee23964fb37489a992ae4aa0c364f72c2869d93ccdfa39d64ef1b187f5900cbfe90064eb1d389a9939cd9e35164e3405908a28a64df27687c1936c1760c564d71ad988d067c19e01664d32888f8e1d6a4cf1aa8b021f064cb0cfa4c706a81b601664671ada4658a3c86a8a364c3378a4bf3688e6592ec67e89064b72c48ccd7fec84628a5f9b7fe9f9a0f19f89423d04242364af92b88ed92cc8ea92bcb664218a2992ac91e1f764a718aa4a30b09875927c2c6920649b269830d925c6c622f64933228c820fc648f2e68c2d922cdee38f4ed719f89f63b588e9921c6328f7648328982fd91fc28205d82a690fcf5e90f647b1ad817690f90161bf57971c086fe238979591dc91e0ac647327587c591bca260b1a359915c2d237ba45591ac282919c176) (ReplayFast.packedGroup 6 0x21dc8769f352cf4b392d201664971cfa4961ce68272c0a5c5a08c0be044681f1ff88061b188c5a06d4c203c9801241e30e241681720d9555a04e2b692050ff26190fda03c51a14894c5a02e12e1a867c3187861663d56ef5bba7c25c5544b14685225126807437850a0e068031d381760c3a45a1f767ff8e881fd9fec51a143838135cca0e3788e3e3888bf63068d728ae8f6e39967a728389829e967f71e3a1a19fcd6ea62f817653c6317260a3159fbe05e1b0a1259fac63e37ea1d30b4a2a184bc2720bc5ef77c79ee210b9ef5171c5c6855a1d216da1e1171c5c685085ae84b45c717185b287367e719c88d22585e5f12b84a639d5db779788e276d476b0b3876a05067e385ea18e2389f617dbdf6e87588e287a67df878a1d61dfa1d99f0c6169f067db378a7d731d8e659f4c8ca27d90259f3cc7a93b64fb0b0a4f906cc1b25b567cb491924a016641f21ea41d495ca0e49567c70698c922005257260827649565a727da5a59f0c61218697019a7c3ce9a74ed725b8ed529fc96e29f579f2bb979d9b4c2229b46717188a71569bda1669b669b20aa699973c08a04264af27aa4ad1b0c41e973466b19a86c18e5ca0e8e548f32c288f1991ca0699167bf289a6219eeca228f8424f0d4824d92cc96a27aa4b1702c98270241970d081959edc562425661720087fe1b5a6159eccdae36a9c3a4148e6d1f6c81e1ad87d99ebe2de28d8dd23cd82c224589a98b3c34a8b351071d39105443c74e27f910d9eac2de2918dee28789e19e9c27623e433b0d082c60ce67a335f8e359e7c97a25c93f99e6ca220bf666319b8676288889e1ee54ab28994aa0bf61ff87fa21e1e39e7d809c98a98a5cdf2608a021b3488319d867222081a61fe5cd77359cde0f483de809610f38189e182bc66e19d87c5816ca3e9c9601f2778e3d735dd8284383c282b50a7725a05a429a01e0f59cd5997e662997679703b83759e4c89e960678f2778e219e2c37298e846299645cf17389e19c9ca2619d88d29c964db18ca4d94ecc80a95fa5824e1d3b220488364e153b34ec881e4df658319b867696067873788a4219d88d228982c6278656f27b88121d3a56e950678319b86762878c0a1f1677f203a5399dec67619ca53d9ddc0320108116833c8aa042605b7259d1281683c2833657f19b867295f66ef2afa6ee9dbce923a78e864da928e4de674f19ba6899cfc98a23e4f7b3de83119ceca269c9cdee9c4c2d227866ef2af93523a28e96508928e50666df35f8e219a5d33219f9349992e6923098b9e3996397220834a298587b21d987989ecc3e2d48d19702ca0223e48f323c86a96fdc63e9175be72cb8baa2af437f6c1894e0df88f69c989516f7c83e66c5bdb31b8c622af5b8b1eaa30d6d6d35a4de8e864d45b4b6d29bf62389be56c1db061509b596c1c37e6e2849a25388f69ce9b056efce7e6795b8b6ef9b5a150a6ed6d6c94e27089ae8e59b896c1db066d65bbf18389c6270a73e89e85e16d7c4326c95b076c1843a6d75b870db836a17a5b7b2c9909f02ba6950d5c3564275b6f02f81096cae6022d65b0f2baa6493b3cd3215649532549b1e6c984466c349533b39b6e1149b75253c9c627089ae253a74e2544ecf112845e6f1495327189c22908a4626ba7121928302162856e16085ea12684be6e1865a6c79bbe9b79bda6db8ae634c80761178d563c78ece3da494f27189ae0c0837e27189c2252894e2908a3a25489ae24b858a15b858238e85e29cf9b2a6f79c0a6de8e16117a7676348e8e638674f9d38e399c4ca429c48e8e3a6983d0e9e3520e9675f0b0a3dd9cdcafa42ac08e0e7507341c90a99cbcb869caca9a30b66d334485499aecd0a1525bcf6b98e8e6b6437f0dfa7356e2e6d22908a3a6809a123a19a090dfc37e14ea7396d8c40a101a76e9cb83b96cecb420ee437f0dfa7669d78a42291864a6d8437f9d9a75e2908a460df864a6f3437f0dfa6ba9d7841a252894e254892e160858a9ce81c611f84be1309b7a7029b2a6ce8ae601d81229ca8f1d0dfe7669d78a42291864a0df9b8a0efa7266de67734de936a39f93519dbcaa20ed80599dacb3a0ee676727089c610085ea9ae857611f676302f80b613a675f27189c2183a2a29cf675b52986165485b3305d9b319cfca42291a73e9d6a7169bee6fa5cd675b9cf8a4229196f2644a75718c98e5167c59e3c74c3b2b68c399d4cb3a02f83b99bcd54239f95359b4ce0a2908a3a9d4a6f29b48e9a6b766f32908a3a3a5a6f19d4ce0a39e8e829b462871f4a2856e1db766f183be6e1674f16283019bcce9268166df6f18e166f65b53072815103fc1ca02980fd6d3c2760c0437f27189c20df860e8a8a6dd0dfe726106a6f214ea73a6d89b4e12c849a1299b326d6837e6d466f39c98a42291847e100864a9bc670f8d4a6e19bce6f29c3627b27189ae15b830116ec5ba89e674b25d99ad9d1d73639f97299d0cae634c8d559cfca469cf96ef189862218696ed9cfca42291a73e)) (q (ReplayFast.packedGroup 6 0x1f9649b05da2de8e7a2961838e7230fa4999f0c0c609056ef9f096ed5e7c9965e765b725aa5b5a50c96aa5065a725ba5a58dae3728da5b630d99b615e5c97e5e56457289a455919c8269194ed325b8ed18fac80e8fa68dba3687b9a69c30a292a9a3071834da67c11a002699b2dc8dc58a3c9768a3491b2468e558a3c85205da28da65e42e3886993302a7a1a63c0ee5f04eab05b8ea9a62e98a3a38e9e56b698b5508e8654e47e33a795a90c3c1760c387e18a3c6b68a3698720ba295a60c2d29a0697f6b38e9e67d69236ad8e9e67964f33238805913d9ba3a39a616e1c63e93c57fb31da4bd5e9c45a77c54bb52e80f25fe43fb76981e27c14107a5b83fa0418a223a38e9e3a6a39a6b94d1f2be97a50fec1063a38e9a9528fb60c28a4a0d38a22a489ad65ad828227a89720df83fa1aba97d0fec542288a62609c826a998889e0b4a44e27289d61d89b860168d1e02e80c215b85e217a84ce0fe8d25a5fca2298982560aa4107041a96f3689bf5041c10694b86931a49a123a49a0d1a4ce8639f9a09041e97e3ed8106599818f39f9661041cfb6288a62609c826aa48a66222782820639a1267e937227c869267a8106347c542a5b41074dc897a095a66222780de0a98f2a3d78b66422a44e28a8762207805a04199bd063c282288a62609c826a3eda92239f818e67d4693288a62609ca92299882d21a4a4d1063c9ea4d8897a095a66222782d228885420638d1e08b99e603782a63ca8f5e2d9908a9138a2a1d8881e016810666e697f292830a0d3697b3c982b1a45e2aa12e8861a42e916a4299b5a45c84ea45697703b82b1a5ccb821ce696f063822da2dc0fa3e540eb03a825e0a962978e7a2de05d831a0c5891e8a562db0a08319347cc7aa2d89d621aa2da31a86721d18c021ed8af634768b728f875a21aa8b68b668f309c83012dec87aa3c4b6f2de8b6d947e2de3f7a51d2dbcb6e2af696b308848d954c8d2954696714281f5a58d526a57c82e66a6953a54952621699b5a56c7c61ef875a2306957214881e54b6953214884e54e694fa4c8301a52c1a621ba9471d687fda50c9ea239693f20b99e9a4ec50a1458381955c75a955655b1d6a559a4dc25692b693328889da1f1644f288825691388e9a4ac176926e49a24787e5218c75a218a4ed9b6cdaa36ba28238f663392b8256a275ffb1d68a263088e3e38d87c22189ff98a3cf4a8b79042420a6321f75ffb27789d69b683015eac82e27b8a2a420a2de8e7a9291d9c9ee7fe469321a875a31a8a3e1b187665ea8c021a4a28d5eacabe1d197a9a4bc99e28a692b1d3a4ab05da4a921dc75a21d66373d2a2de410908298d653f1d6886a94f6927286a92309da625a47c88694f691ba1b87b9a42c84ea425d6f75ba09e0f0a101a45c82a66a691314e88f59ece7b239a690f9989359a42c81e67869072c08ccda40c2d26e168ff10d9fa19b6c7c623cc09a23c4f8341e8f81434c6169b6506b41a90d1934c86e93468fb0a3861e0c667c3189a7c1a3dc3ca9bf681384ba811a3cc6c69f168ef0db836a1766377378a375433c1a631e90cd151cc121518491a3ac6b620386f9a39c63e5eb68e303283b9a37ce669ed90513fbcb022bf86cd0abc2ae3fba3b10c3d0463d4830da36cb0230a68d72a68c29a34c2d29e655d728889da575a2b5a33c9da0bf68cb0a0a28a0c3562b0a0828e58a68c7565955a19f9571933e4ce1ee68078b881f9967e59e0c567fb437a8069fe94c1936c2c293668c32ba8f1da2fc2d20be68bb89b8c7221f89b626e87f62558e65935c80e93568b724f89e11a6c69a73747ef1fb8961a2cc8aa34a68af100a619a2ae7ea15268a71ad8bb99d5c6369d5640b378a4092eec1761d38bb9a28cb021a7689f289a62540cceba3b9479b212814e40c8799a1ec98ea1e689331e87fd2eec31a916a8911dbcbba1db689b20687953aac1723aa491705d874e27f8a360b0861637483162448f422459025a25e1ee1e39e6da24c81a1f762ef20f874e8bb688f2508e65a22ca0e0d2a621952c63e9524eaf2608ead1cdc98e1b188721cd50ef19c90eda21c83e07f503307d8f1640c68833c181f919ac3ae19a8f81a00e80e60d479b212814e2f28799967e2e207d626f31c887e967a26e295491328d874e05d881aa00830e244a87f4098f41a1ec8722954dcf3738dd265668771d3a7d1a1cceda040640b289a40a9f6686f2768301978c87a8af588f378a5e126ac74e8e789aa244988d005c0160ee683f2a1a83d843cab62ab8676843686b57a80f651964b7027a4b5a19dcc21a768638e881f9a17c2ce920685b2a28a8e38168572a58ab230b68532f285120539e59976ca8e976684f2e98415a12c3620da847da11e84618c862a64b6847665863663a68432e98c25a0fca9a30964fb02d81098c4c282945419f28da4f9064c19206749078c48905a0ecde238f683731e81a61ff68332ef879da0bc13213c682b1b28b4d9f3cbee2af651f947a3dd4b4cbce0538799) (ReplayFast.packedGroup 6 0x33b8c29a91c0a61bb810242c8b61a8dcb9a33d8c2d3c0c71a2e14be3061907a3c043570f48b221bb806e2b68ff60d58bca2f85dcb2ef9dc99abc0ba0424d5b0f18b2202ba6ad2f4cd5a2f44ecf08f8ecd772ea367749dca10f9de17dfdf7e7e4843e7e168ffa918462a3f6a477e9842e7f749232c88921a90c0929406a3f2558dc5a8ec78207995457e8ea3a7df845e7e86a3b10e84327e16a37a8d9fa610e9fdda8dc46a1109fa17e7df9ea8d84521099fa1a8dddd21089dc97e7df9e773843a7ea6a331b8810d34cc8e20208d318dfe37e19764ef2638872957a4ed918e4629696a2f3668fca40285a61ac83a22d36a231ad88261f952d31d392d1623ca2662369d32d9a941918d04e8e7a4d564dcda2917593328188661ee592714581f9648cda2918590b28589e163be27e9e857b71169d390e2c65e0e28fe95becf463d79d21589c34a19354ff53f9926a7499326428d7e3888de23a3993553fe9d264c8d7ea8898ee589834653f96f9589e9d2193993153fe9d264c90da64d990a186a316648864e0d296265ed94fda88e9d25e4993189cc27689c69d3a7498ee6428e82a5b9935a74d90aa74aa2e185aa225be6a2fa74990aa8baa230d1aa21a8bea2e53f96fa23f962664897b75ed958f0a0958da8be9d2642834aa88ce9a64969d36428e9a3dd99251d0c9961d068d7288a8ce1f1494b289a9d11c4c94a24c895a24fa5ba1c48b85a04e81280683d275b68130dc83de75b49230eb89222d667fb18982822ee5cf385686ee73c67af1bba0959b6caee309664fa898d15974c836950638b972847e23d427b5e1827a9a2630740d8ba68e284151a3c8be1a388c18adc60e95360c7975816180be7fa23da02e5f9851252c602f140850654e5c8377381ca720602b1bba30572be64e831559b0b1921a485a2b5565c44280a55932a1a8d5544cc7292f4b33935897627b95111c8cb3296e872226286a9329d592329a202327a205564e20a8858cca88646c3564a5d21b0a111564e04a81e842a80b558f03b89728a2a75d55ec02a1594ed319f8ed1363cbfe363556733eaa25553cabe1d18d6a158a4e554cc08a081a4f9526d49a8288ada825549b2ba8ade89041970d08196a0454672f39e75463c26654c518b9008cf66c042675268266519958e463918a3a38e9e56695923689b0272b90568dd8c3e55ea4165598812553897693595134238a2952ecc0e9e8549b099946656389ee9b69565519d466099d5963a08e96566959231d8265519e3d2526951218594669d78f463d7a7ae5668e8a52e95919ebd18e4628de292fa4924365513544aa12565aa229eb6a2b21fa385a88e96e54467af3a09599444ca0e44463d328394fb26491130d18a5d099cda26c09b8692f8d5e565951226e860e17c8266a88a2c689ba386225957a559874e27f865e3f8a7ae0d19499099d18a463aa2613e8d1a2ef8d263689b025659b8654485f292f8dca26e94faa88899275e8896371954e5598d4a27f8e26444946659a82668f46a271558df292f6a233a6958da87cda29249b019b6e6da566a9925648e8a54c6a1b18e85e1807ca268076a17308a7a19b6e6da378918e462a49238866db378918a4638a269b69b013b1cec63e650671ad897e0a08a363c98ad68b7a39e8f7a4d62688e4e4196a13282a39952ee3c6553897e53e828652e82b1a83c9923688dc542dcc022af4fdb3f690b5357cda239c4ae32b88d5da1ac69267f9a0639e9a0159ad66a52ed4ba03e80ee553566ba1a9669a82caf61aa63831c6869d8bdc07e8bd4fff1068c2d357c8e28e08ffe3576a071f48cbaa7f6a0324e80d1a7fd9e26aa8e8e6ae69fb3a698cd8bdcade8bd670f30487bd034c0120ee80d225862f71188bd68bd8f1d0e1e70e0e15bdf6f79535a7dd9b220999dd95dc03695d69f37ea83be7e569ef0749dcd996c036009810998ee63a996846a10f9de9a7ae17a81b83be8354d3f34d8d3e164472f1cb8119a79c12a61081863bf8f99a78c9de0cf64530a38319748c97e748605f27b884629342f72d982f51bdccae1bd5c8f0b1833d5ebc772237867ea029c8d43ee4529694d3334c90f95e9c99626488c5190c6420b7a45e5eb895e134833d0bdc2f69694ff72b383561a08ff63dc491f81797a5243c90e24786fda0be82e10569df2ed8415a76c80a3de69d731ca4c199fca0e295605f817a67e111844a79d667f8179e5a117a67d817c462119844e79157a781797a677b846a99f57a711597a5817e05e781845281e45a736685a5922ca269224f1b0b1834292042633c68261a74e42e38f69cf8e7a2de92a663720ba98698da92f420a92da72c1c6a5499b221599fd0c5c2c21858315a71d9fa3a199f1a70d90a3a4990da6fd9123a199098ddd0568dd69bb2df8b7270e69b7a6d863218599e9a6dd9461899981a6cce9e6b469afa6b8e8e3a69ad5a6bd9f639f99f9913e44e39f8e9a66f692f0c68316243a92da4ae39e8b7a929a6ac51695166373d2a636410890a)))) (q (q (q (ReplayFast.packedGroup 6 0x4a793be4fc93b54a7ca2619ba68a19d929e4fda662500a9da1ee53f719ba68a469918e4fcd3b23de529f461804e01081c620b81764a7a9a6070a5427b1938a22394014a0d1860138042506942a25e93e24f0a66207091b205d92814f8c812583528350681c620b97aa4a7834e4f093a22239ec5451d1860998a3a26491464a09441451c99228e88964618266451926a4a0cda24a5514726490be1859186099928e46f958e4a048974618266492928e49442673a38e8a3a0861a3758e4a16a8a2e2258fea0b08f423d18f5e099941a48b941235f8e36302a8764ee42673a08e8a28b866e2648a0e42f826650a91a69a293da500939a406a8764ef42673a08a2e19b9d7a4d091464f6917a46c874e9a2a7d209953db0a09d21451ca2e19b93a24dfa68a1d3a7d24e2489719b8032010924a48e92429a29626225a3c648d9146043922a48880f219f93d31929d454d0c9925e652fb22aa57d49ac66e502a68a510522f19b941a9a293f9479ca3a28382d295451874d0918658793d9461d1e64d0866e28e8a0e5b493f63a28e824f893f23cfa2c69c9a68a46183464be93d248b861a56392695b4ca3a01580422648da29f991120a64897225a5815b3c2d2192561f3a38e9a3a793f64fc85324f8561b28ea725585ca3a264a7e5584e8fe7df560b2ad8aba2a48aae2a8a6ed314c9ce2708961313d5ae5df81766ae4a773138a763145607185999d4aac2824aa55ff301a7cd443d07a3e746f725c8bc227f874e20586b619f86f61ad867e44355fb2e58c5556ec96e745a5a553cc1ce70654ef1618dc51f7c6b619f874ea3aa3ba1f754eb9d3898a90654e7161a3ae0e754e372883ca80454df0238115536c3429e654d33618ead533c97e5e3547f25fa47d513c6b69fe52af05d88261ad828290f9d214aac97e03ca4794a9c72a23152a3287a5894a7c1768a3a986a4b529b34aa52634950eb37990ea976529701080560a6a7e5437e37e7485067349889e30d489322487c10e0cda2357a53639a427b0e0827a368906643792aa23da86231d910a953a7d61838df24a88e9a17c929a4a798465b785560a392964ab8f468b78f5e3f8865e13ea93a34994e622a989a3eec0fa3ee52a3368910a31d98d24a992a261296e6155828e9298f463d7961a25eaa5e0ac94ee03e85428e998a14aad0de09e8da26fd9066618986a3a688f5437c27a3689bf641989928f48a0e42f88f64aa8e9643795fe5b4986653482825e6a2b675ea26e6169856a29985d437cda26fd899242f88f64aa8a0e0e085f223f90de56e96ce5b6947e0a1861225ca93a8dfa975437c38218592ae3d1a2de3d78fe219790dea4e826675e94ce51389728f3828e0ac52af3faa4a657e52ab0e0961a61a94ee5b9861656388fe63152975868e9a584529319fa3e9483c3da805520b0b09049419d28e09e4a6b265a3450adc09a1a8427b23d92ae3a28e8229a899209e98da586979a90e911262b887e5b998ba1898282a94427b29a8c5e202864e4ab8e8a4aa8992589834653a827a482920e391427b29a864e4aa89924ab8e8a317880a589834653a979a09e887e0e086260ad918e51394e253794da25b828203e90660ac42b70e0a93a0ad9292581989262582828a58972a5e52934a4960a05da2963c1a9a94a4c2829d981764a5929239154eb0468a3a0e0989e5b8854a437961653a828203e9d229d99af23c981768b798b63faa64691598654abd2aa29a899228e838262992ae1938c5e282880a589834653c811a5ba961ea4e82b662f82821529d229d99af23c9a7f28b7a6463faa45661b52af4aa8a6a26498e23a598de8f496ea28398bd4aaca6a4aa88f64ab986e5e298e23a5a44a637578b0e0864e317a3c6202887222994f2437834658796ea9fc8fea03ba8054abc3823a08e8a8f492ae317a3c6202887222996e262d90de53a862658581768a580eea2052af91298d94aac8f629a92aa3a08e8a912aa1263652ab29a92aa6378e96a8498e14aae44a29ac8f629a92aa3a3961d4aad61229ac8f65e283824aa929a4a798d63a28a266338a6a611a39a35f88fe391828661898c22658e366268c0a03e98aaa19867e4ab96de06594e6046a93a20f9d0a3439d5d4abe28a92152ab23d978a3a78e8e637984ea9896ea4aa92ae0e08d7e23f819638d98ca53c8c0a27aa9fa62c6a6328992aa4ab88f60a0984e8e68d7e23f8e46187986e38d98ca26582c230298a63de883662c6a5f25eaa5b0a1a975906e68a35e8a16730a419a7ec84694368cb05da92aa2064370b0a8c962fd61e0a088f6629830a5e68a5642f880a21f94f262fa7f2195a76509ee68a90d8b0209e58bf53c98a662ca8a662f6863a1898d23a798d9a18ce96a7e676703ca8627484fc31978fc2950578b9d98e9a3a098d5583c9ee28a4a6b584897e583989a9a28a1635e86965e296124a6929e259897e583989a35e8a69a95ca0a53e6a533a298da3a398d222b88a253b98a24199d21a93c6e2a28a77da92caee) (ReplayFast.packedGroup 6 0x1381c2461910a20b82662ab8ab62ae8aa22a49b3e9bba7264c3584b9db935a3a694295eae7264da517b45e8a469c99846648917b45e82664c4a78609992e2099989945ece0a099984a45e56eb265873d45ece9a4b8510b45e9186099915a45a97aa204866e9a2918e5e48d4a98c4fb72928aae2ad8aba2a88a92616985e442989246c8fb65ba58936168e9a45a57ab3a691b149ace8e48651c79c99441442d26a617985a4618676234804e010910a9eaa72607091c60419b31442d85e5ea910a481526b61797aa19d88d249aa7aa611526b010985a01381c2461985e00c97aa624810e625926a05d9b32711a72603c93a239f93a949ad25248880f26baa72649a58976168a4a0d358936178a4a2ab8ab62ae8aa22a4989262581064fe5897a34985f29282662ab8ab62ae8aa22a49866616826645691864b898924ba989661791cd625d86a62591cd626ce8e4c8586b20b866e3a6a54261a589725d908a3d7a5aa4ac585f62492ea28886b620b866e234825661792fe95090828b7a39e253a46a48482c69e0a3f68435893223a57d61bce9a4c4586b4c4a68a4bf585b61682662ad8aba2a48a4a2ab8aa299898679bb930d618cb568ec585f284a73d616e96e2ad8aba2a48a4a2ab8aa29bb98469e4985750c8e8e4d6584f4928e9a486584b64898476118e8e3a69441611d36a39f93795eacdfa290867623482d2944559b2389f79500c0ee649538b3038d194a7c9de0bf526784ea11e111a03947ac98698a4ebf230a4cd23dcc0e09e47e7227a70d0bddc0a1639cdd099c2660bd8ebe1f9936a27c88f5477caae2ad8aba2a88a9247748f7475918620b926603b8f964ae47e74a38ebe099937a1f98e7e4da47e709988f64cc87e635f8aae2ad8aba2a88a929bb935a3028e3523dd1860bd8ebe099937a19b8e864d68e7e4daa68a4d28d7e52e8e3623d8bbe053a56d442ce7e47f4ebf09987e64d449ab0b0a3111bdd4024be93890bdc2f61f982662ab8ab62ae8aa22a4916a4de91ea4a387e609993524cc89ee4618ebe4ca881e4758a2e4da8dd21bd921a0b08a4e420a2de26aa3de30f860e35746f73af8da244282664da9332461932a475935a1bd88fe4d24ebf09987e62ab8ab62ae8aa22a492fa47742f71f982664d491d645a897a4a792ba0a18d9a48693524618032010834256694da4cc8a2e19b8e8639f935a4daa68a289934a23292fa4ca86b60bd8ebd5e6c34206883315e3d0824f8529f09991d61f993520a086320b0830a1f991862ab8ab62ae8aa22a4897a39fa3de8b790824f8a6ee4a791b250aa6624f0578b2ab8ab62ae8aa22a496eb9bb91a54fee6ee49052cb09ea78a98e529739f925148dc66e00c8056013804248da68a9f2526b00c8056013804239fa7c947ae6eea4351df9bb93591f9c2661f9a3d248647e709991861f991de317880a47591ea589916947ac66e9a2934a27d82821d382c2244830e3728dd630fa4be4de51df4da82c24758dd227f89128b99169244c28224447e70b0826646191de05d93324d091d64d6828220ca5163d290423c4901a1f951df4cc899228196ea45a47e74ca86b603c87e632f81f9246cf524478f4a4108c4218c891a1f9426709991ca46182664fe92ca49a978a2648a3a0b08a2e19b91fe4a5a68a36891ea481a4a63758f423a291f64d0a876477578b49a899228e93fa09992963688e8248156eb2268a5549ad26a09991ed5b9c9fe232867e25b819e5b8d02241387925b7ce1223956db3a094214fed26a09993f9587d4ba09e560f3a094194fee3d247b53f33a591fd4edce8a3a594414ecce8a49452cb09991c549ace9a099926a47182c2185866e47f92ca9a291ea3de828e47252cb461882a4ed91f549ace9a099926a9e191fd49ace8e48182672ab8ab62ae8aa22a482668f4a6ee4b2897a3a38e9a4fc944249a94324eca5424228f5e91ba5aa4b653f34b28e9a2ad8aba2a48aae2a882668f4a6ee368a78644294294b2c2668f492ca23f93f94b2cab62ae8a922ab8aa2099a3d29bb941223289724fc941a4fd91864e486b628b92ca9e194220b1828636690623c982aa7488256466834275d53f719b86722658b8295fa7761cf53f32ad8aba2a48aae2a882668f4a6ee5048e828fd94214edd186207880a4eca57e4e8528319b94029a2942948ee2d2a3a4897228a57d099d18609988963a69282494923a4dfcda229089924a552832258e963a691864a094124df880a95f9392209880e466a6624ee537f2258e963a691864a0941209994223fa8f463d78f420b08dd201380424df93ba99881c2466834e05d93da7b1888e4e4537f3688a4228b874e9f493fa26292954a0cfea3d18f5e3d082c23748e9628b899228390be4df874e9f492814dfd3b64f693f24ef9d7a4df53f34d0901a4e653b745e93424695283245914723f918d225c8963faa2de42082c21858282461826619b8aae2ad8aba2a88a92451a6ee4a0a68a9e793b64f8929d4edd28e508529f19ba68a)) (q (ReplayFast.packedGroup 6 0x106a8f614a9b821359ba14d2d37e0dc84854b4c06a0f5837a3d68fa63d5a3424df841aa3d9b822ce8ce26ec8caa14b4ce32bb8d062e14bd70f58ce21bc8b61297daee2f58a5d432c8ce1b886ee6e987aaa284bd701a92d26eb83de0de8f6a432934a6ec8ade4df841a26c892a2958d026ed8bd66e652d326c892a3448a55297daee29792d10ded37e106837951fc4ba12a9bb69bf9b814b4d3a251f9b1227389424b481ca6e88e6a6cd84ba6ed8e525fb86526e6547f27388d226c94b245294c23a58e8a53194caa87a4bea838e324fecb2e4c453a327389420f09b8212a9e5e12b84a66cd9bb66e88e526e69b1219481ca5504a5f26c892a297538b0f083853fdc6ee3fd538739984b639a537f6e69b121178279297ca5e0898a554d2c9b224aa5614c4c8d62348aee94852ff6e39b9a11183724bec47e09e52f30899b554badbb23278b594b6c0a607581014b4c1ca0789b3612c9b8d4b3d2ce6df843e6d952cf118842e6ec485f0f092cd177c682177885d4b3cb269b88f8231252c31f492bf9b892bb3df8efe06152b31089e754a5d2964ac9e2210f9e454acc46a110a1114a5de5a849843a861444f113844a1168426810444f1139e061079e39113c42a1139de94a1c8522169a2149ac96e8c25253288a4cd492d24a2128842554524b551885a6874e632558e621fd52371baaa3948ace826a0522366e867e67d521366d883e54e51e72e5a6fe8ca83f5173c5d217351cf79ea07e119a219472ddb67934ae32b8a1c2331a1c52b8cca232ba1bd020c0822b851c7257aa013fdc06e3fd49a302189a103fc06203f489727f8895156c97e156518727ba9f945ee7828dd515b0868109454c17698d404b01380491a2caea1a24ecb11d8ec9220cb9aa92476f220806504fc13e1db51339de8065440c0668da509b37ea8dd0abc97e0ab479b1448799423c34208c40eb25c80e93edc9f68c7404b012a339365c6269d5468b02186892f4c91e124827914ac65614a4b332888a1a33349a32baa292093497725d89a281583ce82749a30f183be86c4977840a0ca0f6a019253c02610548fb2b68bd21a2489720692d11bdc9561d0455b209a47d099c6ce16388f905ec66e19c8732082873d019c17a09986f6484806615692524868a3a9c98e8249246f701986f625388961569379225c066283806626490be1bd80662648a5620289a22538a3a5ea91861bd916a05d934a01989764d088964cc932a25b87de03c91d5268c6f60198992461866e9a29c0a4da825642f91d645a8976225947e4ca497739e9359253c6f609992e11bdc066099918600c805601380421bd92b225392cea5b8e8a4b6494f253855a4b6494f4d092c222592be3cf91521ada7fa47246f7019817a09991860a3861e1bd937e253931231789764d0889622b92f24baa8a6456497709993223a2930d253ce824c846f7a5b806628e91861bd91c6264961a47f894e42f91b1253ce8a4ab942a22593a11bdc06626491863828e8248186f642f91bd1bdd2ae4ea88964ed9431156cdfa479406701982664c1855a508863e01982664c1855a64d9421156c0664d480660999306583894e9c9417b05e80668f482664c18a469c9941a64896d905fc14e7a9417b8f49352019cfb6426806605e855a05f826646193224b88a4a2ab8ab62ae8aa22a486f64ba92fa61946f72048b3230fa4c261b455b099855a3a392e1156d09a019817f18e833905ec2664bc908e64893c9019c0662928aae2ad8aba2a88a929bb817a099a96e4c3417b9db9855019d09a3ed82661bd8066484a8e649a9251019d1860998fb642692fa4e186f645e8a2e473a8e6019932a4cc937a4ae86b625d828e18d8d9a4f890828b790622689875019cfb642692fa4e182664618a2e1988e8e4f291324ea92da27b86b625d828e1878a2a420908a8b78fc68e78f5e440987605f817a26882be4188d96481a8b696a82b20198eb20078f723b0a6ca1568599473d2e26268da29f6986d45ed2fa45ea8e647393aa3a39329473cb3247346f71bd8266473d22a423ce8e4cc46f74be938646188fe30f92fa326908e473a39e42093e295089761bd51cf30f92fa9358c763a393a9423d32a4d2a4d6423a54145ed2f24ba910b25da4d68e7978d426cfb60999186442917a426922248d92864c4921239f91cd4a1cc3e4619846368a45e183a636613523748d9312a39984548dce7e48d9212a399251473c82e4bc9322368a49a420a05e473523720b92364c88da292692e2420986948de96e611522b4bca96e4f2522305d9212492a96e4a5509b4fe804201381c24428a4a099918619b867248888b62658b821cf80de426817648a509b426922b94b9211426c66e9a2a52e20b92f24bfa542420909aa4a8f1630fa51a07e814e13e938a4a1522319ba68a20ba57e48881767ce9b3e9c992f24bf867e4ba5223382866e48a921248d922219f9c0e9c953fb461910a2928aae2ad8aba2a88a9261281764fe584b6128a4a22f8042) (ReplayFast.packedGroup 6 0x4a39a81579ce9e69f51534548e9a6a05153930a9d630f915269955e357995e16badaea6bba07611a9e016bbc4621199e716badeae82a845e88442678c38265688c97e03e9861687c13e27859278fe9ca1642c3f238d58e39c298e260f8e8e60b58e33a08e9a60c418f599818e59658dfa6b99ed4b5ce8e4b558db49f8e8e49b58cb26f85e9499d26663284461129e7d632e6768635267820a0621149e0d107d266632842e10758cb632a0714c0caca4e852ef4c092e620d92ed635c93224d8b4d634cdee17a58cf01baa45624c67662445378d885353ebcb3aa384eff3bf8fad632d266108a055107e13a107a17d631c67219d87f6019444f113827910ac42a09e5777a778e3d5c3e8465bd970e18b9775630c932a8f58bf14a873149ade66792844677d4d6f27d9269285ca163798d6e38e589319c989201958bb31e80666f658b728ba87562ce12a62c9e7e109a14962cc4521089e414acc9d631aa3d94a5d2966f19b1e10e9b914a5d2966e784526c5529710984226c9442b4a5842a62c84264ac58b310aa1421149e3910ac456116842a78958af2339909624c8861fe55977729fa5113c44e62498ae119959562bddee10d9e2162ac84660458a72da83f1628c67e20da4b1627c4fa07b81d60fe589b100827936bcc8a36b9b855b1c0f25b14d3737c8d3639d56d727789be97a41af06b96d557ae81a57b43072a18a9a0c155e7579867e57a4a132758e5e20145631588d451b3ca1226286cd415d05661b5897264a645624c44e9fb586f2658da2904586b0fc985f8f68e213abdcde6228ead1bec97e4058f5e91d86f91a0cada01e8681616d55e68f81765d158572b483de89a584f10c843a6dc584b2a1a7295eacd62351578f28787b91a6c0669828c951a5dcde1a6869622e4df737c8df63db83055b6dd423849d39414cdf237d90520c1486f21b87f54bad2ea73143eb0fa8432a44a389207c81ea2d561b213a8b5583c02a044547f0729cc541ccac62e38b5a41c8c454e8c0ae24852eb4baa0dd4dfce965db534b11f931397282791b0c4821b082794bfe8da30c52f374083d286052eb0f7a0114b4e05a01950cb18ea4c9401caf68e04fbf5f998363a098393e9c1ce14b4f6b11d827932acdba38e4bdb32a8b8e1e38bd93d6c40a09e4eef0f3a6c12f5cb969ba8cb62c78f9e41e8c452d7c9cea234a5f0e48279272cf923ef8ecd0e3c38e09e49a302381090ded0063bb816501fc07e6d98217160852501fc94224a821601f9b4203fc58a371407f6d589a26cd807e0859bae4bf80fe6e083c62c880ae97c837903fc0fe08682166eb937e272893e12b9bb6201853e6cd89d2273894225184a67979ba20cf8cae3948c4d268d37e0dc847e03f83724df89a20859bae106811a1b89b1212e84aa6ed9b820f18cae98149a3081847d14ac092a41421708580fe23387266e98aea021937e106811a1b8872a3c79baa3d990021a087826c4452727489b20c042176d583724df80fe086847d056c6e204640ff03f852605640ff14980fe6ea9aee0859b3607680a624f89ca1fe8a5e01a837a52d94be3d9881ea1c45274df852614e9b8d085daee1499b8e12a9b820f0806a08540ff1499b8e6bb806a03f84aa6e083c208540ff03f85266e38d12297937e10689ca24f89b214a815a6d58b5e6e989a21b888c623088062cb8ce2a5649a327489ca24f894626887720d388be0cf84b62014b5f34489ca24f871a2bd8f022308b2e201452b14992f26e3415b6bb85264e89b8d03fc5266e38a5e6bb806a6eb8ad20f7837a3d98f6a3b6907605681c62d786e21bc80f26ea9b1203f90ca6cd9bb22f58b5a2c885292f5cc9a32788c21fc9bb52d7dbae6bb806a0f7837a3da90762b48bd62d79bb52f5dbae05681c61499b8e29789d22518bd66d5834e12d833d2f5c5266e39bae6bb806a0f782170de8f568d0947d056daee01a83de0de8f663b68eea1499b8e297937e1068f5a6ea8fa66ed8bd634086e26c492d21dc815a0489b36085a5654b4c6e24bc88c53e9daee01a85266e38ad20f7837a3d98eda3da90763d69baa2c78b5e43292e92d7cb1e32b8b5d3d6c6f22f5c10202980aa6cd852b12a9b81149daee01a937e10683d60de8f5a3e985266ea81ee14a9bb6330852d14adaee1499baa01a83d60de8f6a41d852a2f59bad14adaee1499baa07b806a0f5837a3d98eda2338b2e14a93120d9802e6e080aa04086e21baaa0a6e9452b13e9349149daee01a83d60de8f5a3e98f628d584fa5e396da14a92d26cd81d64df841a149852e5839bae2cb931236e836e3a59bba9d09b954b4daee13e978e5b69bae14a8cfa1b88a5e1fc961a230452b6bb84fa5e396da6eb86e201a83d60de8f568d09bb6a3d92d26e081d62ce9b36338852a32a9bb15e3daee01a83d60de8f663b692da6cd9b12078810202a9b821379bb632f852b6bb852a6ed56db4df83724328485297ca5e4bf561b0849b55583ccd66ec452b01a83d60de8f5a3e98f568d0937e))) (q (q (ReplayFast.packedGroup 6 0x384a4cf0789e7592ace36163894971dd8c690e985692fa9ba0465bf30f883ca8375be324c8dc5609dc765b69d4274b88e2609432f0cb834d6d1dbf26f888e26d1647f71683e27c6647b14595aa1f88e82567aa0e56b647774ba02675096da23899f587ac51619595aa87a8e1287863832ce8dc28e0646f19f9d2d91acbce56c43d70f59ca20f8a0750f5c3da0f59d35538d4e20f583be731645f1b888b98d4e6e28d4824d8cce3329b2574b19c97490e1c386838643f130a0e101bc6ee01b64331dfa179906c1ee0759f151d1c36a1d1a9dd904cb8e3e063fb3358cbe88650938f690918fad4ca52c8e82531639310ca39140cc06207290318f9c0a607681858e4c0768e450339b8903205563df2c398b98edc72a8ed63cf13686998eec71a8c363b733ea3a54a9cd064a952db2e68d2542cccf2923406f01b8ace4b690b29b963b3344872a8e25547551928721192853e0e8f63e0a1498ebc1d614b52bb2c1847a42a437b01e845a1e3837a1a04eef0488eee02b92b98e9cb2e8f955475518842a05638b08888c580acac61e3a029551d56e21395458e0cdb60345b530489b51622caf662283018dfcb6635b637767299ee19f99b1120c64631d84818dac8e259a53d720393d58c9cb963bda3260fd9c0f106854969ae69a68c883a69a556b20e956964bd9ca2129535184dc0e665861264b56c754280fa52b55c7516964a03d95dd56dd6c657180f656d56c703b96c58d8c0fa554566f51a80f659b4f6f3db84b6a125a1b36897a668654875d0867e5d9461b18694858d0e2b6516632b1d3a329581e3628d0960668363635cb977e18697118d0c62618c99518cec2c2a1f63372ed8e058a8c0f225f90163d7a2a18caca364098f4240ea4a98c7ddca7f763131129f856f6dfde6f69f852f1e3122f18bca67463136828bce673630b66d867e67362eb81f9e7a10ca1456bbcc426bb62b78ab94b203e95258abc0f203b97d18a8e43253362930f69f858a3dd0285f86ea85e522b14f92298a1dd020729ef9432c2de43243af2c983ae3e08c4589bc78e7f461c7009a1c589acd4aa0c61c71d8a4cd410d0423d261c303c80f657d61bf03c80f6576614b2c98c4984ad8c69855c0b32ca2853c0caf63c051c725191c5615db96a1a4dff19c9c0901ac06a61546831e38681158cdfe15857ab36797a9012c03601261273198c5a31c80662af611328caa2d843c772a9347232a187215ebc6e25eb491b3758919840d8c69934d5b2b48d5943ad0ea38d4f033448f01832c0dea045c83185958d53ce59272081d653c50434109fa536acdaa9f55fa71d39fa5702ca922ad9c09462d18a3439131121cc06121606319c86765d24df737da2e9064c192978605f3a6a05b3a395b16f3dbce569543b3a69439810c06622198c5806c98a3715fa7203a3b57dfd77e5dece825de5f3b18799396b2cf6e92f44870e484856b1dac66b247e33a687e17abd0963db5e5b3a09acd6b1ce82a6b9ac5634c56e6345e4320da8b56b2e9ae6b25a8f6a38e9e3a69a956a3da8a3a59a8d78eca626b08e966b15e231fe8065783cb6a3495b376cd998d4e2dfe27219fe67e59f867b09dd20188ae64e25deb8cd8c2976dcc1209e47df25b880e1f75d7728ba4e9745c8aa1d05c4720d8fc1706cda636795fd703c62218698e9702d8ba19da56a0195bdb1199dd16f3ce825685bbb6ee8e823a39a8d6eeda923a69a9d1f9c7e609e5bb7880a0720f1a0d96ecc93a2578dc56ebcb8226598796eace826ea5ba76e98e823a399296eace8e5a95ba764e8e9a64b56ab5ad8e9a5aa5ba30b7863a8a85b9b037a8816e5e6f66f38e9a3a09add6e4c6b6203a39e8ab5b8f2d587016e0cc1e9b14a7f1ad880e29f53e342193e16dfdf467f488e27f95b676c08bf68ae448339c8e6e257a9e1113c4821135b573a691ed3dbcc920198f6d6d0dc3a92f5b3f3a595a16cdce966645b333a594716c7c9963715a232089a214dfdb1e4df5b273a78e9a5ab5b1f3a78e9a5de537f4df97716c5ce9e3a699996c4d4fe3a78e9664a4e33282a4c23788d7ea8390f238c5aef205a5e56a1c3be81c501f68880fa2e4cb924075a838bba45a9365a7f221a83569ec83e0025a673689a1b9a1a649671e81e22f45e327589da17852ab26d903f2758e391bfc85625f80f205d86fe4aa4f1721a92a273092b11bfccae21586b6a88903e41190163c586fe33781f9414d0529ec591b26e967f27587b9502d40a501805942dcbea42d515359f91515d2c806019567f3a3a9c5579c40a122522b3048d19454e9b267e4a63a5f8e9a3a499f10eac3aa6714533283834629843ab0ea974a14c91526a18e9a6bb51530ea974a3a385338f49a790eac3aa69e85323a39a8514cc3aa69e95e60ea9a7a3a685326a043ab4549a7e0ea9a863cf9b1646343ab48a967e4549a7e26483aa317a3c60d2887e686918e4ab9a65454ce8a6a1a2e6463991a1879b1269f9b164549a796c5d67ea2e9a664aba44a6865b133a59aef) (ReplayFast.packedGroup 6 0x994adb0d3a31d178ca222f4842a82b868234a888e13384d26de87c6a4c8ada40da7321784adb2f48a2282b93421a08d2a2239b7a227842a1018362288a0aea358adaa4c839687add420d342670338c760996083161986d7b0dfda7e5a69e7b0546b3a694697dcd47651c8e7e51a426710a8bd2033a08234a8266a2c88a20de8bda13188a213484ce89b865657a90f69c257b72659f71099c0ce8208d2a10a8bd2326a30e09997b60718f3e0de84c687f84ce89b8656888a1f679a845a87a626f875a1e21e39e65888d82619f98dd87ae1ea87c57b7820842a326811a13184d2122a3ea6fca47e5ed9cc69a79d3587fc212774a26e7f75bbf6ef99e987adf129a7a0d5852de6a0739f11817d5ea8179bcd820c42a2f48cfa2dd8b8290e82661a7837a820a14a0d08c7a13384d29f7822e195a73660998de100a77e863e9b65c8614b134823183ac56a35160838208656133a7dd820d5ea637982620fa5397dcc5868dc5f6f0a483317d8d846508941a3a0a771750c2920cf55eb9bc953d43dd5ea07390f557ade720f39e1543ddf1a0f39ee541ac1ee0789e6d40cc4d210a4d439069d320779c5923ec4d203645d78049eda81d9302820415f1758d4215940cf9e888fa2f480ce40c815e8b98992406a1868628ca20469d0257a906a43d8da210294ed43dd6b203b95ad41ad5ea6eea2b603b90f523ec15e40c8bd29e88a22615a4be36889d6102858637189962628f221f1415f9e88bd2033903241a8a0e264911290ea1868628b8e328815e23e9c47161aa0d057e18a328815e394a1761928582989415f6b98e120575bbb5978e825ab506b861a7a241a5b6f4d694323a394116b3c08e6db506b8628ca2615a4be357860e41a9bba1619856368a18e3718e12265898a6a59ada6829a5a7119acd6eec9de27589ba0d88afaa6e9c3a8c38b3685e9bba1fd880623182120bf5bbb22ca17e69b877e6a2574b5f9982a3a6983541ad35a50a8e9a50450332f48d22346903221a80661a0cb6a2e0868140ccd1a2f48d22033a1868628b8e32888fb8eea17a36e85828639f627918e1223e4f8319d84ca5d2437b6ee9069059c12240c415f161a18d033c0ce2f48f820de40070578006059437b0de901a7504adb160a6822b6a931750c5827505f570d2a5dd750ca220c0a9326dec8fe3c85b472888e362528e3e23ca471102cafa288a0ae0d8a4bea6e8409552d53a56b90f73a095a93e0cd22033886a019888e3468bd22da86812b6c09e23f86a91a0cafa1028a220d888fe3c887c6a4c875e0c08a7a2af90a215d8d45102ca22275a42e1f1809609d86a9033cbd21a080ce2b6840a0d29b45102cada0238d1a10a83623e0811a80b898e1618dc60e484093e0c04201998c621c810d033c6822f480ce8b98adb346837b1608f81033c682346842a2f4a4aa8fe80ce54e94c2161a479033e3fa92a90f626491121228132130837a93b81c20338bda1cf437b8c3837a1f38ad943dd0f655283796d2c93224d987f2d3a53143dc9963e098569258da243d8dc5552c7ce8fe985688884be357437b8c3954a22ea20287b9e6e881805e1bb83791a0cbd21a09b4a61f9b7971dc58290b5b7b0d8a7a2046872a71d5b4b2f48682348872a046821e6d1c5820bc582791399b11a0d8261a08bd261fc5820bc834a3e0440b1028a79609cbd21a08d2222aa30e22ba0420718afa10aa3fa0d88b6aa899092099858236e82f208498261959ac67db84be6df987e6ee8ffb3fe88e287f587f79aa1fa74ba1f67c4845a0f29b79609d8de41a818e3fea1fe097825a91d88e279aa1f67c4845a38480a6048a38e4d9935e61f506b67499d639f99c93fedf7a76e878e7dc42672628a1a0994f832528ff92f6c8fe92d48fb1e3807a23888f92b6dd4270b9d3a74f97b674b9cc62e38ada852906a2f646832f4842a3e086e22658b8236e858238d868289ca4b51a0e02e106a3fa1a08902609918e530953a0f2a1ea12f9b7d609e3fa12281e21309e7a79d9e6a79f9e162e38ada93683caa00a34d3e0cf820198bd28fe83628c38dba370858238d8902609918e8d09b4a6d19b7e0f294c2a89a3e96dfe0ea83588e27d558278c385823708dba2408e366094f832f48f822e0a4ee36e858238d8ffb615a42e92f4f8328f87ce8fe83628c38dba370858238d89023fea3426d18f828da9b7e348636b53095aa0f28e12838634374b96daa315b7f21f8dba37089024638e3628f87ce8fe9b463e0a3421959f6e6df832e818aa268fa83ca838a0d6384a8c56d1cdba37089024639b468e04ffb8c38582609468370b9d3a74f97b674b86822e3878e2b68ff9609e36a70b9d3a74b98265b6878e14599d18dac1e279a9dba8da9e7d904dc2e74e878e74b62238c388c6888956e555959e20d9e6e881878e87b62237509c2e07a805d750c1e279e9e769049e15122dd4270b81ce716442b12284290dec1e20de57b75ed9c2d750c1d60789d9d3e0e21e8888b8e750a2223e0a0e9936d6da)) (q (ReplayFast.packedGroup 6 0x19869a26e89d627783960bf814287a440b1df80ce1a0a4761d88d5e92f840a12ca4696c4db12a70990560be7023a58e9e60b65231d8a4be0898ad9944d85693bc4ae6a3c4a6357477f1a0a496033877e6a398568d0cda212da3416a3e4aa925477f033a4961a0a4aa615a4be35789ba27589de0bfa4ee08987c26a38bda1df64ef191834d936e31a98864971a0848e1288682123849a35780ce944647791da212328a21591dccae331a21991ac9d6671626f89b9d31904df9672183c27e163bb8ee8e963a794158eed34e3a493616d1d40e4d58e8e50b524b2159249509e0e681f83c274f4cd3509940e3a693551d8c7628828ca2881476332e8cd288640cf03387621a0849612347631d880cf1a080ce288853e8be87c6276a71d1d8c48e0da80ce1a08542128849a1278762345888e6d1a0ae04692e982bcd5e6384763288a0ae34487c21ef89da1d882fe0c0809a87a582792598258a6deda0f09ee589be0720f0a0d94a7dd3270b81d2716478793b9d3d057cffa4a740cf033815e12b87854a7e1f21bc9d2d1e1c0ce14fa26e03387860574ffb1b986ea74d47878be827a4a78cfe32684a231da29a0de98e23fe878589bc0ce473815d87ec85e80a81d282ddf1a0f19ed980addf20f19e716eedd9e7b99f1a91d9ed96cae4762c89b2a70b5ac7948a2114b2df867e583c67f6529f38d8a2638f8de68ee91cd48ddca274e843673951cf128848d057c15e92a91cd099c26688151cf05780ce14f8a2638f8dea9228e36326827a252848e4738416127849600d804e150849a11992ca973a46a02b8e5248d9aea4ba83ae29b892148dc48e0da98a530ee13281a84368784adb26e929d1dfc77e8819bba79d415f0578c9a033853e150827a8be8c3a0de92369368ada125849e126a26e6b18ffa87d9e6a87e8bce0538e5256c5ac790ca41282da0de8389e1680a9ee52b6c27a0dea4da8bea29a3fea4121e184aa1298ada93aa5fa723478782d87853fee2fa42a8b0e23f85823fe98df6b198dd8a6e1f679a844284d5237344a7362e0877e904a20679d923687d60b790ca4120f4a2121e39e7130ec0ce30e854214f849e12684828a68e6e04e89ba0d382fd30ec0ce14f827a150a3f62b6478782da0e27858c3a835415f033878605765370729ca1949c0b697364772c88ad22d6a6029a952eb91d92e9119df1e76784667b6646b81aa1e2819c466799415f1238c9a127849a125853e150827a6ba92ca2c8a5260f1a07a81f9eda77ca06a2e380ae3948c464358eba0ec8596819815e0de814e91a415f8a68e6e011815d949cd5e0dea4db9ada4da519c14e51952cb4b2a0e10c1c4a60c183b9948e07610da13d91de4760f183d27286497913a4963a09a556cacad20f79b2a01a64ef739984271664eb93a9f7203ea44e55464eb03d80ee913966d936d82e60f8e8e5fa647781d9d360f0a0dd90ce1f274b83d2835634f20196ea22d6223888867e6b146cb1b286d222d629b952a9de39b5bbb1e0a1f52f8c67e69447873448c9a123836a127849a125853e09e8786886a20679d9f1e878a0e207481221f480ae3948be229d47876318c9a6ee8786a8983794b2de16119a011123c48e4b25c478819bbb81c846679b485f78581d27b947871df87861a99e7a77c9c2e7679e162e3885d1dfe8961e1877e79a509339483ad217c7d2217426784e843681c40cf9e8868203382662f4842a7118afa8fe4cfb1338df5099c68233e826686180ce8b98bd26eea1828a6901a424629b8b9a1866eea182331954a2f4a43a791842a1349efa0729d029a8a17a1e39a9a6739bc73a09a956eecbd28a68429642dbba39e8e8a5984cfb1a08cfa34a88a222b8266860a1860338bd2424de4610aa4ee91d4cfb1a080ce33ea4391b0c56a42546831a080ce0998bd286186c2424a182331a5129948da23228c923209e4610aa4da1338a2239aa34e1a650931a080ce0998bd26f09bc61b08b2e2be90928fe8429424d8568078e362898d624248bae6db46830338c6231b86c231e80666428c760998bd286186828608d2a791842a93a84d2223889e93b9ef9633d8ce74046832f4a18633e8b821a0a17e6dea431936e4da6a3da8e673651b6a399ce6748e9267265176639b1665465139e8985593bdb7a046a17a740a02b04881ca80a64eb0dea4db1e38bda85e64979139a514e8defa4e8a0c11a0c37a7d8868191fc3c274062878a19e4591ec4ce10a64771349ef9906c1da7be46c30d8836a1b063fb32480660da84ce0e060eb0d88a7a428a0e98fac0360098115099e3ea0995b6f9bb9b6d8fae4aa2f463df8f783be0f3a0758f7e0120f6a0dd8eec3628f7636b4df972d8d3cb1291c426709980ce2f4842a36884ce8d0dc7639a4fbf6968e9a69345e356787e254e426709980ce2f4842a8a685e2615a2e655284d2122808e04280be43d8fbd8a6cbb22cb8afa325a35e134a29a615631f5508e7a54f61ff880a0da87b8ace24845e33358cde884426703385e2) (ReplayFast.packedGroup 6 0x86254e385f8cbe882547f2fc8c168a08a7a4dfdbe22d3526f01f984e6c851eba62959d43acd6243a518b9009b01456e07679c843284f510f81aa13210c9e6541edfa27744fc3a7c9f8532ac7862e097e25f588365f44ae73a694c51cbca261cb478728998da1cbcb6a629a3ed1a0e17e6a1a0d911fe3de830a6568604083020847e1a047137e594e2830468302093110facc1a6d9420f21197d5020c3ea12c8ae621780822b986820fa820e12c9d721a080ce1528c221cb871222f81be36d87851c4e26e54c87127f5472f0338c1a3088bf620298c61cb8caa3f08f9e1e14fc33a2884a6a44f9f6d1a1ea20f8a266938b7239bc3f28fb4cab3a78ca9020cae61a083ea12c820e020885f3579855020c68202087874ba9532217420f0838206904408312c9d721a080ce1528c221e1808222f81be36dcdba2898e3a277834e9204083382a1da89ba20a39495321a98dba6759f765e1a1ee88399fa19f80811e1c80a631878636d885a64b4db767f8cab211a1e92b9c3ea12c80ce3428d0e14f854209e8ae682b8c0a6148c4a452a65e315cc0a315926e60394ea20f881a5ff98161b18742265852a61e4c573a398a9312d7e252c97d65fb88468768e528824ae715080ce3438d0a12c92ea6ed80b654ca02a4b2915a1c4a42e0d3809239b83220c08a220de8782835a1f20f1a06d248c3020b1834d217d2ca1c4ca260d383220c0459f82d9ee50fac9221a083ea7b99eee7c89eda2e583c67c68dba7c98ae67678432049807616746831df876213dc68213d8e9e3a2983113dd82a3a398390fac4f660b84f614e827a0fa892281880ce42b885e088a65e8ba87d232e8711217c0ce2bb853a09e94262178cba99782263128bae615a0e630a4c4b36e94a9217d42614e827a1c487d2820a65d1c4e9fe6aa87623a69ab513dc3ea24884f681880ce15287121cba1fa6ed92ca0d3864629d9b951cbcc5630687e26cf85e11c4c0ce248854a10683ea13da0622bb8c5632a8712312872e074885e32e9e79312caee1c4947d217c1d22179e7a7898b261f48b96610910e3124cab033a0621528aee315860e13e929e1978fe28b78db63a58e9e32a9856a2a8646664992a929937d36dc60e13e865e3f8a2de0338db632a9856a2a864694594fe929976d32ac54a3088a2667189d632a4db7370880a13e80ce3a38fc236d98566999e3a36e87aa8094db71528c221d888c66b4871a36e91e9315cc563a58e9e3a295a24649b665694c57178959e4679b66a6243eb24884f60fa92ea5d2a062033854a1e1a1fa6ed92ca0d386466158a7735f8e22308a4691e1c54a29d953a54d8c1a1a4ce9254f43eb24884f60338aee0fa86925099e7a1c481d21cba5627f8469303389220fa81c61528aee13d869232e87861c4947e1cbc1c66fb9bea1cb8db62589fd602ea6ae0ca802a0a6478731187860f081ca77c47870338c462c980ae4a7869210681c613d9ce61e1812a2e5a3263e7907a46295fa1f38c560628e4a0c298561928dba5e455fb07188be6778c2205d98561919729462c1c63a48e8657e87ce05d88be308985619197311a4c1c62bb84f61a48712462947f8ec872a1e8a471462c1c6200918a6789bee6fa81761cb8db65cb89620ca9fd51a4c1c64a78c461a4a53677c4c4751f9e151a4d9fe1068b260f09ce61e18b963e7907a3118c4a39287ce1a48c2222f43eb0338aee248a06229da29e81fa1460fa9e798a7c0ce248a0622bb8a7614e90ae09e918a997a6d282060e72a69b41462ccba95450af2bba94a978a72d29dc54a54e916254d8e92a629b6654f492314f827a2489eee7b68432767492315080ce3438d0a326957e8a7914a29da0e6885892281f4a77326a55632687d229d9816956a33e603883e5ff4a771f48e8e2148a7643590ae3ae8b629b8a0dd452d14a52f8e9a3a394c646294c98a7cc9a5f894b28a7a557836a072880892302b8ad2248629f211882e5f5a5565f6557f15080ce3438d0a4ba9bb695a87d2959a1fa4b2834e04684828a7958a3a3957d95ae0e688583c681f65670338d0a3439bb64ba854287e952e8cf8119958c72a90365531f499e1948cb46a3843d70f5a04a74083de860641b85e86ee8604d43350a41a74064971ca808ea08529f925929d937e6aa53b6287122a285721c0f2721641b906a17d925e49692ade6e0729f15925c1e60769d9d91fc0ba5e863f336d8dc29aba3f204652f34bc83ce0f29d357e5d4e291fa049334ccd27e563438d08e3d91cc806230602b80a9e158eec98a2658f214e1cda24e1634326ea47187ada9a6738e8e6a26083089a41160bd2ea5d2c21a4b24e6b26fa4dd396c2224ba4cd37f683d27214c8382081192ebe3ba334477f60b97491d8e4c212d92891a0d7e65f88e865fb440b2eb8b3e3968c950e5c49a82b41433949a05033e496033868292a8142615849a1288d5d050c77e033868292a9856050a3429484143033a4aa6158da20d88682152840a12d84ba3208c923228e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x30182020208ac2818836a2e9a2ba3999c3a1a98c121b2aa2634988aa326841a11f9bba2c681c601a821e3f0406b11f8786312a3ae4278faa804a0de8bc80692b0c4ca35746cb03385d63048c0602082021a98ba60daa0628ae8e6670eaa2634986ca33945d703380820808ac21a98ba60da827a3e0804e04c8ae62dbaa2617590652dbc04e11f87122bba2ba3998df22dba3e93e0e54aa134ae7080a54a818827a03380820808ac21a98ba60da8416a89847e34985d630d888e95da28652c8ae652f4c577be81d285f4ac30da918a3e09d71253c49e818836a126a62d1a9c08208083971268d5d080c2021a983962538081175e66e0448ac22bf926631593a211285d5452de460779e6d253d85603384f611f92f211d808e53946a70e598561a9808203384720e5820243a894e41ad82e13d494f0da849e818a67a161947d1a9c08203384720e58549167d1eaa6295363a295a50e5c0ce02082020e5859e2538d2622786a526cc586160a9951a9cba611d8b061a98c35253c59e080839602080ce11d8b060e7808e4bc8026a1380320df98e23028d7e74389b2253459f0338d0e63180820e584762c182022e9839e0098096a139852a608c350e5c59e0338396080847e30298e1167c0ce0e58c0a080859d3f0ea427b0a0c2812a18a7bea35285e4f9f85e844a81b4cab0dd9bcd315de164c09d9d312dca27319b2a74d478711fa0c28129b2a86043971e182020e5847e638439703380822e9878611c8c36343979e150811a0e5459f16798e10e5c08208092ea0e547eb9ce813f1fa813d1e1c2021e18d260338c0e09e80822e98c4a221813e2548ffa9ce813aa0b83421924c4b1e180ce303827a31289523fe808260380cd312c2021e1847e9c180820338c0e09ea28604ca84e2548ffa4b4894f03380820808c0e9c1a28604ca84e5e48ba60da8bfe29e8dee38b83f22d382d21b49a1d1e1c5420338082080836a53a849e3438c9a126878614a859e312914a315a0da87f80ae7c5459f020849e55f859d1e1cd0e4ba929e4528c49080c0ce02082021e18caa3b28a1e3b284762bb8ba60e7a39a2534cab0338d06631856311d8aee2e9836a2da8a7a0e78abe4288026158a84d1e1c0ce08080822e98aee11d8c3611d8aee1a9c39e0098096a27a84d1a0c1ea0739f15080cf9e32a820261580ce1e18c221a9808211c84f6a7a982a1a08cbb0878fc11a0ccba1a0878287a4f9f32a820261580ce1e18c2202084722bb8ba64a998c632e91ea3e7868213d4f9f87a98562118f9d1e1c2026158caa0338aee0208ba630b906a2dc8a1e8faa39aa13413b920a7be04e8415080ccaa03380823418d0a63187861a098326a4820230486a60dea9ea1e09829080d8320338ba62bb8c363428d06631836a57582022da8d066318ba60da8aee2af9b022628d6689c5b032e9836a2bb8d066318a7a2da8abe34287269eea84e1d184f217290a235155d708ca79a02d95d56a4cb8204658330338ba60da8aee34198c61cb582b7919e160ef9df1603d426996834e6a1a84e949863a13c542728994aa9ef8e2a8c14ffb6dc9bc21129b2132accaa3fe871213d50af2ad9b6d41ad8562e9836a30b90ea6dba28132acffa1c480ce0208d0663187872e080ce3418aee2e9836a6388c0a53a87865f58caaa2897de94e97d13fec0820338d0a11c849e15284f642b9426320aa06820a26d320e29a71649032408c8285f906a74c4c8307981ea7404903791906a70b411360a9831020c0820d88ffa6038902023811213a98569d8a4be6a48c8208298c6a6e81156a4cda261ec08e9374c832d78a42023a3f1044c08224080ce2c183620448da2320a042a899879044c082240808e6038ffa03384ea02d81120828d262e08115044c0b67d8808e044992f0238b060d8839e9aa9c1a53b41132e08111240d80e020890262a9855240d80e3fe808224092f263898ab71da4bd240d80e3fe80ce0208b060d88d062e08b6a6319b4263898261608dba37098aa304837a8c3a28e24098de8889b7e0f29d2d62ac582638827a8bea28e24084fe637818e5ff80fa605580f3fe80ce020992e60384ea9d8817b0238b060d8839e9aa8bf653ba4fa045817a29e580f64ba4c23fe98aa13d92f34bc980e83058ab62a80816a1ca26248c9220bc58ab0338c0e62a59c735f94a964bc0821608dbaa65592b023a4f961fe17a1e0a17d3fec082033987e3fe992a150985564ac0ce020847a62acb060e798a735f8096a65503f287903e5e3587f11e8b060d88a422d7a4c2368a4be26e89de77a8d0a34398c661edb4a53b4ffb02080ce4ae847a2c18372152a6ba0e7a2fa34380321ce985260998e290c8ffa58086ee88058532c183622f98d7e29e856a37189322d3a3ca8f697a960ce18a32ba18160accbe337a215603d2f260358171099ce5603dbf273157ff76e9e6a2389e7d5d2cb060d88be661a4e631fd8e621b4a53157ed9b220399dd538c32e8b54ce78ae987d32ed4e232e8ce6) (ReplayFast.packedGroup 6 0x30d47632a18b060ee934a00d8f8114dc11201b80ce01a83660fca0623018bee414a2ba12f8e6671d934901bc1120fc806a0338c262db8d2622788aa01b98e20ce83d602f821e99982f10cecb060e7833a30d406f309806a26c934a12f8b6e09ea66e2548ffa4d281120fc8d2622a889e32681c601a836603394eaa288b5a29a83d62d8806e1d8865614d4c4b6059c2d2dbc11201a8b6e0334c2704483f201a80ce30398e22db8d2630983d60879fda8a49fa9309c0ce01a83f281881122db83667068c2602f9879309c06a033811230483f28188c0e0de8b6e34988aa8c385826388c4a16198268dc898a637a2223094c4b0338c128c38582303982601a8366706837a63895fe18f98de8888586309e7e287c83e274b4b6f341a75208b4b4790b8d4529ac21e509433b0088a9a0ee41130fc806a0449a8e61581120fc806a129849614e827a2d18b6e49ba2ea29a910e4568cae3949ade41e833a581977e041a4552dbce0a033858653985828be92aa15a80220ee984a1dc978e0899fd27d19fe634c9fc52d1d85601a83f2818836631280cd29adb766d79b9d044c3f201a811235784be62a9349044c3f2818806a033985613d8c8a0448cba33483d629a80be0ee8b466128a1e35fa39a371a84e009a6a929ac0ce3348ba68188c8a3088c1a818836629e801229a823235f92aa2018b6d29ac3d60878a6a3094cd399e84762878d7e5398e3a8e68026a774cbb6158c9726c9349322c366312cb3a2bb8dba6174c2730988023154c2785fa0720f6a2010fcc06a03383f233d989233b8cf208b80be131992e4d243f301a84ae01a84c62d080ce2e683664d28b060fc86c261590ae2878e6d0fcc4c64d28b062d08b9a0d9a69292386c242b856a0fc443310c9c2d2d8d8ce7be406f8799f0e01b9d292d6cf9e79a49a357e883620499a91d8cace2d88b5a1bb8b1e74f46c32d08366324a3cd11fe30a67c43f329e83f2309408324c89569a1406b01a808231d847d138c81a21199dd11fc08201a80ce1d88bae1df86c217884e211f854a11e8c92322938612ea1fa0198df26ed9b8268644e31d88bae02080ce01a8b9a2bb8b2e1388c9212d8699080c2021caa2851b0cc4a11f87621df808201a80ce2e68c92322938612d853a26e89d62688e5a4bf447f0208762368877e2eb80ce01a8b9a11f92f22c18eca61e8c2a01080b632284e63db90a21b04c4b1d880ce01a888214e84e301a80ce1d888820208aee138a3fa1398f6e4d28dba1b047e335f92a91a4d7a68d145e317886921f89b3d1a4c69254d44e33248c8a13884d226893491d8cc4a1d88081320cc92019836a33e4c5769b9a4e6a2880e6aa4c4b01a8082324806632280ce2e6928a133934a0d88b0661a4c473689b1d268cb9a0d88b061a647f33a193711c8e7128c147138809d3202ec6ee87b40831c480ba020806a033985613d87221fc92f202d81791fcc0ce2e68b2e32581a606e87f216789a2240471302084f61c480ba020847e26c9855309e3da351a27d2dbc06622c8a7a6c74b5f6859a691c4c71202e8082033806a2e68aee2cb90f232596ba21ea41e9238c2610789b6a128e6d1c4c0ba02080ce01a8b9a61584f6167871211f92f20d88b060238b5e0e7aa1635f97a6371810a0108a791c4c08216780ba01a87128a1a3b60804713033806a2e680822cb8c9643ca2aa16784f602e87124a9820102ec06a12e80b91a0c0921cc44337398432728418b7859e7270b8ff679a40bb062808201a80ce61584f602e86822c1847a4aeaa368be8d7e40f8226334468341a80bb13d985615284b611e92ea4b29a860d3a5ce02e9c8d062c082033806a2e68aee2cb90f212e8c96a4586c6a8d8c26106847a14e859e13d8dba062a3b24aa87f9062c7ce320929e31180ae3c08db60c2868204881ca0629ca274b8efa01d9b0d1a0ddf20f09c2d080c2021a08c552d7c20243d8c551b2c42679b40831b280ce01a8cee31e80662d780b664b80812d7c06a31e806631b80ce33b8cf64bc80820d88b0662e98e22b9c3628f6856a5ea4ac361f9e451e1e1da7998782875472313493491b2c0ce01a8cf233b8cf62e6841e02083622c187223038c120de8a7a62e863e92d86ca26594ed1b2d8261b2a2227c4472303380822c190aa1c8806a0338cee33d92f2638472302080ce01a8cf21078c6e5d280cd1b2d8de609a222843a17a79aa0d687ca14a3bb46a739f936118fc98a3598dc5175c2c65b3441f19c867678842034529d9d020c06a0338cee33d847e0208c7a01980ce6388bfe2e6836a31b9869020c0ce01a8cee33d847e6388c0e09e8c0a2ff8cf22e6841e31e8c6e019a6b228998da39b406b0808b5e2908082033806a11d85d6357a67a3b28a1e378863e8c145d702080ce01a84762c182023e080260e7406b080808235784ca818806a1a982022d78a4203380822e9836a175877e11fa6da1c4a4be2bba9ba26e89d670e811a32e87ba024872202e8115175e4c2080406b03385d6)) (q (ReplayFast.packedGroup 5 0xce841a7f69faa0f8841e74f443301b806a1308c95107dd3670b9ce674a81263948bd5100c9ee79043d71a68379057c15e1c443073129d01080ca8629a4113a3c925102ec2d2179406f080806a12b836602ea06202f83060f598560338d0e129811201b811a042899602280921cc895a0bc9c8e0d343d708080ce02e806a12ba062044806e0d983d63438bfe3028be653a852a04689961cc8b4a8f543d7080806a02e84ae818811201b8366033854a3088c1a2fd8a7a0f58402265a3d63718b4a35e98bd100c06e04680b90f5c36612ba06229e869102ec06a08084ae12584a6044806e03383d6343853e4a7827a93ba706107a2fa1ce840257a9826057956202e805d107d29e456a65e10c910e8ba83de1bc8e527b6955e1f4a33e56244032ff839e0259a850f5c06a08084ae129806e0338d5e615859e4a78a761524203033806a01b811208083d681884da02f992e4d28ba604684761078d26223837a042808a26584be20280de2ef83ba2a1a37230d840235298e236198de27d82f20d39c8e09f84ee14da79625c82b23ca8f3a18f8516184a17518fda023738e2514dc18e1459ba65aa862285d44ef57a8caa7dc44db107806a044820261584770f580be3578da212f987a4d2441f01a806e08080be042808a6a143d702f9b39080c202107811201aa28613684760f5934a12fa0ad11dc11210782028a184da349806e01a80ce11d9c765fe44778a1a70657a847609e833a8be84fe2239d02906982511dc58230484762f684ee17580120c089b68d344db349a06201b806a0d980ce3028c0e462a7060f5a2fa35f80124aaa34d080c41e01b8536080441f044806e01a83660338b9a2d084da1b08cf231d841e350a7060f58b061608abe29e863e1cb95ea1958c12288a2faa4646570dea4b62b086561e1472f2c18ae51b0c06a13180ce2e6806e8a1934a2c186c2167469b888982514de4c21cb420301ba2861784113044806e2e0811a03381123428d06350806a0d98cee818aa2601ba05e033811233ba0622bb853601a41130338aee01a8b3a01b83662e1899608084ae818854a9448bf689f8a7a39b88d60444203033806a2ce8aee2e1806e0d9869a8189b42080859d1a6cb3a2bb8b8626583662e693fa9b386c2136869a42b8a7a471a3fd1cbe28616745370d98be61cb411326b80d101bc112150806d0fcc9a2672406f04483f2818806a0d980ce01b918a14d876241484be4d2839e008808e0eea57a29aca9a) (ReplayFast.packedGroup 1 0x1b806a130934a2c184d613780ca0d9a8e29da8aa237d843282b98565ed8d260cea4ea7409d3e0c1841d0ced856130934a13584de084889e))) (ReplayFast.packedGroup 0 0xcb0329f623eb992d05ec0ce0c1806a01b80ca3eb81790c1c0ce)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,18427031855117),(2,27952979976),(4,102055),(5,7825802240273542),(6,5316783586016496644),(7,7172055114212445188),(18,53815435),(23,14315832778760),(25,105667),(26,58805308),(27,58793020),(31,55399466),(32,62245575),(46,33604335274),(50,1201809726226329878470281),(51,61980732),(52,8671190866568359),(53,14311925773832),(58,9857475144854533),(63,33078489237),(65,14112633700895),(68,3970641080187719834),(70,52502665),(71,4439367835581750919),(78,17417479739040),(79,14389804357263),(80,8952238596718655),(86,37818953),(87,8177094318133820),(89,2002275000848751113),(94,17416138607164),(95,4258723830093339153),(98,4186248016835934220),(99,17488628711448),(100,2198898610675049374340),(101,17412108402321),(103,7444350964144305695),(107,16383070518923),(108,31998184587),(128,17349178398892),(131,7184288583798801),(133,108197),(142,28642218644),(144,21246061190),(145,3500503850672786564),(147,20075359784997),(148,12252775786643),(152,397288140450902393228292),(153,4258728101975980077),(155,7507624615810182),(158,88108),(164,6836922120737924),(165,25550480557),(168,37587527688),(171,960674628298933282824),(173,14595962014357),(181,23932512403),(182,13904193068171),(184,6838640511356036),(185,8882986581084332),(188,82068),(189,30254925989),(193,30110978108),(195,1016014860589587770385),(196,19662099985430),(197,19662509981198),(198,19662099983374),(199,10066995192540174),(203,15418840653967),(204,21516594318),(205,25543392918),(207,13078081645710),(213,3842321375579657),(221,3419217028459528),(222,17488628783180),(223,223),(224,8988057173327010),(225,571397925437635027226861060),(226,1173121465285885465),(227,43321900),(229,34288001707),(231,30646815364),(233,20142064946694),(234,28507678796),(235,2273762503968181766),(236,20217230544390),(238,60378758),(245,4584539104845336645),(250,4602589653152389794),(251,20486200251914),(252,4042487292416270912),(253,20492642702858),(254,3753197108367465481),(255,20492646372874),(256,3418185304658457),(258,1187596491973376590060698),(261,16105367230090),(266,61956266),(275,31721608356),(281,8314800881818126),(287,4330928774804703808),(288,34288778894),(289,16592175979178),(290,9776435061265),(291,61953188),(312,7895466451959825),(317,34154332200),(329,108180),(330,16315023723145),(332,59089055),(337,16588953962641),(340,4902736579635454472),(341,8988677403673762),(342,2784586084132881),(344,8495751513069221),(345,32529540754),(350,4511953607518947994),(358,21311373730854),(359,17487018139664),(361,10915891057019926),(366,3810949247288091113011),(369,8316592448919611),(371,4006951489216804523),(373,66682523),(374,25550480554),(375,529828845200978394488836),(376,17349579186192),(384,34291176167),(390,1718398549105181473808),(400,34274629279),(403,66437792),(410,1840217986332380678),(416,4186954599251907205),(417,11406619797654020),(418,22276404709925),(419,4403972907420982416),(421,2254834305346574851216),(422,4584539104844225093),(423,15696548434117),(424,14595962014340),(425,17339218969152),(426,15696547383940),(427,174873),(434,7323855018547755),(435,32805067460),(439,15833181032070),(445,17004903895688),(446,14818128023269896),(447,3981272690733585),(450,34013024916),(456,2310120247737568549035),(457,31328406153),(461,15489718126728),(462,15970888681608),(464,15970888682632),(465,4529722125584520842),(473,24202298038801),(474,27827707019),(475,59082385),(479,33885896744),(485,5984022775561750540),(486,2038869295147262478),(487,2093475991198667276),(495,31730014916),(498,4087720769235988),(502,11759152459977801),(503,2996110820121608),(504,129739),(505,16588959982124),(506,2337519724901302097551),(507,2273262788112292355734),(508,17476654252608),(509,16383207118022),(510,14321487285390),(511,16383207117966),(512,16383207115918),(513,16383071587470),(519,1750639056302920217),(535,17349582897342),(536,31998188233),(539,8388133056515217),(541,32400841417),(544,17349448422060),(548,8318657665536657),(549,11689812091492881),(569,11970670340647492),(570,11969020535539732),(571,11970670340647444),(572,32935873173),(573,34020383276),(574,4312419522789838983),(575,213),(576,14317309163537),(577,8600133716494996),(579,11547631627283976),(580,1126911498020117295633),(581,2254584679219609105),(582,2649399584530247728654),(583,31721605165),(584,30122518672),(585,558200063828146558086152),(594,66443412),(595,17555470246571),(596,29976774701),(605,4186670920545378345),(616,7895482424924736),(618,10068167183053329),(620,129701),(626,20562842248725),(644,8989291306385038),(645,66447061),(650,24202299093072),(659,24202299088921),(661,30256771280),(662,15491466895520),(663,60115500),(664,17349576016468),(665,8882986311865004),(668,215893),(670,17005177570466),(671,3665026476184084),(672,7011619336587609122),(693,221977),(694,128672),(696,8390129538359856),(700,66441957),(716,30659676804),(721,16937804194964),(726,6908253586880557),(727,7895482993009233),(729,213845),(734,34279887505),(738,8954164490829887),(740,22620525571080),(747,33885896867),(750,1425851497592925201),(753,8882981849825325),(756,61956260),(758,53578405),(759,1921456566119264700936),(760,2328332023962067573317),(780,17349582624940),(782,4258094783273662509),(785,34289602761),(786,5990697169869320),(787,2347067211861076795407),(788,17281662946454),(789,4331351125268684881),(791,66437840),(794,16592452820682),(800,34288289963),(809,8390129546748476),(819,15696548432516),(824,16317849117384),(825,1206402839224251176275106),(839,16523999661733),(843,8178677569393288),(844,4370912536454677),(845,17556413734078),(847,33215563924),(849,17212950832818),(854,3947874892925455),(855,66968766),(859,23380213668425),(860,8989431160199842),(867,66446053),(869,24997821983),(874,34291181297),(875,66965179),(895,32397673631),(896,1201699009486669683989658),(904,66450676),(908,34291958472),(909,66447596),(913,17418430809250),(917,13449173917031486),(920,1206402730291992617123490),(921,34291182830),(922,31730014875),(924,34290130110),(925,17557085609150),(938,3589081871039508782596),(939,8600685085300936),(940,7081983121665035268),(941,7154040715702963204),(942,203559),(943,581344236475347491755204740),(944,204595),(945,5388629661773728772),(946,17349582608037),(947,21043878585877),(948,1071787896534285455880),(949,1876493624525727752),(950,207625),(952,201485),(954,207629),(956,199439),(959,156431),(964,217873),(965,4566490689524040866),(966,66403985),(967,20079520532996),(968,28506688165),(971,4295742469980839944),(973,19662509981206),(975,63292049),(979,19731230259248),(980,221983),(982,61691436),(983,215833),(986,31854512684),(987,8988677133926061),(989,115360),(990,1750392832935080982),(993,217897),(994,16593392341680),(995,27836909713),(997,3419217036325384),(1000,34022744781),(1001,5480321169726905869),(1005,1948551218563944980),(1006,19251262140950),(1007,4548088093726511169),(1009,211767),(1010,215863),(1013,204605),(1014,1913118077396995599),(1015,213837),(1018,19662509981209),(1019,16317309628629),(1022,14523474933805),(1023,8460567284127789),(1024,207685),(1025,16040147130565),(1026,7588219999861902358),(1029,215881),(1030,59087561),(1031,1043829127421838504470),(1033,7516303143849202714),(1035,217933),(1036,32139993231),(1037,27295045803),(1040,19733113246222),(1042,3100489518952980),(1044,8988606929140898),(1045,8989433309529250),(1048,7444104811786046486),(1051,276136600307031751799606276),(1052,2273762504387906600),(1053,208745),(1054,11704364726317),(1055,20493049026603),(1059,14317315236494),(1060,2021525391094599174),(1061,34289608370),(1062,2356400013010136561314),(1064,16867739141282),(1065,8174891275718697),(1066,30646815369),(1068,8425382101751980),(1069,4367980190407951522),(1070,34022746337),(1071,59093137),(1072,20151465702444),(1073,7753915220167812),(1074,3501383942355362948),(1075,32400837777),(1076,8949621073924127),(1078,34291968225),(1079,674479280154202090513),(1081,4406249018893),(1082,34020909228),(1083,7085755747341444),(1084,32140284616),(1086,2995972831717384),(1087,2254834587440967422636),(1088,1163957006858768323521670),(1089,1016519721563463126084),(1090,7572182309449),(1091,6696735035914285),(1092,59093151),(1093,59091664),(1100,34288804035),(1105,37791760),(1108,17487014969940),(1110,8174478674655277),(1118,17557486934690),(1121,3418182885061137),(1122,4602589859456320674),(1123,28491950096),(1138,4402421487757451276),(1139,32139993764),(1143,32271074880),(1145,2001149307240846345),(1154,3100493278360084),(1155,1755436854615883403814),(1156,4330502427351751232),(1160,4547101271830858304),(1162,16593398635181),(1163,15419367800916),(1165,4257390679756397064),(1166,7659221030466258952),(1170,4042416641282449937),(1172,7473408101683332),(1173,64078549),(1174,32805062804),(1177,16791217694765),(1178,6697147352766988),(1184,16518879436884),(1185,8458294943588881),(1186,66976446),(1187,130813),(1188,850138490570293909512),(1189,29976777773),(1190,1159216193984630490751138),(1192,17418428455620),(1194,66447563),(1195,5438644695569),(1196,2338043234479824012450),(1199,1025200829231714276358),(1200,1025254872427242722310),(1203,8318034482592301),(1204,66422459),(1205,17476650041910),(1206,8495751791485104),(1210,8174203805136937),(1211,4042416646932701754),(1214,23666968620),(1215,2328621563735804318892),(1220,23667496100),(1232,63292109),(1234,46224548),(1247,8672155090931366),(1249,66974897),(1250,2254796055735095070780),(1260,8950252044583454),(1261,17488621134401),(1268,2346273874638128839688),(1269,4042484460955146825),(1270,19251259519505),(1272,28600344550989),(1276,17343510250008),(1277,63279811),(1280,4902735616621683214),(1282,2346560696264755838036),(1294,8954169729270337),(1298,9910788317720),(1299,1172794100384710537745),(1305,8312112098073105),(1306,7891211746816016),(1313,2328115853520171993630),(1318,8317831813843536),(1322,66447520),(1326,66445997),(1331,9856644067895313),(1332,59091604),(1333,30252831392),(1334,27556394129),(1335,26886869638),(1336,4421424078131896463),(1338,34020371106),(1339,33078489253),(1340,12116140036113),(1342,59095199),(1343,62971958),(1348,34291180239),(1356,23795670665),(1361,8458294955917905),(1362,8954180068761616),(1363,8248979201029794),(1369,8988607604163746),(1370,2069715347879191941648),(1374,32529540741),(1379,1533409364335669777),(1380,17349582638764),(1381,16240655489578),(1382,4256613390003505724),(1389,13765109621257),(1390,1533938089839831048),(1393,13763239489545),(1400,7473132517740568),(1401,31737077933),(1402,8954177921253392),(1407,4367980190405057186),(1408,14311925762056),(1409,8953348190953535),(1410,58820209),(1411,13763663172230),(1412,16240656597037),(1413,33076643478),(1414,2039046247668273689),(1415,66445868),(1417,66437777),(1418,33855389207),(1434,14595410405385),(1435,4042272049042042889),(1439,17278171192004),(1450,8954177916535320),(1457,3609433898500759561),(1460,66962115),(1461,34010913435),(1462,8601222872594440),(1463,6129301042529086020),(1464,1946769572873640204342340),(1465,1154455548531271038495),(1466,15969948371080),(1467,17479753040447),(1470,19732294282257),(1475,8952248679317567),(1501,4565961478006462090),(1502,4548083548443148830),(1505,66431636),(1506,16522790379536),(1508,66447547),(1509,1551520861901215186039304),(1510,41757841),(1511,31869739209),(1512,4439367835568378503),(1513,16521854556304),(1514,34022745778),(1515,5638856811778568),(1517,32407130789),(1521,8952248654918696),(1534,66974961),(1535,8598475693651980),(1545,17488628781128),(1552,20493313791503),(1553,34157463137),(1554,16524544678060),(1555,14521833117197),(1557,34157486304),(1558,2346454511205521854479),(1560,3027304756852862243336),(1561,586255627069774972827812922),(1562,8917757425976482),(1563,34289607369),(1564,19662508932634),(1565,19662106279450),(1566,16936173113990),(1568,16040145817797),(1569,2310120247737570400922),(1570,8213104414526106),(1571,34291966637),(1573,59088589),(1574,49108524),(1575,14312722932233),(1576,6677217972756),(1577,66407045),(1579,8918855859934362),(1580,16791219267629),(1581,14680278366460442),(1582,16662522611874),(1584,64082119),(1585,62496963),(1586,17209580414122),(1588,17411170972821),(1589,16386434642598),(1591,17488628787284),(1592,34157477928),(1595,8918307172866722),(1602,33885847064),(1606,33743280836),(1608,66942623),(1609,2996169749554024996),(1610,22183747209),(1612,15489719178436),(1613,66944187),(1649,129696),(1670,4602554606223202448),(1672,11548249968366105),(1689,8989364465283276),(1694,7327705597223432),(1695,32400839825),(1696,2290613477312314897),(1697,34015881360),(1713,4259572526912403501),(1714,17557084555426),(1715,22457688201),(1722,16248978067501),(1723,11760322838567438),(1727,16524545215688),(1729,114353),(1732,33885896758),(1733,8882979430761018),(1737,17349545853464),(1739,22860613667),(1740,8876372554690576),(1741,4548088091843265082),(1744,8988401048061090),(1746,2356255474714766036130),(1747,57780890),(1748,9432437393461764),(1749,15419368047128),(1750,17487018165824),(1752,4367518387595453572),(1758,52529829),(1760,4367838968524921506),(1761,34290130107),(1762,16314620021413),(1763,3027304756852055626248),(1764,28391767314958),(1766,14505386618921486),(1768,33603541663),(1769,17488628711990),(1770,17347406234136),(1771,32400839364),(1772,64082071),(1775,8954175493020736),(1777,4548086709539084353),(1782,16239850190893),(1783,4042272049052555840),(1785,4530145099213014178),(1789,66972859),(1794,12885122160547343),(1795,32258727981),(1798,8707133160381090),(1806,8989294401258658),(1809,8317827496835117),(1817,3417152627159572),(1821,128677),(1823,3416945931858452),(1824,1533514917451936273),(1825,5638855196684817),(1827,25543126158),(1829,6203878968185385),(1835,1755617073029946302505),(1840,66439877),(1844,129749),(1845,4295601049061874729),(1847,32808217284),(1852,1921998196476869644842),(1861,8495403621753480),(1862,30256767177),(1864,19251257945105),(1872,1792762621682010100868),(1883,2143575159334322085929),(1885,7444245411029359130),(1886,32405567689),(1901,32408705580),(1906,22859012653),(1914,1192254240421764630403226),(1923,16593398374576),(1934,8882984561190977),(1942,4548087259294902337),(1943,17557085577895),(1963,8988814572872866),(1981,4257390680574286350),(1998,4584532358488948255),(2005,59087505),(2011,3500504195612087428),(2015,4584540197085020702),(2022,4186670233081126953),(2023,23666966573),(2024,11704364718605),(2025,22962928652814),(2046,34011454125),(2051,3970394376047501961),(2054,33081643221),(2055,66443419),(2057,64072388),(2059,32257417265),(2067,3428939870628241453),(2070,4584533595447919120),(2072,62490254),(2073,6692529457093157),(2097,10314249611252740),(2098,4186670233060135433),(2099,8493823057792132),(2106,4512165541075584165),(2112,8988608282337442),(2116,521768674109606529341637291542),(2117,16243342474285),(2121,8988677405264034),(2122,4294759441364491396),(2123,82053),(2147,4582918005108277311),(2159,12791635780105),(2160,17471677669897),(2161,7755158359740555),(2164,33604335277),(2170,8953353303285836),(2202,4421872182921302540),(2205,19670830431770),(2206,16593115471465),(2207,4566173758381447842),(2208,4566173758384342178),(2209,12113722505233),(2210,19734307548168),(2211,3753903139802347568),(2213,14536653850295825),(2216,7586881547914192913),(2217,17411578092186),(2219,13752491844105),(2220,181077),(2221,13763239490057),(2223,16383207117454),(2224,7444104398663094806),(2225,59095200),(2226,59089056),(2227,30256763537),(2228,217929),(2230,19662099984910),(2231,211743),(2232,147217),(2233,115345),(2234,8385584908761133),(2235,11757019470249489),(2236,203557),(2237,7642507659797),(2238,51730597),(2239,199467),(2240,203589),(2241,2310120247737564354731),(2242,4330647013131848256),(2243,27432946341),(2244,5781240204777997),(2245,66437845),(2246,29712021170),(2247,8954167175708688),(2248,33604335282),(2250,576978741138354081641489),(2251,4337527182861),(2252,20974349078022),(2253,8954181570884779),(2254,2649308844859670951455),(2256,17417760774852),(2258,529606906612591493387268),(2261,204661),(2262,57750549),(2263,16524813650120),(2264,2069643289109526224905),(2265,66974910),(2266,8882984547049502),(2267,8882779749193841),(2268,32812420824),(2269,4042698398648797760),(2270,8389372021939914),(2271,28671613377097),(2272,31331034279),(2273,59095248),(2274,4331351331427148425),(2275,9432784883685892),(2276,18427031603725),(2277,59088529),(2278,66435259),(2279,211791),(2280,144145),(2281,16524813635749),(2282,8883330312688812),(2283,5480321169726905865),(2285,16455282543241),(2286,56986277),(2287,16593399685321),(2288,56512227336),(2289,34020377289),(2290,4566174034208326818),(2292,115359),(2293,2337736673185939686562),(2294,8918925657080994),(2296,15146256009355),(2297,9505357214520329),(2298,52500105),(2301,66970271),(2304,4602590272175834274),(2305,55918746),(2306,17557486929058),(2307,28104016521),(2309,33081647817),(2310,4186248695570784265),(2312,33078489205),(2313,66431689),(2314,3026854291336740506632),(2315,128660),(2317,3100283360254984),(2318,115408),(2319,8315282064963622),(2320,13763931607686),(2321,13081841052814),(2322,63292105),(2323,17488622436936),(2324,19662106279438),(2326,171807),(2327,8458639374360649),(2328,3876132708717076),(2329,6026877271229082641),(2331,3535613033972004872),(2333,16386971722300),(2334,32140000944),(2335,8670640303837831),(2336,66404506),(2337,19670831480345),(2338,66443451),(2339,8460705125734572),(2340,8989433856361634),(2341,8212343525023881),(2342,7448935515048132113),(2343,66404511),(2344,19662107340319),(2345,38401764895),(2346,7328118313329161),(2347,7984500744212),(2348,6677218756628),(2349,28507736741),(2350,2180469699157761759817),(2351,66974958),(2352,66976494),(2353,6836922119429764),(2354,1792762621682012202116),(2355,8310941582369289),(2356,7473339381654148),(2357,22967089928777),(2358,25550480544),(2360,22621751128144),(2361,33618519730),(2363,66937511),(2364,15902035250318),(2365,16864779538629),(2366,19364909700),(2367,1071499419523797518348),(2368,16313948932740),(2369,4602202692574348450),(2370,10915891057026070),(2371,1750639122602799633),(2374,17349579216972),(2375,1010195468700350587862790668),(2376,64835215),(2378,66976500),(2379,129723),(2383,17555867409094),(2384,47270111824),(2385,4902736167321215502),(2386,66970299),(2387,34290131646),(2391,30255718603),(2392,31327601289),(2396,3500820990655270020),(2401,16593130184815),(2403,8495405637407368),(2405,1811208445866451172360),(2406,927338724283623000257041),(2407,738988346639628114956),(2408,20486200251919),(2409,23376050819604),(2410,19253279076884),(2411,7754814358917828),(2412,30117245525),(2413,23380216818196),(2414,8213862748890262),(2415,3419216088935441),(2416,8495820101751472),(2417,15696548432533),(2418,23666968621),(2420,24202297252425),(2421,150285),(2427,29569924756),(2429,970293083384113794052),(2431,8847524773337796),(2435,57753759),(2436,8388202041261710),(2438,29712021162),(2439,2338025255404732766882),(2440,57767584),(2441,57767572),(2442,32805857988),(2443,8988400770710690),(2447,7330466055092269),(2448,5992634740136460),(2449,30255718093),(2450,4602555018950068428),(2452,66976492),(2454,37820041),(2455,14316511207469),(2457,26882675334),(2458,8174890991516205),(2459,15966583967789),(2460,8174891812573229),(2462,16524537583269),(2463,59093200),(2464,53818516),(2465,33079806680),(2466,66431684),(2467,26883205769),(2469,7473131847715392),(2472,14389802781321),(2474,29161229444),(2479,32941099674),(2485,20217226874383),(2486,8882986311865036),(2487,129786),(2488,20218434833935),(2489,6489096157701104168),(2491,4367733418503521393),(2494,4582212389222514231),(2501,12803062398519),(2502,4581220827435651102),(2503,57756314),(2504,8941237028278303),(2509,31317904009),(2510,17415879103675),(2513,8952244912554014),(2514,7472843820673088),(2518,2346092744527199895056),(2519,19662107328025),(2520,16378902418055),(2521,1443723641817145870),(2522,61165190),(2528,34020367043),(2529,34291943071),(2530,31719971365),(2531,66447515),(2533,1750639120719555601),(2534,53821594),(2536,129772),(2537,59091652),(2539,1921997983236976035849),(2541,34289608379),(2543,66418336),(2544,21246061199),(2545,17551438220433),(2546,2327141174671534258206),(2548,7516303142908367898),(2549,34291182833),(2550,34291969265),(2552,4402421487757457456),(2554,66942637),(2557,1921998405724320063501),(2558,1172794100178552107537),(2559,9892312562014216),(2561,10103418794548232),(2562,14595962014368),(2563,8876374043689521),(2567,2217904611242115932302),(2568,13766347526788),(2569,16315023723157),(2570,8671741968487078),(2574,34291964124),(2575,17349582638796),(2576,8882986310277291),(2578,46226083),(2579,16311525660298),(2580,8315621627681297),(2581,16524537583779),(2582,17488635873978),(2583,66404491),(2585,17414535352517),(2587,57775764),(2590,30256766665),(2591,5174431337616544794),(2593,4902630614198654984),(2594,59078289),(2596,16589365548174),(2597,7331833062660668),(2598,5984022706571452940),(2599,66418324),(2600,16315023724741),(2603,29712021165),(2604,8495682661212305),(2605,1750639125022396953),(2606,34288812751),(2607,29577003156),(2608,20075359783428),(2609,2328115997146575047184),(2610,1984404021099373064),(2611,57775776),(2613,31729223840),(2616,60378767),(2617,66968763),(2618,5911824375046506504),(2619,49903267),(2620,57750661),(2621,20218437193225),(2622,19662508932622),(2624,65631907),(2625,16315023723140),(2626,8458432382542400),(2631,8988604112669841),(2632,8882982122209870),(2633,109243),(2634,14538715573272081),(2636,31729223835),(2637,10254796761680),(2639,4582913873753178129),(2640,23380216818244),(2641,16383207119502),(2643,16247378249876),(2644,8458012549489216),(2645,7257889295340096),(2647,3718009644050841617),(2648,3718012876016095296),(2649,4902735617156455436),(2650,17413587686564),(2651,130747),(2652,16589363972232),(2653,9857677008317457),(2656,53835412),(2659,3609428950698435081),(2660,66446029),(2661,66447508),(2662,16937801068745),(2663,14320532496392),(2664,30107057169),(2669,8951011707747871),(2670,8989294796833954),(2671,17486984806454),(2674,8459669328920593),(2675,7442766772962079761),(2676,28671616526916),(2677,34291966671),(2679,17273598334602),(2681,2002345645007969798),(2683,6203455488139791),(2685,4042487003575779345),(2690,16040144767620),(2691,34289602785),(2692,66437819),(2693,66427565),(2694,17205014642330),(2697,8988608281543842),(2698,32405567695),(2700,9914027673673),(2709,66437791),(2710,9857678891561489)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31564,get4 s31564 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31564 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc1fa21a805619d804e1cd935207e93f64e48032010810e0198ab62ae8a9219b876650895128498dfa8188d5e4c1832e17c9c8519bc1fa4fd804e1cd939201593ba20f867603c8032010810e19b8a92506922e4b4867e75794ba0e7910609e47671cd804e3a093511cdc1fa1988065015c04e07e80661989199013c04e382984601389f207e86762ad8aba2a49132849880a8188d5e05a860e29390828b7a2da3a68879013c1fa019873601391bea7591b1013c1fa1cd88d219d897a00c8ab60158aba0138a920108b2a51093c284987668188d5e420816a183a2de8b68d969f24b2b07e87362348a4a4fd806619b8032015804e010a68aa75940a4ea93ca62882566a148d3019866e19c92a294f94411cdce8e1cd81fa21ecd96486473719d897a07e8e8e45a936a9e093321d990828b7a4864b492e119dc1fa01991d619891ee19d91fea7591c519dd1d601981fa6d58663283aa2907ec1fa47591f64fc81fa47591f64a38e8a48141fb01580424388a0e49290e2264911207e866e01990e24528736198916a4ca937a03c8856002886619d8e7a4da4677486866e01987364ca937a9a292d29a592e218c93d1198c1fa438914a1988e8a46f466319b80661cd93b21988e8a4ea46630a0806628f86762348e8a7488f268b78fea4c8a73a4ed41fb19b8066438914a1cd8b2a10686624d6912e469939a03c927690e851620288664ef96d250c91ea19f97ae43e9d0a1be8346097825a21e8f463c3924273ba48607f81fa04983ee05c8ec5492cda28b196160d1829947ace824a0514b00c804204250e3582978a504914a21188524ef90e24e6514b58294124d6914a3a69281452d60a504935a95090828b791ea50a92d24c38fea490a78645251eb58294123a69359438c06619b8676288a5ad2cacaae2a490e230a8c2e2ca928e6d68aae2a490e230a8c2e2ca92d209e8ab62ae8aa201a85ee61951c73a39205452ce8e50c50e300c8a920e790e1441c04e33e8d0e43850f71968069438c27a123887a2474b2b019866e19d993121ac06621a8c7a63147db8e787d9041c2d2041a79919ae0fa75683d288e40b3a9680b22ca8669209c83220999b5437cca232ba231396e10a0f09d7d335ccbe335a2652f7e0ca75b8bde58043f339683f142bc43e7b4509f4279d9211a9ee1427c4621179da941ed07a118845e778507b770846a7e450731089db22389e2d41bc45210e9f5a238a11941addce77484467704dff37f873d419dfa2990907921ec4a2127a06105ec17a532486f26da8cd064c192019887a631475b1d6886d373cdce551955255a959d418c9ce270a5ba8f6503f8f6a61d373d286373501fa01a2d93fdc0eea674dcf3739a4e20f9a893f0c1766bb4faf097825a3ad4fab03ba7fea964c139a08c1239a4fa328da33a9d746af1ab94cd3bec8563be4f9f2fda27e29ea9993e0cb829704f3b0a0881a8a58bba3c9890a0ac4f173869d89124c7fa12449071608905124cb5e25d43930e484913c0c03a5834efb147a5450e4c3925798abd3bbe5d28ac8d6d3b4c0f66184e6f03d9b8d29fe46289e8a7d396e956a58406f216806d389c82e6784dff087873137dcb82a2c4d2339f99111a9c6a64dc4c57292a1ea3a199d529dc9f63b441f720581f5137c81a29d443713784352c7cd223e846972c786950e2c5ee0e249af20389ad2d7cb5e3154dcf071924936dc0626d44d972ae8dfd359cde65ea4d5315b82f1350c97e4074d239e08f151a5cc9e41c468f1a5868d06fc1be019a4c533ee5caa13891d33ac67e2a64cd320d8f7932ec8365494cab0a08f79325e3362784b432d08d2513fc5422278d223498b6a42d438b18584fe0e24c8b55680fa5314c277daa1aa238a1c9303c96a9d24bd72389fb12e4ca6267b4b6f03e884e2d597952d8d0164388ce9267cd86806479b214884666941f7144814e05d874e07d879a3c1899ea7346bb35486b92d2c6160e249af19f89f626b4ae76e490212b0c74e1ad880e41890221e44a9b03e8a6911dc96e11d4a7705da2963c1814ea59491355289128c74a6b25f8b92a3a49af1ad910526ae2a23c3895b03ca885246c97e03c883e90a46bf66f8e7a66e46bb1ae86be41b49135528e8a3a595b1217ce965ad47870a0861e43746135bb86111dae92a394a2951d8d75a39e975d1cbd90a599471326aa2e215446c31018769154c83215446932128856669465727f82c2244463f7eb9dd60789c89186d6c29c897bd184c4ee9be9911179c436550454b5cc8636643431f0b0891a0c7443710d948913bcd9613b453718c95c113be7165bc44df1898619136c62218996fd05fc84a2f2817d11dc9f64a4443718c950510cc1de07a9c11107c1e676643070c19c690cedc1e70f8436708430771383c6712417b8709809033c0ce76b81e67cf40cf07681ca7aa40cb0329e320769d95032c1ca0799ef101bc84254a406b01a806e12a806a01b84c24d2806a01b830613584de033817a21780ca948a54d) (ReplayFast.packedGroup 6 0x3714fe31ef87ba2c1875e3084f4f2c1839e76d42d7160856a0b54e433fb8c2930dcc362838e4130dcc36390ce4202c4c373d394fa5724c2f5978f4e5728c2e5ac8c365ab85f2648963d3d3cc365978f4e6c980b13d3cf4e8b9946d3d3cc365ab8c2e5ac965ea5b963e17c861653fa4a68b78fe2197965e14595ed390cc366c9965d30dcc2e4a396b130bd90a94b8e4a6428a2630b95ca59791f258f8e8e02c868e26489825a594fe0a3a4a63d08d7e2d98e3a38d95ee1458f4e17b9306a65827a5a08256969967130bd65e3a380b20d1965e3a0864e5ab4a173678da64528c36390427b2858279106c41a30b5073106907141ec41a41e42e710682e52aec41a2ae4cfb1068cf90a5c29609e4c133048279080c41a080532310695911c8c41a1c850eb10690e942ac41a42a413b10681393dbcf6e09e50b310690b11d1c41a1d1522b48a8279121c48609e526f49b8279492d24a09e53131069de94c3dba209e5307a8582790fac3ea09e530310698494bfc41a8c14a671068a654bcc41a4bf52e3106a02d4b2c41aa135207481827947bc41a92348831068881446d1ee09e5107623827943fc41aa774547151827940fc41a8ea5037a2b8279408c41aa154d7335c82793f2c41a9cd4f9f6d88279362c41a8be4d7b1069035359e2a609e4c3744182792fecbfa09e4bf72fd827911ec47a09e446f11b827911cc47209e440710182790e7c41a0e74bef2fb827914fc53e09e453b14e827930cc41a30c4c2b1068c35105c41a1054c1f3078279306cc1a09e4c073018279308c41a30a4a333088279285cde638a9311260d11628089825e18d7a9a28a1628c90ba38d809a37a87aa9408f9e43f4a7340f827928cdcc23629cdd1a3c0b21a3a2e68f4949d1a3c68e8b995ad1a3e2e654e89121a3a7a2308827aa84946e546838a530468f193a43a54e862651b830a55b868e560887255586c2463a86619faa1219294c290380fa75146c335ea68a7308ead1a3d56e90e89924678a0e1f3874e22e86c24638d7a1a38a1642e8e363e78dea43f46c3189946e23289f6188aa1254646233758fa10e4c39209e429f203867e27d88ca11d8796408902a8b08a720a7a5a5168e01e89aa78d153d6ae03c9a5909dc3de85440b315380b26b782764b2827a503a65246f83e9153c0b26b7a52a09ddada67f81b602c9ade4b2827a9fa998d06dc5f201a40b339298565a899fe4bc998e02c976e3fa88fe6b089723d18f5e35f94fe96a8256a6540b339293064c0959e0b196a228c92ca09e99fe503a8f206d82761f386c253f92821888d9a0a1863a66392e2153911a3d78fca74885a6693a4266b088ca25c80b2402454f3758d9a3958c3e7fe8d7e4aaa81d09dd2ca09e96a267f940e6aa930e09582766b088ca25c94fe96a862236682863c98fc68b085a23a09a4e1539ada35fa7a235989964c4cc1a3e7530f0b1830106dc2c6a3c940e06f81b609a90c54c1ca2661553033928f1a61552f367f8e8294b9ad94b8ce4a61552d3188a5094b2d9fe4b29ada17e80694b2e52e67f998e17b80693d3c6163d38f354aee96a09e52b319c86110d5e0d274aa1d687783568784c2f8f18c2d115ddce1159de1418d062114842270852a751595da03d963541ce84e5dd5063709843a7384c274188c2611484567a79eb62389dbd41bd8b241ba7e25ff84267d788e284d4c27309846a4724c2f4068c2d41bd06e41c91c9418e7e25ff845a7dea1f6238a21d00cc032418503f00c903d3e7c0323e7439300c839113fc03213f456300c8561339c0323394e6300c8e614a8c0328f5518b00c91894a7c03283a529b00c9b494a4c03298b474700c87454a1c0327db528300c9d4149dc0326d0526f00c9c19492c0326e043eb00c83e9490c0324ac50b700c90b548bc03261a4a7b00c8a79415c032415521b00ca4c9432c032432505300c9051481c03257f51ff00ca3c90e0c0320e051f700c92990a4c0320a451ef00c98ed47ac032a8951df00c9565065c03206551d700c954d471c032a6e51bf00ca491426c03242651b300ca40935cc03235c51a700c9be5091c03209142e300c82e1466c032900516b00ca505452c0328f64e4700c8e45428c032428426f00c826d155c032155513300c9c39431c032431512f00ca281441c03289f4abf00c8abd016c03201650e3438a0aa10ba169438c46210fa03d2abdc462ab846211a9dfd41eca862a2841600d83b9247c48e128891d3b1c6e22e14d97a4299b2677882267f4b2ba54a9ca54d4abb00c959230a8ab22e69b412ade0461179e3d2abe0a21179ea52a8d07a6f64a938489e36114a13d234cdfaa40487b5b5827921acd0e123476f0da8362a1293111d9cdeea4047370a0a28a8b64677874827919cca0e0d1a5ed19be7ea09e41fb26ea5fd019c0320daa571015c45e80f404f20da4b9010ca0aa1e40332ab8ab62ae8aa22a4804200c804e9bb94123a38e9a50c928e50a404f00c804247740331db8031010c67201990ce)) (q (ReplayFast.packedGroup 6 0x236c49e23645174a7851614799f14a7d7de148982148ec07e48e9b221089b1948ec43a1099bc148cc5829a051ff01f984e10b9b09478d1fe80c845e47851db4768ff9489c4c6429521f90b8a26a27830227492fd2a4ca9210e842686051ff443843a478502f78d902e79c51e34439e2a10b9df5190c6424b2813212051db6c684466c251cb85f845e81551c31119df91b2e13a1b2a17d2ade2ea2ad843a10b9e0945fdcb210b9cf545cc5f654151378249e8e117a1e1332ccca32c9135456c6f21ba9e9910fdcda731843e72f46d77fb846a77541bb1b581ba1fe4947251839d455df8e777845e7f64f8b91f8109251c0960bc493f43f89e1236c94624f88da51b4c3b3e28c39099c266455843e118a039455e16610ba0a144fdc9a10f9cb542bd0ae7bd50e32c180960e74057456805610e90e144ddeb2886845e82c50e310b9e01427d0e26b1486b21a9349410cba62c18c2940bc42279540570159e35119d09e119450314091c9404c43e8024ff7111a0313e2cf8a10f842e8244f8b80c84628554f0b99b850235d9dee0f79c2535dc45e7b581ca7274b4335d8bba2da8c6e2d08d4135dcd6235d94e662e9e0d3b4d8ba3464bbb38e8bba38d4ecf02d94293b0c3429834e633c1a51e3c24c730b194d91fdd5122758c728408e621fd4e6f54489d631c8886a47a102398c0821e54da722a8f891d7c75e2af429f25f829d350cda64df4d3b0718ff52b9c85639b48232088ed12b0c2863ee4a2f021a8c10dbc36e34e8abd26aca2e2b0490b2a3929d1f7c81a8ca431f18c831d1e5ce624a446c32088d411ade8a292d8bd1168c81a19f87de07881d62b98795043d05a48e905a40b904e8e7867e27da89a0729fa500bd0428b6401f16886b60a08e822839d7a3cf9342198801e00b9572561955a23fa8c62a694c500bc01e2648f3e4d0802e45c8e4500bd3423cf8a0e75e85a21ad8662264801e1b0918e00b88ca18989f61d3862294b9156391402f45f8e45007ca0e26486621ad85a21898e8275e9342007802e1b083aa04393ae391410f25c81761cd80f203b97f100bda264ab9a71007c66216886b61898e8224289aa25f80f21cd817205b802e4f993ee03c897e0a088fe6a8810e64782b256e8f263ca825e0968fc62d9801e4b48d6e3b08ecd043dc82606402f03c86622839d7a3cf93421b0a866530803e00b87664bd93ce043961e17ba46d403c99242e8e368dc8bbb37991fd26ac9921988a0e75e9a3a4e08e45242ca0e8e1880a16886b60a08626513a7fa8a584de2428f26a5d961e3a08a0e75e98051adc5a21898e822839d7a3cf934226a94725a19676198968e1ad962a2ee49ab587866216886263cf934253091da44d84de47845a33a0a3d216895ce47094c1168c9aa73489aa168a3d248c94c126ac5a23a0a3d223f9765168d21e25f8e822839d7a3cfa3d24d088de16894a25d4948603c883e27d86625d6874e1f78476a3a814e403901214fa39e3f7811a93587927428c3e2ef988234645a34878a0e3cfa3d2587913e142922620f867e05385a28d689a9489d34248994c1487ce822839d7a8f4974248794c1539d1fe4528e3d1f7c7de073847544fd13e530c99239154bf481853e0e454bb26e98c951fc3c673254135049d0951bc0da01647e71f98f22151544308681192d0cb3a2d054331b986f273b842e72a540b5f496c215697d94f4c5fa56c4f4f36287be1ee8f4e276a8f13c5e2b65714f035b68e163c5485b02d8065077c85a0779d8e07a9ebd077c1dea7b44338af8f0284a441f03d9a7907bc1ee002841e10c9c550fec87e31e940a4f441ef0fe81ed50ae4420c0542709c826a01654235f4883e5f5541b111a099504c44672a540f111a09541ad40e41a84528c4540f41a9faa1179f81502cc7a21f8a0e502a8f2276a379502c1ba0da93fa28390c54fec26a09c8065238dfea7d288e27fc53f783da0920f09d514fcc56616453e34b28f694f4c8021ff893295743ff2e5812a0ff401b02a801aa3d53cb0b885e910cd89e10c53c37f59dda1179f894efc5523c1a2de8e7a4654eece925cc53b7a5b98554ece16678c878e856520f0f3920d177c6e601e8ace1e085dd4ead18e549867e54a5333999a68e5e844e313895e9348d90e3489905107c1de0749c250fec1da4cc41ef0fe81ee10753a320e99b11fbca3e1fb539b1eb98854e4c21e0d3537b42998e1423c08a833a665389dc9a80fa0361bb982532ec2120d3486326588b1216dfb677681ce7b148336f7884632e406f20a806e2ca482b20a953621280b120ac846210953901bc83220a886201b99cd20ac82a389953920cc0b2672886220a41a3068908d20ac82a677883254d482b216882a54b536b3a580b14a8cbe64a853632e98c2926be4d626b903a384a37d3edc96a62d93e129fc74e3ed8bbe29f535b094805947be68647b535337b80b94ccd89e0fe81ca794532b2ec84154a0cb0630842df10582de4a04fe32268a063f851f32c182e53fbca7a) (ReplayFast.packedGroup 6 0x14f90aa0e78946025806a14f8ef290b97fa1508e723d3856a0d39a8637e82c6a8685ee3f9814e65c4fe781695a13d3c53e3bca42e1508f4d39cc53e3bca42e1508e723d3c5fa17d8f2f15a834e0b1aa1a58c98e6541994e46199413bccd8a28883023d38d0ea4c4e7390b853e36285420d389226a182c62888dfa17b856a161aa1a59098f2664951e03b91867059c367108d3270a4dfb6749a0254f990e461966121dc49e123485380583d2729420f15097e252c882e214820e5f688765f44daf4d08069338c61284546d71b59fcd335d136335846a1189df5335e06681a4c9735e8c95320ca222484c53288a94d2f3d42252c4b4b92290710fcc3f22b24ae3009839d2b2c11a3c580092b1c14e2119dfd2a9c85220b88466099bbe21d8379290c14e2f39e051f1e9f61bfc852a57420f08397e1110c87e550443f0749eb90ced0a614f8cf6128909e0ce83de0f1843d0cec51a1bf83d272684420ce46ff8028442779439731d8396123465f64983de0f19cc5146e02282a83d272d42af2b38aca2b1a24d014c0520ab858a90b9385014c0521468bd1180cae23378cd5156c7c64a94053014851a4be8992368a6860ab8c823bca4bd146c5860ab448b26a82820a19481014c992368a6860ab805235f8ab90e0d1da3fe84521179b690abe2e60e08aa6a83865e0e08aa6a83805236b89ba397860e2648a562028dfa27789ce18083822a9aa0e2d490da0148a4219186fe6998ce2991a68296e8256090827e031848a651963254182ae64f448b046855a122951a14694ad122c65a12246ff04686fe2d287c63c0999aa038f2d2d2c11a3c58c51180c3822a9aa0e180865f014a36692f90f28e984ce113460326489ba295880a8b189de27385aa0e08aa6a838b5243680522908dae1838e7269987aa338a646737a5ba09f832a9a0825609080c61808f162d2904a19789aa14795dd197d00e5f694b20ab97d1180c60e2648a562028aa60468382a838b5243680523688fe6180a286196865d3f9cc36512905939cc382393dc762f44daf35790f28e98bd1314cf0265547c75b1a1bea6346ff59092a63c043832648052a83938626e8a562a989d60e08af62be8da29a187c622e8c9239c86df126848d180d0da1bf4383a8384fa2a98b5243686de0148da226483822e1860e12c860236b8b3619189ba2778c522848a5609f880a22e88fe9a08256412855a416865e1bfd18e25c82aa3c9a2de3cd8e4e528465f1bf91267488f263d7a2de3f98f3619785f25d651275fd973a7209a2d1bfc2ae1bf82a23c9a49a5cf8e965d046ff56d80ee1bf98050abc0f20ab505b26a8c364498e9659d905a5a351273a595cd416d3be3a580f657c455b15689aa30d963656f963a4a993bd156c55a546950a52b86c2543455b416855a5c296be1b09711416d97e3a59979156c55a8a581765f08f06500504b4129706651950658c92ae64f504b3c58b4a412945a40394b1412d04a4039409412d64a57093be594500f0a88f268b7a75e5c686c25c84b4b54e972e30d97e656399f12a9ea0e1b791c64e18052a838b7e2dc86de0e092761338992436901a69984291b7c05226483620da86de4068b4a2a94e3303b87112d2cd7e43646df8f48e320da836201489921b7a6462a9da6612346ff17c8b491b7c99242f8e3201486de2a98e964fa91aa49191fa1bf939d2a9d1624ce921647492ae4c946df30d919e48f93de4ab9395014cda2264a8ba283911290e9d7a403803e2a980521b7876e340a4be0a68c51403e43a36891de9f5aa0e3bcc58a90b4ea7659a1be5474e4f1918e96520949e283a8ba4d09d7a5259492451948e26a828619f8a9a51e49af21f95b126ad45a26a947251a887e51da96e515945a264911251182c226a947237488fe463945261c8f4226b8c36a2e934251898b651749af5169b3226ac87e4a3947521fce4a0a3859e0f38e8e3a095a201aa52e54584d717b961d0f3d162392828e57a859e35f8d8e53a8e364aa94b23028be654a8a7a90588320468f164eaa86675788b63418d0e33c8dc67589d0a75a89320f38e522019cce1359d450a3ce4a292828e244868e3a29162260918e35faa1242e94f6541862e51689728f4948a0b0904a095a42d0a3c8fe90e918e0078ea654f934254a887e228952e54993aa26b8e4e26a828e8f494893abc9fe5b849ab25b88ca27fa2c226a904e5b7428f0a394f53a9c01e4d0952a45791623268a4a4158e0a317a3c640394ea3a9880a21f9526352918e4ea9122449952e25b8d6e93f88ca3bc904e416a39e8b49fa6935a8ea029812239380623ac81820a2a2c1364cd923ab510b2ec8d19415d13a45990563a691ad415d166450918244e912a4538e9e468a4c245e905630f9176442916d453d14e4595143459913a453914246ba9d63a791a1453d1ba3a39139450ce9a44ed16645091ae44e91a24a38e8a46e514344e91a23a5916544ed19628386664d0866275ea3d245d913a460916e45082822a6914d))) (q (q (ReplayFast.packedGroup 6 0x1d08f162b29cfe71487d20f3429f150853e046829e02f8996343868204243070dc80560f19e1108ec372150853e0da84a2127849608e8d0a3438ba629e82aa3c5811a2b2830673587d20f3a946a2487e230a43cf1f1952d0aac996197423b125849a128853e11784620dc85429e8823a6ba83c6787423b3578b8236e8f160469d863c08b8a4fd420f09d81fa5ec926208383ce5fa854252c97e214f95de27c897a0a18a4e96f8376421908a5f480de3f78b663d789962e0a58e0aa97da09588965f5888e08e873a1d097de19e8956908a9410f3c54235fa7a22f98d0e29ea4162b2427707e8276138806909dc01614f8276343a78a09d8d0e07e80160dc853e0cec49a01a8652335427700583726c1853e0f38462122833a09d8d161d7849a12586524fd475f118842e0dc92ce73ea3820f0a0bd09dc53e10b8d0a1d786521d984a609d9ce91d9c76682e83c273d47670f783c672f475f12684961948697137a0f20f09d4d137c3de51f448b14f846210b854204689962e0848a33d84de0da84962e98a7a197cdc6a0a90a1137c45e10b837201586520f19e2a1299e11122cd1612884b6194a15510ec46210e849639683de0f19cd910ec46210b837242783de73e43cf07e80690a7c4969e241fb005853e0a781fa17e83ce90e8372150853e3438d12228811a4ba849648d83de42743cf14f81fa17e805215084fa90e88a28f4801e5b294ca60297ba1e195f50a7c54214f829e00583560dc854214f83ce9e284a2125843a04688a28ef443b1979aea344a4390f3c992150853e10b84629128f160469cfa99f8496344814373683c675f4017150853e05093420f38016122a44a10e8d8a42a82f63c585860d58f0254f99d2053922270d443b14f8542137a44a0f393421a5846a10e8f160469cb64d89c991a5c5429128f160469c1d137c3ce2649342137953e674966205380ee1d78696228a67d1d7d0aa70b44df137a44a1a5cf160469ca1137cd8a42a84de3c585860d58f01137c8a2a5c448b0058142150853e07e85fa00780524d088fe90e86628f48d0e22884de46389aa562848a5578cea55d44df5199a2a5a297564ab9a7507ec3ce0149342150853e0079a9e56c993a198a3d26af978218784dd005c142150853e07e80150f3cc5e343a7a10a7c0524d097b252c97ee5f58d9a05393425f588fe90e866257797de22897da0a797d107ec1fa0d5cd0e90e41fb01493429e881fa00783ce5fa97d63858e1a0539eb61619e0507ed7ee17e983d005c14214f801690e8d0e3408d1281e848e81fa0761a5849a394a069005c9920149b06362821642a839e008802a025a43a3438d12283a3d2989864a184829a0058355050c53e150814207e806a138875e35fa9924aaa7a22f98e4648b8d0e2658c6a0fc475f14f97ea17d875e5ef44e314f85ee17e84e25f2875fa5b98e1138cd7e4a397925f141fb498806a17b85fa497876649e4143150853e23f894601a814209c81fa3428d0e138803e0d9836a2ac810a2f787b61aa875e30a8a2214f894e59f97f91d7e52ea6492ee17b88324cb44e307e8d0e33d8d0a050826a09c894601a88fe6c1854214f84e21d787b61aa8a422a9858a253a52e289a9922ee8e3a49083f235085ee19484a61569ca52a9e4ee4a64a4323f82721ed86aa39180fe368894f389843a9979c1e45698251edc9961d0895603f475f996811a042899643b8732a098bea47f8e71138cd0e33d8d0a150849e2e9894e84a8a7a099811a0bbc99603f42671258c8a2f79cd61948e52681a93e55041fb050894601a85420bb8cfe3448b8204682660da81f9099e7a2150853e44f8b3209941fb050856e1628272251806a0bb8b8223faa0a2da8d121388a2207e87b6939875d138c94601a81420bb8cfe47a85422e0811a344a7a2150853e2a88aae123834e2b1837a126849e984865213842ef0bb8f4e0ce8d150bbe7a209c9b06150853e046810a265803e162986e37189423678a7a2a8848e0bb82ea1048c95050c946290833a01a8f4e23f85426a18fe6183865235795ea2cc800a72e8aa6050433b12b8cfe0ce4fe73d3854214f8ac63428cf632291e212984b27358fe6726843a7074fe72f780566cb83d27d4a00a7b381da029812a702905646389aa3eb90d5322c49a12588512b1cf4e15082660da84a2126849e2b1a1028229ca67b78b8260981da30ec0fa26a4267150853e099913e30e84b212d90ae34581da2e089aa3c585fa3224f4f150853e3438d02344a7a22b1909e44f83d22cc8c3a12990121464b331838652357818e03b95e92b1c36a1268496414851a735885238686522e24853214a08d290cac6150894601a853e2cc8542046853e343888e90b9a8612397fa0de849a335865237e8a4257a4b332489a862aba65e28893612b1c5420468b82265894601a853e2028b321cc9bae0bca42e2489a86255834e5fe89be2888dc615caa1a0de84e217b85fa3f98ac66644b3315080922cc892139cca7a91f4947) (ReplayFast.packedGroup 6 0x2d2462b2e98c2117cc20230a91323168e65175e7ae58045cf2f7821a7e6454b02098550efc3be82340ff4718c45020c0828d989de26ea71e15240838d98df227789ba4a280523689936357806a1738bae179808208e854217c82fe0c0825618a8e9e5a9a8f209a80fe24e89661758ec2482977118acda2357a36637c80524a285ce2eb85e627789ba0bf8302095806a0209936150823a02c8c2ea3c826a03f9c6624ea36a3b085d5150db166cd40838d989de26ea71e357a36637c80524a285421738bae17989de26e8da202082fe0c0a8f209a80fe24e853a175d21a0d34083357a36637c80524a285ce2eb85e627789d626e83024d284d2175880a020865e36545d78d989de26e830209580524a285ce01a99361758ec223f862a3858e1e19ea4ae298467b596972a67b82821f2462b68099565cc966267d82c20a08f7a18a990d175cd5e150934a8d989de26e830237c80524a285ce2eb85e61759a1a307916a230865f1628c45175cd5e8d98df2014928a1738bae17984c617545e72bb91a5020c7fa0209169175c0524a285ce25d877d173cda29534543368a54e8d98d5e2ea928a014928215045673199205152cd5e12384a22f4454335788828d98baa40f8c4626e8c3227789d69e692f2903877e150822610e4543489934914fcd7a24f44e3173893d137e1868848cb6886446b2a4902d115c4567f79fbe1149de1115c4de11a8455137dfaa1169dd1122d66e03ba3610efe0f20efa199120c8424e844679c696bd0b1e6260c082c658142930a49219118cca232ba0a910fc0123b4443b0049c0d10dcc9a94b9855107ce3609e8e390ffc28653343fb2e78e050fcd1e244343d36ff9c063279c010e5c51214384410d5c59234f85650cec69621443377a49e8a3279e8d0ccd1ca794432720999e221599a90c1c06a54d830654a94f6110916223f918e26a82860c98332549986e35a8d8290ba12692f433326a94f610094b10c9c9aa27c825638587c90c1c3060d3a3f611043071108da29e689de9f5428f283a62505ecf16007813b05e81fa55780ee59e401304e89ba5fe801104ec28e150892216081390a3c052004427710da75a179420f37b90fd07ec17a8708c3904ec13a28381fa126827695389360838a5509dc13a07e83fa125849e1268a0e150a3d24d0853e8e1a2c675e880a3438d129038cd6119828e0c18f1609d814e7079c2e1189c3d0c1ca0e8f4934200786520c192ea05398110a3c28e11094ca19492e90c1c30675e985a046a1c270b865270c43071198d0e769427767081765c74267669881a66a41fb04e8356123413b14f854207e83d207e813a150853e32684a2126849e12582663428d0e0c1834e01a93c245582761f186e20c99d8e7718d5a7704327117843d09dc54221f8d5e550426707e85420ff853d07ee3f6004413b14f827604e8482004413b14f826609d8d0e33d85420c1834e01a93c24198ba604e81fa95280110c1c7fe0d3886d09dc49e01a823a12c91e1099c53e0ce848d08ec65201a420f3438395004c0128f48239004c06a09d8012150853e0838d0e300979e04682660de982610795ea21f93d1099c5421388bce2b2420f0c1820e0048b7608e8d820998b150c1c0122a58a8a2a1893a2578b760b5d0a23714267099863a21da445099c23a0048a8e2a2853e0b58566099809a16442d7011841612342670b180122a586de486420f099801208e82c608384b20c98a960b5839a486420f004823a2be8b0e0839bb2723420f08e8266004827612d863aa16806a004839a29183060b5820d0c1c53e1608ef1083c53e1508276083880a160892227983060cc85f637e97e90cccf2e5ef430709d854214f85ee17e84e263c951e590a50e664420f0048afa085853e36282762a5854284a820e265a9721cc89563e2420f046820e0fc805e17b85fa3a94267004823a2be8b0e6ec833612c833108ec53e15080120c182662c1823a0d386d60bc861215da4d9099c23a0c18012150853e0998c023358612288834e988426708e854214f82660ffc34e2a8426714f8542004827608e8d0a34383d2125849e2bf8cf60c1979e020834e0468802455938a0fc98e219484de09943d30d390650f3c54a684423b90e8d123438306004853e0f383d21608a962a28a0e0e690c6989803610582390f4c8a24d08b1628388fe0ad8cd698986110f3c0122a58a8a2a190a10c1c3060d5849a123849a0048d822dd83062648dc625584b225784a615084b634588a204680da15a864a2a5839a71d93c90c1c012360864a16a84b612c849a150853e0d39dca0c19612565a0027b2a006160856a0ff9f4e2729fc90c1c49a004853e2c190650a7c5d60c04277363801108ec64a338420f07e87c645c953d07ec5ee17e951e65f882e66440170f4a009004c54214f9b0600581fa09d820e01a823a0048d0a2e0811a1d7401314f846210b83720048cf612b909e0f1a0bd004c53e117842e150830612a80120a7843a3438802)) (q (ReplayFast.packedGroup 6 0x699965a3868e163878e0e368860e946972a08f8dc68989eb6401a24e1de8fa108fcd8235a8f6d01bc06e94693b665499e21d380b227b88fe2e488ca30d806a6828e0e152860e61586463e8972d064c0b2a4da42d01bc0b2615a51a2eb823e92f89ba27788fea3c8b9201ba42e095826a628819266d406f01a985608f88fe2e4a4be27789d626e9a0a385854a01ba81e02c832ea4d82f908fcc92615422330b8e926c99661081c75e0818bae3709a662bba79a35489de7aba4bd081cda2311a01a6c4877e01a820602c8c3629889ea0a182223ef8e9a100881e96f95aa946a92284ba4d1088c9ea68299b63858ac2a2d9ffe3ca86e6a7442071df98c20818b920888e9227a99ba5869661088c06a66c9a022d58e167ff420743d8e963a796a6694828603e8b561b09fba7249aae0468222081886e1fe41fb72d8ca272e41eb0b89359061c7e2a2741837548e1a74a41672788e2a4c441577cd8cae7cb41534a08eca2e78ba24a5923a27840934d2928e4ae843a31c80920b498d2a2740a7880a16210ba09d028c61a4348465024c61219283f1018cd06871401b37c8da9003c0522839d7a26aa3d24d08442007955e55d94a60a088fe198918e562867e2a694c9001cb8e0eb4003000a21a0068c76001801a0038069006c8c2006806a0148006024a1e209d8a4a1a3800288680a20e5a1861288061028c8c2006806a0148006024a1e209d82d23598911024c002886807312da479006c01a01a40634d48911003c8c2110801e2839d7a07e955d001c006861800e7c781ce79d401b0d19fdd003c0028869032001c00288680060289e76000a21a23081d2072a20674e800e11ba3b6850a21212d811a16186e21c782ae87d807a08f8ff28bfa5a215a85c5003c002473a219001c4ba7c740032308002054843a861800688181ea79d4003001a20602488c279d80a600081e664a9d39000c0920009d3a02380a6230a4f9000de76001a2060008092018815683880728618cc2006800e1b886ea1dca30e87d4073024846e01ca141055c0a605584aa861415702984fa06040a779d800688180020248c3e2309f1e04887d2074815674e80a6a79a14211ba186330a3ae3bfa3e5055c3620238155001c00674e8166861a4ce05441831308429054c002230815201a4007059842a059a18600080920609e760d7a0e22c981867c7a6d607381223dc8ee2001435f0249e760238166861800230f88c2a08a4961b8871e88484de87d8ace9b990763ec8fa61309f1d060c166230a1864b880923f2a585059c09205980a211b4167059a141001c006024416700088c201a818274e8166054c87e054418302488c210e8b9600081828388b263f6992a7c7418302488c26b34167230843a79d8072072a0e212a9f1d054c052532407300091e60499e75000c0027f74007054800601e87729a8a1f5000c1667c788c201c843a0249e7611ba142000818288140036108f9a3ba81221f481d20548002a7941832308072060843a0599f1e024846e85098423e4a30279d811a95886e21c7a21287d807a2b3823f2208685060c07202480a2060846e850418301c81667c780a274e9e766108f9a3ba8db5028c8c210e4073024818274e808e0599f1e8619e7607388c20e1858215a9f7a873823e0d780720739056048a38e3b98eb602881090e1c58623085823628c26809918d060c1667c7a18679d81ce10a809202983e20f28062884a0e22be8b3a12f8582060839e008a769060df7a0599f1e79d8122024836230f989a3d68abe15aa1e22309056873835e08f8eb23bd81820c2827634d9095059c38674e8166861882e10a41670e188c2024843a74e84aa83880aa0599e7612784b2850a1e22e581260fd8f923ae83b2165856a873438702481872309929059cb2612aa0e1024c1668618876024416713e8bd1040c4e213c40937c7a07a79d8bd21238092061838674e8d1202981ca01d8122230849683883c224fa6e21f38f7e3b681021b888ba1dc81650e1c186230872a04641871238bd281ea21206183c625141871238bd2125a07a8848ad279d80760e140af1b888f1024c36a7c79e7630fa20607487d224e9d3a02ba21232985de024a1f5055c43252d409302488c210c801256040af24e9d3a7c79e7688181d21f48076048849683880ae0618ef63b8872687d87820554727214872524edf1e8819e760748122881893a0f0894524edf1e24e8947125a0e124fc0ae4af493b02b92c1230dfde14bc34a01a400f8d2852e003a331220c586160959a88748534458069211c8ae01a48333cf806920bc3ca90f41fb04681fa74e482741093423b243330cca63d206dc9e1179c251f8c58e1f2c38238a89524d28e2e8e692fd0ccc332111845277f47c70df98ad108e04e1088ff51d7ce36152875e90b85821edc6de2f4475f38d9856368854a39984ce10a8e364e198551d0c84a21180b1063c18e6ea96a91b5dba6348469744284291a0df3a5e0467b03c8711197ca0a) (ReplayFast.packedGroup 6 0x4c880a93c99de3108b6268841b301c898a265893224b892a43a804e287806a9e88d7e94ba78e4aa822213d834244ba996438809214f827e32381b109fcd96454a5424228f5e40590862d990828b782ae013825609ca5b63af8c7209f9a0e30d9952921972d09fce862db966501cc06a94b82fa01c822317b8e9e3a3999d01cc2fa01a80725998e8630b4073013a7a23058a1e35f8e3a0be83422fc8a7a371803209f90ea44b8b3617980720ab9cd245489ea13d806a03e822236583750bec07243a804e287806a02c81a60ab934e681837e9e88d7e734965a3058bf244b8e3a67b84f6641897e03e8a7a27388ca2d582863668dc696e85e62cd82223658926677422335f92aa9e38a1e201875a3b380c610ea9964fe906101cc06a088807217b8e9e3a3a52e6674073088804e0d08a1e01c42230138a1e02c81a64d380739e88d7e3058bf201c8fed069c06a17b8e8a94b9995013c06a01381a60be838602c8e8a265835e17b839608899950e5cda293091ee994435f0be838602c8e8a069804e289928e265941e0d743870e182fa3a38e9e069804e01a89ba3788dee50b999e26585ee0d743879b7804d0bec04e4a382fa0138a260698c5627b83420e1a7a235f9302388a9be01c914a6309cc25e796ea20280de0e58e863e58c350e5c9ee3e596650e1c2fa0d081a6265804e289835d0d0c7f24d542fb0138a2606983860ec83ca59699ca0d0882a0be859e02c804e0e5814e73499ee13d990625c8fa90f2c3b2927804d0ecc3b2671804d0ecc1a6265934e0138a260d383869e88d7e4c08e2201c914a6309cc237f4387265934e0d7cd7e10741a706982fb4a3804d069c04e94b81a50adce9e3a39a5d0abd9b666f8e8666c41a70698dce231859e13d811a0ad8069069c2ae0138a260698d7e9e3a8f23888de64aaa7a23068f1a920876ea65911a09a84f60be98c2192861216092fa3e78d420ce939213484910bec04e0ab81a61db8d7ea658a269e88c1a2858e22379911a9e3a4823c689ce4aa837e1798b360be8dc24cca5ba9f0822d0bec8b208488050abc04e35f94aa01a84f651082ae1678dce23182b734e8aca0028c2e3a784890abc53a069c04e01a8222069823a9e88d7e4089302388a78e4529afe13d8b066ec82ae10e979a0ad821a92042b71928b064c09afe0ce907a0fc42af0d79149069c222013806a9e88d7e73482b64089302388914a6bf84f62c19bb20ab8c5606982fa0d7c35e0e190a641ea6710e1dc9641e93490d7c11a8fa979a083864a18484210bec43a5e6864a184a0861179e810abc0b2672a37666c965a12085062d580fa88fa1a68e29d61088e52e01341a7454867e11f8e8666f40732bc8dba2dc806f4528e39013e51a0138742178985601b8072210881220d8e9aa488b7a3ef407301ba51a0138742178985602c881620e8e966ab8b7a694406f946804e1d085e2615806e12088162108b7a677404f615854a19193b6013a51a615822202c8e960bf97720a08bae1508f360b088fe3d09e3a01c8d6a36081a66ab98b63729ac9069cd8235a82fa6158bae0e1916a06982ad01cd8560be9a6615282060d7834e01c81a5088c54a183806a27b8e9e088a36a29390828b7a75e09dd3b6150404f01393b66559a02615854a18388fe298864608fd66268097320b08ca9013d3b60be823e09d804d0d7d8560be9a660138072152419339784ce4e1844d013d8560be8bae92f89ba27781924718dba622a62a0d79c76013435f61582fa699a51a0ec835e3a78e962f89e390ece242328a245013d8560be9a66946806a02c806e3ef8a62013867e628a0968bda245064d856368a4be0be9a663718d4a0ec806e23f819278e43b30ec8cc6328a2550ece25e32ba2510bed856a5b82f90cac5ce25d42fb265893261582fa0ca8dce9f18b5d0e1cd8235a916a92f89d61e5432b265898a0ad82fa6158da2946854a01a83860eca64a2c18aee360877e0f2832a385a0a689683da0f1a1ba129a1050f2e09688f83da0f1a1a2129a0fd0e1c99626282b60bea51a01a8e1a0ca83860bf8dc21df9b1288f8cc602c84023ef4387265898a0ad82fa946806a386832a7fd896601b83862e443b3265898a0ad82fa946806a890832a3858dbe898432b26289964889e3a19f83290ade4b693d869e0ad86a21648a8e55e4387152860e3318bc2680995659899ba9509082422a2de405a75e1c0973203c8342178435f8dd8e9248842fb5e982fa069432b6948e9e3ef42ff6c996a50bed8562658c9222c41a7615854a92f82fa24c88620698a110bed85692f9a6627789ba39382260bf42af615854a2eb88be23182ae92f86c626e89de03f94e228442776159a661528bae01b827622f88c61b182ae92f91c628484b218042af6158da21528bae31f8c864288dc62df82062af834e0ca88d61fb42776159a66152827691e8e4e92f4277615822609d8ada92f427712d854908fd8561528646615854a23f8b92232806a01b8e9265385f6)))) (q (q (q (ReplayFast.packedGroup 6 0xcb835f8f497450d0c2925899a610adcc9a0ad81050c9ce9669842933a58105065c1960a4810619381a50a4c1063a081a63a2801e696419706581060a4832e007aa123a281063a09a590a4ce8e04141970418292041832606583425cf4327041835e0c98e4a0418e820138e8e3a282fe4e59a5a1a389826909c82600435f041834300781a50c9ce8a658431f0418a4a06942ff0078c350a4c34606942670698105065ce8a041c266013932604199ae0a494ea66e41070a499ba099832e4c989ea25a804e04195260c78a2a422964a3d782fd041c29266e8196041431f1bf8b1e1e642930a499be0998e7e0cb4293099804e8fd81070418292952831d0a4c266609a52e041d93e0998106549971a0cb98fa9298f463d788fe303829259241075c6832666f82660cb93260d099ae30388ca27a804e91382ae289880a391a39a9e88d7e28a964a24d8dc233c81061848bba42282828444343099932660994ea01343275c682664c9806a0138da246c8e6e23f99ba0be8e0e0c99bf664f432766b82660cb82c217d8fb61f999a5065d326065431f0138267264826642f9525099d64a23f99ae25c82663c982ff63e8293a9697d1099c2fe0a4826601499be0bea3d21da97190bfc0520c786620bf431f01499be0c78d9a63e431f8f4971aa84993e0b08292669964a01499be9218f4228d8dd64c9863219899b626099ae9f4874a25c88ca8e595261a48f524478f460a08e564028c3e32f86b2201816a8ab901d0a4c0520a493420bfc6be66d42930a4886631742930a4805266f42938f4971a4d099b67d5952659282fa0c9828205d831e64f8a0e39ea39a66e423b2978b1506ac63aa3b863a0b4930e0a59036275855ea3c81aa0a441a70cb806a01381a608e82fe0cb806a01381a6648823b8fd8e8e0d741a70cb8e8e08e8e9a013806a06983420d7e44e13599690d0c34265997424e785ee0b088fe59d9a4671982823de82562028c121fd9a2620482f90d0d10617b92e646c41a706982fd0cbc32e65782fe0cba96e657432f66c832e06d9a510cbc32e695938e024432f66c8e4a01a804e13598250bfe52e60942fb66a82fa68c805268f801e3a29a350bed9aa3a69a3a292938266a804e3a391b268f424328289923178d7e587841e22e423f0a19d21044dfc22f59f41018c062227991a2f48bb60da8c0229e89d690b858a026811242d8b6a8dca01a2659251044c9ba277a42e31c889e2ed836a29e89d627089ce2a7874600d9a7e23f8112090899644040634d08bd2302823e30089ba90b858a0be8a9e1d1803600988fe0ee810a4de8b8201842fb0da8c0a4d089ba42d83fa2da85d29889bb20d3a44613484c2350423f2f48c020da93422778df28498556349864208f42ef1b683b62d342db10193490abc0122898b4109fca262ee41ab06a84060b642772278c8108fc89e0d3a799089cbee1a5422349b869629e4207a39986e06ccc6631690a1069e54a01341938d9a32218441070648106589928e06981964b592c5069d6f63a39701064c1064ad81965bc410704181925899905064e52e041962601a804e13598e9041c1060648e8e94b928e63d4193041a52e6394107064810616a830a18482c2292804e3a392b653a9902a648e4658898fe265828233498f9064ca4a289806a013a83a441a7da17b92b646641076448a4a03fc06a135804d024d1b201340738669d061bba191013c04e01c8d822bb875d01cc07201380926158aba36e875d013c0726158092152804e01a8a2203f81061d78aba2c18b021df819206982266469385069d34a99a84be725a96e35ea00d064c07261580fe02481061d78c461df8aba2c1854a01a85e20cb843a0468f09041c04e01c98560248d822ae8a22368899e162830290b8922276a93292f88923c8891d03fc09201c9856368804e03f8d822aea8d60bc82ee23c40ff01c8206615409301c98561528bae01381060248a22248a42e92f84ce0698c1e4e19eae15a9349024c10601c985608182560418072615854a2eb804e03f809206486ce2e4a5b206c82226829a0259899ba336a54292c908a1bba3c1064c04e01c8bae1529856041823e03fc0fe92f85820648c462dc80fe492856e93940930958106024823f23f809a01c804e1528f221aa8c1e1ed409301c804e1b39e3a96c80923a69369024d85615286460bf854a18380925dc920a09d4093152860e3a780928da920a6664223152860e0138b9206c9a0a680966266e884e92ba54242290163d7979603c85e231c809208f995506cc54a183804e01a8e1e38588ee413905e8b78ad606c834e3e38d9692b965a5caa75e4ed994d06cc04e31c85e22ca9b1292b99b20ff9659069c2f29a0a42e39aa4be133822610a41073608d6a01c9856152858a90b8f6e92f409301381068da8e9e4ee407301393064a390ea0138a1e01c892a24b8932265898a06c80b206984360ab934e681965a9e88d7e2ef912e9e392aa13da9961418b56438809214fa1c6) (ReplayFast.packedGroup 6 0x25d837a041880e20d89a217e9aad00fc04e00f989a4758fca1608b0634a856a4e4a31aa2f419b9d19731062ca220c7a3e1059cac203e8f323e183e504fd426431413786886ee86c412f06d8105047c1c610e4007001806a8b9843903fe4aa74c40e72159d3203988567c540e707681ca79b40e31cf8105001c06a03880060d28455038c0e24d280e604b9b8a04b810603880fe11a823204786ee312412f039812e00140ff039800603f812f229806903fc0e6038800603f82127e740ff03880e6341934a3478b068d784e9039c0e24d2812e6de812e03f87b2039800504bc0e203f8dae001934a04b8fe201a412f00180fe038813604b810503fc0fe001883230c41371b2a28e04786ea312411f79a842684d40ff04780fe038934a2c1800620c93022e1411f00180e6282806903fc00608b80e24d28b0648e92961db80fe027813e8c3a4b61bd898634b811e059818a1c2824609b81361f1418b038934a2c1813e30c92da30a416726e8b9e4528e4104fc0fe038934a00187b201a80e64458f21038c0062e980e204f816603f822e2c081323ff862a4b287a609a82163fe416704f80e22e98006071806a29288a622681063ff8c3299e8b022bfa66e08c90da337868d04fc0e2001884608b84d2349412f28780e78b38069038c006038852e08d40e30018aee2e98d063ff889a013400700389028a1822a0c180e21dc80061ea87a236b806a22281060398ba61308132105812e09a8a6504bc2320788189039c00e8a1822a0c1800603889021eb87a236b806a28e88664d29f9e0398b06059812e0c881c2008839d039c00e08a806a24080e200187aa4d282f6222858241b9669001c00e8a1842a1348002038822a240806a222810613080f60398206132813e14481e279e9e66394800504fe18a85d8b8e3289091038c00e08aa28604f800210a84d206682722f1850a791a18a0538b8e32884c26a58c360818e8203b80e20eb4273003822a240806a228805205e419b003a28604f842a04c865e01a413f003822a0c1a28624082724d289522e9813204f84169ce8272003a2864d281322e9841608a8c3201aa54a0664273003827230c904209e43076f081e26c842732c1800e09c827a3ff8b9e01a8d7e42e427b08a8902341846a01a88a2041a30e08c86ee0789e6909cc00e2408b0642c822a1dba67a462806a228817909ac37e9ce422b8a189027409af66be9c2e08a844a10980027289ce62e98132105826a1fa904109ac7a236ba73a3b2423ba1e810508ce41a740422b740845a70b4207731a0c20789e15077c58624141bf2098f6906dc98e99f419b9128179057dd0679281ca7bf40c32f48afe08140670bc858241a80660bc808a09a85824d2885a1db815e00d928603080be2f48ba63dd989a0138c060668232077800d066c04e3418cf213c8ce6192415f01982f2022826a160934a2168f76042811608c88aa013406706f80660578d52936415f06d806705782f2019858206c40670578ada0bc826a16082724d28066134819a003863e08a8da2184422b39d861106dc15e13281b506fc2f209c826a057876e06f41b70bc934a15d94ba98841b31329349057c22a53c800d04ecb220f1a5f503fc73a057810502cd66217d9631020d0c228b400f003a52e020400f003928e02040930148091003c87e003952211080fe020400f02c887e54889aa1108fea3d18f5e46d82820038082264898246389720ac8d7e9e88e22532813a0e2827902cc87e8f494a5020c0b208e8306020805206d8e9a54540b308e805236888d20b4804e6e181b202c423b0e1830502cc34202ca406495834d081cbd2a10934902cc3060d080823a58e9a0e18da2014834e06d951646480b201a82d29ed82066e1909a17ea79a155a80a15982390c1c44201483050d0c3428f483070c180810d0c38601480820dd834264883870208e823a6891200395a50ddce9a020c9ae0dd94a219180810ddcda20dd9bf6547437701495a2540830a0d389aa71f82560bc435f1b181050d0c1b654543070c1804d0cbc98e041432774681050c7c31e26f89d227189de0048326362934a0cac2d24bf4327004831e39a8bd22239b790c7cd8a0c780122548bd20e085790c7c01236280624d242fb2e0899635fa7a2363a3724a842b71ce81050a4d4d604142673bb8105069c80e1d388ca25b867e75d8ead065cbd22bb832a08790a5041c106069805206582b60a49a5e0c7832e4d09a2a099996a4e981063dd8992198834a39182fa557891669842b70c782b60cb426704181a60998292065805269742b7065835d099c2b6099a88a06581064d0800e01486625d19a2a0be991604e861e3ce4267065826601496790adc1068f481a50a4c106069805206581060ad832e0a4aa120c9429306583425578386095810659e837665a829269897866929c82602434306582b60d0832d0e1c10606582b60cb967a0dd991618793a63268e9669889826928972482a52e65a437706582b6)) (q (ReplayFast.packedGroup 6 0x4802600e803e063897a016865a63886d60a180620de922a76d8c3e31e8d2a6ef880a227888e0038106a96a7963c9899a1f64063013803a01886d663898c201a803e063805a19689ee461800e4339bbe20484023e581060379d15018c06a013803a00f8062063805a19680123608d6a36198ba6378d2627a880a63886d6943800e2218da66ef881e041405b01686d600f8062009804e00480da2a18a8e3018391036c04e23f98de00f806200e80260448a7a0368c6e350922a0aa8d4a0998379036c03e018804e009803a0448a7a23f98de27a82864288dc66388996041840296f837a1f9800d018c6a63a39439016c6d601398e20d983a200f803a0098012016810626580620de91860038df63698bee49b8c6e0b54063004922a76d84c610a405b00f804e23f98de27a98e20a1802696f8402059800e0de8372151403f00e8026013801201a803e23f98de23280620608d2648a880a0de89f6638818e25c805a0e884be0368f8236986d60038286a968f263cc8fc63c480fa19490f650085a6166a19e6f299966ac87d616e40fb6539a0618b85a5036c026018804e00e8012060818e638803e019922a34980da23f810690383d61ad80fa0459d61016c03e013805a018803a00980120608d1a0198f5a49b8d26036937a0aaa40d060c03e01880da0098f5a016803a013801213184d21338c6e42898e26ec9c8e5c383be4839cad018c05a00e80260138012121811229e80624288abe4d2858215a8b45045dd0a0f69ca9018c05a0138012009848600e81120638a7a01a88fe31b82ee349922a21a98e20dc94ee2f697b653798d604183d61b583a203e82862b0816673b9c363c9865a8cb8fc61699a0500fc05a00e8026013801262680620de803e041848604491d65ed9349044caaa2fb843d018d89a004922a76d8c6231b844e29791d500fc03e1b8802662685aa013801201a877223f86b60f58062680860643d8fce06a9fb2846a1a28bfa5a232e9f01018c7721b8804e00e802662688fe0f580121ad98de00f805a01a8e1a38580620448d268928c6e35a91f5044c7721b8804e009989a16a803a004806a237879e1ad886a121822610a8222638838e4758cf20bb818e04580fa4399ced018c06a38587721b8804e00490f623f86b60f5a1a286b858621a405b505934e3a0941d00fc03a009804e004880a34a8d262fb9db63018c6e31e91d64f5837900ec02601380122dd8b6a1db94be2aa91d601380260048b82041803a0de8b5223f98de1ad83d600f806a016806220f800e1db8b6a52f8d6a20281a227d88ca0448e1686b8d6e7a8865a4138776653819e066411301380122e0810600e837a2d488fe63786b60f5803e01a805a018883e003880a068818e20389f623299926809ae26ab97721949a7e1d28621018c10601a8ed629d82563528e1668090f6742a1a29038111016c96e27d8836938870100fc04e6388b8204180fa063403b01380260049db610a804e004802676d989a0368bd1009c04e084836a00f8ba60098aee341820630a818a1054027084836a013803e2e9806242898c200480260089bb200e80364b290ca4758c02016818206da8e202f81c243398e20638b025ba810603e837a1b5828601a926638588fe0f5840229a9aad070c00e0d394f106dc04e349937a4e49069060c03e084802600d92ca0da804e638805a00484c613484ce06d4027084803e2e9836a013806263890a2630805a00483ba4de818234984d213381b610588fe009a3ea062852a9aa8731060c04e004805a018821200f8ba60ee937a42381821058066087a659060c04e084836a00f8ba6428805a16498e200491d61728c022c081b60de925a08298de003814e1404063016821200f804e0df801231b820234987a21eb83820188721016c21200f8ba60da804e00480da1588b064758a7a31b82ee07a403f084836a01380122f481820368bb213484ce31b840e070805a00f80220b74213013801210a804e00482121618d8a438925a41b98dd084c04e0049349060c04e0048bd234680da10481c1036c58608480da0138562004822a0e38096027818108ac582013821203683620e78f5a2da8012158839290b8909084c04e0048a5e2c18b122c38582060d25a30998dd036c36201380120848a7a0608d1a10f84d21338d6a6309bb2036856a0cf89de35141834f88ae23da40db01383620848a7a26798de06398e20048d1a34a843e13184d21338d6a6ec8dc6160856a184a3ba265810603e80da61e81827519d1e19a9c7a1a68d31036c0da90388e1084caaa2e9843d00fc04e10481c2626803e07a80220e78b062c38d1a6ec98c213188f9070c3622be81c107ac40e62684120d8804e0168a862a78c6e0e7843e349809609d9041016c36242891d6160856a6ec839a07a403f103989a104836202390aa3f28a862c3803e6ec85820b8805a15a8251081caee070cb6a47541b7013806a13984f2104989a31b8c7a2f491d633c8cee300979e) (ReplayFast.packedGroup 6 0x58c82fe01496450aac01a58c80523a2964509fc22a3dd427b3eb8fd108cc23200642770d7880109cc136296426f0cb911109ae47e042404301082678f48019094c35e1fe42470cb811629542433748655071c1c6a8c4237071a45d042c1c6042415b0718159003c53a0034233226800d086c21a003422f22b800d08ac34a00341931838191069c9fa069415300c8151043c96e04342271a09a1102cc03202c420727d85a1067c206067422300c8629087d4ea260421300c91f1083c0320b9420b00c8bc5081c03221e420300c8c3107bc0324c841eb00c961d079c0322fd41e300c88f5076c03230641d71b8869d074c6e21aa41071c68105073c71e04141c31c3810506dc70604141af2dc810506acb7e04141a31c58105066ca0e00641872038a7d05ec0324bc416700c8a15024c03229c4043016804205981865de818605e81660068c360248972010862630d8a4a1a38e82625901a6ad854e05d8735061c17a0068c36292868e5df98964069aba4ab810505ec17a60e81663a0817a010983505ec166010817a6f19a9905ec1660109f7e059801a292868e30d80ee024897228380420a0a9763c9a2de0619ae61898f3a6ada87a05e8105061c1660068a4a1a38c3602489720a0a9763c9a2de3cc8f1203b81c6283817a041898ea1e8a562028e82313940105ec28243e82560b183020ae8311059c01a30d809225c972e5f981666838c36292868e283a43aa1e880a678876a3c9aa5a53f416705999ce0109a0a0068a4a1a381c60248c365cb97e603b89fa68381068c2921253f8ac21be8f2a3d1902a2d9a27635b89a63848791059c01a5cb81660418c36292868e62592ae678409302488fe67c409301088fe7969ad1010c092010804e1a3404328980424d5801a05e90d9024c0424d580920618c360a0819a0109356289801a9b78dca2778dee65496060b0a75e3d0898267c819e67398b6678a87a7488105067ca2600c8a328d0901a9a088f238d419b3c994fe016a2de0108186683863630da75e94b9951046c6d293c4043061a52e016819a581864a010801a292868e07189826618a0a00c9306090996ea1e8106a19855a046a595010c01a30d94fe0668a4a1a381c600c8fea3d18f5e08f8106010901a090419b0068a4a1a38c364c29cd24ff9c8249c419703b901d05ed1be05e4187006923e061818b00c8d71061c01aa84960648f977e00689825d8972e3a3868e2648f7690e8a2600c8d7e4c1a78e107a40e5d3864aa3c810656d86a2965417b00c83eaa0e415f62685e904dc106229800d04cc8a204141172228105036c0da70c81d271740db07681e676840637ca9e860729d49011c15e01181d60789da1011dc320739c5d00cc18a061803201180622e9a65a1054063045934a2c190aa00c4047045806100cc01a04581962f4934a2e9817a00c8ffe2bb80da2c08136061800e2bf8e3a083813253c8a520018f0a737803a63092e21cf95e235d810603c9c2500cc196045934a2f48ba625483821db818600380da305819a0678cfa4bf8036011813238a94f20068a5229e8dc600ca3d20a6419f04581962f4819a1e8838209a419b04581962f4934a061800e07b81320188cf9065c19605e80da066a67a807a6be38d419b065801a28e80da362a342438921d065d8a6045842a2c1839d05ec17a062c11610a8bd20368e3e38d820e2c38ae105ec01a302a3c62ff8d92a28810605e8006061800e04580da4d2803a0628e3a083813207b8d0699a86ee0658d76709418b04587ca05ecbe62ff817a106801905ed0e20df8362061811648791b2001906205e801904dc73a041800604d818a06686ea744844672c419b506a1a504dc73a0418006066819e1bc940e04d419f5048005066c6e61bb8009065c0061118452707403b2d6803a4709e4d061c19a061418b827844686c41870198117006843a0618116065818a0bc419b0d28019065c58e4388e35063c7aaa41418b006834a10e418700680da10e834aa17a7be41c40a700180a61ce810673c842e17541834d08019059d01a0064143001814205986ea826842e857416745f8005050d43200141170d29065044c5ee00140fb3329ae9036ca0a006407321c810501ac01e006405b0148019013ca4a006403f25f86ae23a403b114845e814401b00e804e004801a1db803e8dc827d00fcd7e006403b013803e004801a01a898a265805a23d8c0aa28803a018c1865e4403b004876e46c8a263b088f604182ae26c8d0600e864a18480721149269016e7a2006403f00f804e006961e10e8d7ea648d8e1db82fa388806626c8e46379834e33e89320ab98ba06b88b500fe52e006403b9038065009c142146401b006804e009803e00e806500fc012013401b0138026952804e01a8026004876e00f8da201997fa0068c7613fa42e1558d1a349858a16085f2202886a499907a38581965f285ee5fa403f0048da25fe801a31d94be90b85560bb85820b6942500ee3f60d3402701a804e))) (q (q (ReplayFast.packedGroup 6 0x22c66e007407b326a67901de39a00740575e4801d012cdee007404717a801d00ec2d2007401316a8649001c01a0458012056803a0069342045880a004800601193420108052026404705a804203d8b560148efa3c390163d7890e3ee8037010872e642885d001c01a014803a0069342010809a00d801a4d08042045800600580121dc80f614780467159c9e742804a709404700681164d080422d5801203d803600180161dc80460159caa7079cb201e81220588ede8bf807611c84a207e40771239c9a30798420b89cb9015c0120069342010851e0458b5603d803a8f48866001801620287720d4805670d81fe199808628b8f063c38f563d88f668b790163f59002243868a25b88221d88eaa0af8312a6d85aa70b865217f40570488055011c04611c84a271b8ca271c405701d81623b98ede8bca2fe28b8f1e29b8ade0fd9d6611c9ced012c07628b812283140477149c627129c128e4a5d628b403b067801900dc0060058582314847a307801a149a982012803629481164d08a3a2888012015803a01483620e3813e0318045015c00600585823148bfa307836229e801a00d8a5253b403b96e8ec500dc006005a8d611e8065001c01a03e80062f4842a004934204588668f4804214480360b382d24ca80a602c403703e800648c8bd1001ca2203e80121ea87a20608042144801a28e8116219808e4d2803a0e0805699b86ee044a79a0c0939a2948036206800500dc08a071812600d80be02d840a04041132778329023e3d201085121db803206f815208482ce0b480b2023a76204f40b30018032007811217d973202c867a67940fb0478011029cfca0a1401308c8011015caee06082224d240132888156015812a003801207b8aee3b18131015c12a00380120108a2203e8056128820e0848b9a2c080a605e4057288812a004804200380fa01581361ee40570108b02362822201540fb1ef8d8a24780fa2ab41571f0813709c886d029c86e08680a504cc01a08a829104ac272019412791f81c5041daa25a68e325d940a3479812a0499da501fdeea0729e1900ac28e0074027005802390e8019005c022009801a04c804204d807204181ce068809e00a807e028801602b84a6125815506dc3ce1368225055e47605581b63319d860f7a0b106de26688d9d8285b8e1a19485b203b9662063e48a007415732b8ca24379d7e85a865239485b203b801e19b966502bdcd632b8ca23968461005c0a228e84ae12d84a24ba833a00585b2007866e176a61a15c8dc62cf82d238040a30108602489844d01fc0220278bd2006802606891120088132010813604181ce027807e123989a127849a01480a2055409b02697ea39e97ed026c27a3a5983d01fc02202791cd00ac07e00981a2006802202791122f48022009801a04c8042041802a273894279784a612584ae0f480ba028407f00889ce009801a04c804204d8106073809e14781d202684a612584ae0f480ba01f82da91d409b006802602781ce04d8132010810614781d200ac02200981ce0278526123809a0da8406236402323f818e006a3d20098022045a82600a828e02b8a3a06d81a202781d70a6896236c835502bcb0202b40171d99c9a005a03d074dbd66da83de6bc40af233a5c6149402700680261ea8b0223f81d5009ca0e02781de13e82460748b0a02b867212383020da894a98989da0048496126849e128815a4a480260bb80a236e9cd5009c15a010801e32880020bc80a21948e5203d872e5cd80261c48ec6046a18d0bcde8e7cc81ca75442ef7559e920729f35091c00e07741d301481de0049256027848e126989a12784a28f4815a010861207481570cd815643781ca75541d32bd8ec60748a9e00a809a4fc41df0278bd1042c07200640470a792b2011409f006809e92d8a02077409f0068a060918b1202781d23618b1202781d2495801903fc08a04240d703580fe01885b203240572ad805632ca65d0b9df0a0729e61057c57e05742b7a84801d050c66201040db626801d018c0da01840a702981420ad428718082850b8cb2e3b142db16c801d0abc01201042ab8b280190a1cd1a010427308a801900bca0e08a8271007c01a014802e63d801a00780423a28285007c0520a1802e00798f50a1c02e639427f26da86d09ec01e0ab402f099805a0a19706184801a0a1827a0aa8a0e4d0866209f82d6650994605d802d0a1c27a0aa801a283801e014a3d2198827e0b597164ab998109ec286006805209e80420998e8a5c5428709e82665c1427b006827e0c2805218480420aaa43a20282e20b685223a299a24c6931e4c58032067821e65d998a05b8072660a29605d8f0650097cd05bc28603ca7661e195ba05b817209e86050b8e43a0aa830a014864a1848a0e4b7995a39e9956067821e650994a0b7994601c80f219f8d7e9e8a78e05681daa3c8cce75142df05d8fc2916a4510b6ce9601042d704c83250b1ca1a6d342730cb82710abce8a01042ab00682aa) (ReplayFast.packedGroup 6 0x25fa3d25cd8282013867e00f825664481529288f4640582125fb40d3007801a3dd822a014804a599a43a03099ea01c80f225fa3d25cd82824dc936e4dd8a4a0138e0a0878ea267e912227d867e00f825e0968eaa90d40c3007801a014804a599a3d25cd828201382c24dc8f7608aa43a2028992283874e09081f60c3a9ce684801607e8f0601a820902bc01e0678195013c05a007804e0129a0600a825601083465cd80e228388fe67e966625c99125fb8206a9680ee3cc90fa3c4820a08e99e9029c01e9fda1b501dc0169e9404b007804201d8dd60128e4a474801a0d1822a14d95c20b0816290e821e59588ca27d87de594807225b867e58898763d1901608495dd01dc04a39280be00d404b006818e90e807601c804901dc076010815a08a404b0078076037804a010822a06783465cc97ea679820607ba8c9023c17e0074077010822a01d808e03c82820128346392818e02b80a65bea48502bc01e04f81120539c3d029c01e4d9935e2648a0e29580f20a0819e00580da06d88fe67d89f619f803e74b9cee097825a18290e63f3a2fe3aa907e39881f1023c01e01d8282012804208a8a0e0d18e4a0cb818e2958072679821a05d90463d481b60c6407701280420d1818e5cc406b03780f2024404b007803231780169a28992010822a0678a0e0d18a3a392807635fa7a20488012388a78e4aa81da01a804a5c99346640817a5f7914a08880ee676901e015c16a046404b01292165639261012c01e273914a0598dc609aa59a06b40433dd8019007c01a010801e029815600ec22a193401f00780420298156a958019007c01a030804204b80ae0728972071828207380ee0ac804204b81d2029815628980323c9a2de921803a0128056023801e0a740c301081a6029818a05540af01080a605581a60878019010c0c600680a6010822a19380a60148141029c182016818e074402336f8dba36c837e162858615c8d82006a43a01486722838f7600d809a08a80ee008815a070852600a830291f82ca0614023030801a3dd822a014809a2838672047802214980a5008c02212d84a602b4023006812a05480220789d4d029c0a60778b9e0a780d2064833903ac1e648b40e3283822a0404093038806f02481aa06b806d038c0ea038410f35fa7a238e8dc637a81da29e40eb35f98c1010c01a0148042031899244481d5010c052031810e03a814208781ca0ad80c6720813100dc0360104107041804102bc0ae010409b0268041001c042001815d088c2de01040c3010800603040e7039804105ec17a0104163058804104fc00604f8041086cfc201042132b9804107dc1f6010417f05f8041083e852010420b1548041044c042001811103ec00603e8041029c04200180a501ec0420018079081c51e0104203148804107fc50e01041fb32f804107bcc4201041eb2f28041078ccc601041df001a36e01041d70019755074c00667541cf00197d5072c0060ea41c7001971d069c0064cb41a320e8041067c84a010418f39e8041060ce96010415700199d1050c0066a74133001981104bc006593410f001968903ac0064f140c73a2804102cc01a0108856202812d024caf235881ae024406b289a8f1010c00600681828f48a0e01080ea04c80b201a80528e180c65e0975657489fe03c897e23f976a081867e11d810e239814e9698d4a38580160ab82569f840b30018132006a3d25c780ea2838042050802a09582ae05580b1050c00604c801a8f4971e03a8a0e01081820149736375814209588fe5c9867e043a5a5050c006006a3d204c80c65cc8a0e5c780ea01083020ae81a6534972504cc01a283804203a81824ab800605080ea0068a0e0108182593805a599819e59881326a0818d067c0060068142016966606080ea2838042593a2ee40e8b663f788968e180166a0802a095a5a65958d868094143006805200181820068a0e01080ea4ab806a05d968a8bb90463d4a8fa58b40eb031801a0148006067801a05081a25948282283804225f818203c99c203a803a00a82560a98f2a2d9a5a60b199d903ac006006814206899e667a8a0e0108182670883e06796520a0897e03c93364cfa4863d08f462d990163d782a623f99da5b98d6e24680ea09687521d58d4e1ae41a3067801a2838042050818201a805a5a481a23fa81bf3d18f5e4f641a3001819e01a801a05096920a08a0e010897e06080f269d803a00a82560a98f2a2d9a5a60b19aa5067c01a8f481425c8806a014975d060c01a09c81820aa40b302c9725008c00274985ae7544007001802100dcc9a00d418716a81d5057cc9a08d401f057801d010c2d6010418308b8041030cc9a030406b01a804105ecc9a1454163326872d055c18601040bb02e801d054c5aa4ac413f326820104dd3520074133078804104ac296007412316a84ed045c5aa18441133268209040e62200740fb326a6d9031c1ea01040bf94b801d02de62600740b3a49801d029cc9aa0f408f19d801d)) (q (ReplayFast.packedGroup 5 0x35c20e00740d33fa8049033dc8201240cb19f801d031c74e00740bb27d801d02ac0c250f40a70309435028c202012409f17b8049025c1fe012408f1858049021c0c264e408307a801d01fc1a2007407b053801d018c0c26af405f0309ad5013c0c601240470309781009c10a0068c5e006853201280c2009801a01480c65e0402700982720aa4027012801e080819e009804e0278062007804a009804e06782aa01e817e027821611b93b2011807e185857604a404702582ea0d884b202089d6017804609284b684a405f00780960d8819e28f84b609d880284a8932255824a049805e03985b60b9407b007804a0138026067807a027827e00a861601f84b2020c4b61ff407f00780d2889407b012801e067820202780630299e51013c04a0078026067820228d813e11e807a027a17e6f4a1a2794a11e1998146052878a1de835a0139f6609f802a18582c217080624098fa205a81723d082523cd867e0a2826100ac02a00640630128a360b08316170a87d013c582009c08e009804a007819e080804e86880624d2801e012819e080a17e01f8652865407f012801e030819e0cc8202815a17e020804a00780c2080819e0cc9e521de878a2e9a05602183522ba86666f4a17e28d82c206c8a2e7c18f563d88eaa8d5828a3cd8f4240985be3768dde85c8a822c68d5686e8afe0db40632f4804f007819e02380aa013847202e800a032806212d84a609d80ce01f80f60284063007804a030819e0c280d6018808a04d862608940bb012808e013847204084b612b80fa18580ba275a42e06e80fd03ec01e2e6819e0aa830a7caa08a889a0ee05c808604ea22a03e8c5ea6841030568275036ca0e08e404f007819e036804e00040db012801e067949a036a09604086161b7a225040c0c2007819e02386063f4a2f23c7814a7a540db023810203086063f48fce8bca2fe28b80d9040c04a18586de007819e034e22e1e39e85023c13e02340ab012801e06784b205a820228d80aa18582c20c5a2266fea1da9678f421e2877a1e3902688b85c211ca14d02ac01e012819e12c810287ba072876861e0349d3212aa0da0f080aa0e9824d034c2aa0c280d1040c0c2007804a06784b21818fd23f3a2f28bf80da28b865288940db007819e8259dfe007819e051878e0fba0a211ca039034d53200aa9a1030c182012404fa25801d012c04a006805201388fe67e404f007804a00680520349a1227f8f7608a966690e80c267a8072) (ReplayFast.packedGroup 4 0x2800200780060cb8a56005a68a00b80da0139aa6033981d001c05a007801a0a0804208a800602e80ca00f825600a81be0344007002801a000801e31780169a2804e501804208a80f2001897e0ada7a235f808e07680ea4aa80561cd401f099801e013801a01495d1007c01a014800200780a200e401f000801e02f82c2013800a000802e02c832e28292023178072005969202480c605da9ce6e6401f000800a0c2800e023a3161938c5e08a8016004815a013969e87080ca751400f02f8001002c032000c022003813e02080020278096006800a8f480fa038807a4f6a3a2039400f002800e008804e028801a01f80528f4804602a80a6009805e021823e0078f268b780d1009c01a01da439003c01a08a800e019400b035801a03e8026016800a0138061002c022016801a00b800a03780a202c804e05d80f6407400b006802200280520264023006805200d400b006802e00880c202c80ee002801673780d60288a0e009804e03e828202282a2a5d825625c804a02d408b006802e02880c20098f263cca2de3c480d2082808a01840fb013805201140d709b8019030c01a00b811e04f80d5012c0c2041401f012801e030816d03dc0c208940e7256801d))))) (q (ReplayFast.packedGroup 2 0x66804e001805a493800a01b801a000819a264810d002c00a066801e000801a0168992001804e493804208a8c5e005806a087976a03282b605681160049d45001c00e006800a007800206680060cb8a56005802e028804e02380d23d28f12016802205d820a02b927e01a4023066801a) (ReplayFast.packedGroup 1 0x998002)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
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
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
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
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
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
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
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
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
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
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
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
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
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
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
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
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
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
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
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
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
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
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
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
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3287:=zl 63 0 [62,61,59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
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
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3604:=zb 29 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  intro h16 h64 h70 h78 h87 h90 h92 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u91 := (R u124 (R u92 (R u90 (zu 27 1 [26,25,59] (by decide)) 90) 92) 124)
  have u96 := (R u124 (R u92 (R u90 (zu 27 1 [25,31,59] (by decide)) 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 (zu 27 1 [25,19,59] (by decide)) 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 (zu 27 1 [25,11,59] (by decide)) 90) 92) 124)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31564 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 33 4 (by decide)),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨(R u87 Z1070 87),(zp true [41,55] [32] 0 1 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2047,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z2047,Z2047⟩,⟨Z2772,(zp false [30,53] [40] 1 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z164,(m.conC 0 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),Z164⟩,⟨Z1213,(R (zp true [7,26,61] [] 0 0 (by decide)) u91 91),Z1213,Z1213⟩,⟨Z2205,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u91 91) u96 96),Z2205,Z2205⟩,⟨Z2876,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2876,Z2876⟩⟩,⟨⟨Z384,(R (zp true [11,62] [16] 1 0 (by decide)) u76 76),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z384⟩,⟨(R Z1541 u26 26),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u76 76) u96 96),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.2.2.1.1.1,(R (zp true [31,47,61] [] 0 0 (by decide)) u96 96),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [28,47] [16] 1 0 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1863,(R (zp true [14,26,62] [] 0 0 (by decide)) u91 91),Z1863,Z1863⟩,⟨bk113.1.2.2.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3390,(zp false [6,23,33] [] 0 0 (by decide)),Z3390,Z3390⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 38 3 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1105,(zp true [61,62] [32] 0 1 (by decide)),Z1105,Z1105⟩,⟨Z2063,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z2063,Z2063⟩,⟨Z2795,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),Z2795,Z2795⟩⟩,⟨⟨(R Z244 u70 70),(zp true [7,14] [32] 0 0 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z244 u70 70)⟩,⟨(R u87 Z1237 87),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,55] [32] 0 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1614,(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),Z1614,Z1614⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [35,41,55] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R Z3209 u94 94),(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1888,(zp true [14,35,61] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3462,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 47 0 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨(R Z1143 u94 94),(R (zp true [7,14,26] [] 0 0 (by decide)) u91 91),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2084,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),Z2084,Z2084⟩,⟨(R u87 Z2828 87),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z321 u23 23),(zp true [7,38] [32] 0 0 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R Z321 u23 23)⟩,⟨(R u92 (R u90 Z1347 90) 92),(zp true [7,38,55] [] 0 0 (by decide)),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨bk107.2.1.2.1.2.2,(zp true [28,38,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u124 (R u90 Z2987 90) 124),(zp false [3,51,54] [] 0 0 (by decide)),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1754,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1754,Z1754⟩,⟨(R u49 Z2505 49),(zp true [37,41,61] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3268 64),(R (zp false [5,30,33] [] 0 0 (by decide)) u70 70),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z906,(zp true [35,38] [16] 1 0 (by decide)),Z906,Z906⟩,⟨Z1956,(zp true [14,61,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u124 Z2671 124),(zp false [18,20] [40] 1 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3506,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 53 2 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1186 87),(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2100,(zp true [21,41,47] [] 0 0 (by decide)),Z2100,Z2100⟩,⟨Z2850,(zp false [3,18,23] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z348,(R (zp true [11,14] [16] 1 0 (by decide)) u76 76),(zp false [23,51,54] [] 0 0 (by decide)),Z348⟩,⟨Z1475,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u76 76) u96 96),Z1475,Z1475⟩,⟨bk109.2.1.1.2.2.2,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u124 (R u92 Z3098 92) 124),(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [26,37] [32] 0 1 (by decide)) u91 91),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1807,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1807,Z1807⟩,⟨Z2522,(zp true [41,47,55] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3324,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z992,(zp true [37,61] [32] 0 1 (by decide)),Z992,Z992⟩,⟨(R Z1993 u70 70),(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2748,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2748,Z2748⟩,⟨Z3559,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 35 1 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨(R u87 Z1083 87),(zp true [47,55] [32] 0 1 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2051,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),Z2051,Z2051⟩,⟨Z2776,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2776,Z2776⟩⟩,⟨⟨(R Z190 u84 84),(zb 61 4 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R Z190 u84 84)⟩,⟨Z1217,(zp true [7,28,41] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u91 91) u96 96),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2885,(zp false [3,23,51] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨Z388,(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z388⟩,⟨Z1573,(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),Z1573,Z1573⟩,⟨bk109.2.1.2.2.1,(R (zp true [31,61,62] [] 0 0 (by decide)) u96 96),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u64 Z3169 64),(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [28,61] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1873,(zp true [14,28,55] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3395,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 41 1 (by decide)),(zp false [17,23,33] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1109,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u76 76) u91 91),Z1109,Z1109⟩,⟨Z2067,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z2067,Z2067⟩,⟨(R Z2812 u23 23),(zp false [3,6,20] [] 0 0 (by decide)),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z268 u14 14),(R (zp true [7,26] [32] 0 1 (by decide)) u91 91),(zp false [20,30,51] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨(R Z1275 u26 26),(zp true [7,35,47] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [28,31,55] [] 0 0 (by decide)) u96 96),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2963,(zp false [3,30,53] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨Z455,(zp true [14,62] [32] 0 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z455⟩,⟨(R u64 Z1629 64),(R (R (zp true [11,31,38] [] 0 0 (by decide)) u76 76) u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2479,(zp true [35,47,61] [] 0 0 (by decide)),Z2479,Z2479⟩,⟨(R u64 Z3220 64),(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk45.1.1.2.2.2.2,(zp true [14,37,61] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2628,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z2628,Z2628⟩,⟨Z3467,(zp false [9,17,18] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 47 4 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R (R Z1147 u70 70) u94 94),(zp true [7,14,37] [] 0 0 (by decide)),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2088,(zp true [21,35,38] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨(R u87 Z2833 87),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z330,(zp true [7,47] [16] 1 0 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),Z330⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [7,41,55] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp true [28,47,61] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨(R u90 Z2991 90),(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [21,38] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1769,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Z1769,Z1769⟩,⟨bk113.1.1.1.1.2.2,(zp true [37,47,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R u64 Z3278 64),(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u90 Z927 90),(zp true [35,47] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1964,(R (zp true [19,21,35] [] 0 0 (by decide)) u84 84),Z1964,Z1964⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3521,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 54 1 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.1⟩,⟨(R u87 Z1190 87),(zp true [7,21,28] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [21,47,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 Z2854 64),(zp false [3,18,39] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z357,(R (R (zp true [11,31] [16] 1 0 (by decide)) u76 76) u96 96),(zp false [24,30,53] [] 0 0 (by decide)),Z357⟩,⟨Z1507,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z1507,Z1507⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [31,37,61] [] 0 0 (by decide)) u96 96),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [26,55] [32] 0 1 (by decide)) u91 91),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨bk107.1.1.2.2.2.2,(zp true [14,21,28] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.1.2.1,(zp true [41,55,62] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3339,(zp false [6,17,20] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z999,(zp true [38,41] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z2006,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u96 96),Z2006,Z2006⟩,⟨Z2755,(zp false [23,39] [40] 0 0 (by decide)),Z2755,Z2755⟩,⟨Z3601,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 37 0 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1097,(zp true [47,62] [32] 0 1 (by decide)),Z1097,Z1097⟩,⟨Z2055,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z2055,Z2055⟩,⟨Z2780,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z2780,Z2780⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 63 0 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1221,(zp true [7,28,62] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [26,41,55] [] 0 0 (by decide)) u91 91),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z2890 u128 128),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z398,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z398⟩,⟨Z1579,(R (R (R (zp true [11,26,31] [] 0 0 (by decide)) u76 76) u91 91) u96 96),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp true [35,37,55] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3176,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z3176,Z3176⟩⟩,⟨⟨Z752,(zp true [28,62] [32] 0 1 (by decide)),Z752,Z752⟩,⟨Z1877,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1877,Z1877⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3418,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 42 0 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1113,(R (zp true [7,11,38] [] 0 0 (by decide)) u76 76),Z1113,Z1113⟩,⟨Z2076,(zp true [21,28,47] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R u87 Z2817 87),(zp false [3,6,33] [] 0 0 (by decide)),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z272 u14 14),(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(zp false [20,39,51] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨(R u90 Z1287 90),(zp true [7,37,38] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2241 107),(zp true [28,35,55] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2973 124),(zp false [3,33,51] [] 0 0 (by decide)),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z481 u14 14),(R (R (zp true [19,31] [16] 1 0 (by decide)) u84 84) u96 96),(zp false [39,53,57] [] 0 0 (by decide)),(R Z481 u14 14)⟩,⟨Z1678,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u76 76) u96 96),Z1678,Z1678⟩,⟨(R Z2485 u128 128),(zp true [35,61,62] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3255,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),Z3255,Z3255⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [31,61] [16] 1 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk109.1.1.2.1.2,(zp true [14,41,55] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2653 u60 60),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3493,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,(zb 48 2 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),Z88⟩,⟨(R u87 Z1178 87),(zp true [7,14,61] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2092,(zp true [21,35,61] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨(R u64 Z2842 64),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u87 Z334 87),(zp true [7,55] [32] 0 0 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),(R u87 Z334 87)⟩,⟨(R Z1383 u28 28),(zp true [7,47,61] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.1.2.1.2.2.2,(zp true [28,61,62] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [21,61] [16] 1 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1779,(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),Z1779,Z1779⟩,⟨bk113.1.1.2.1.2.1,(zp true [38,41,61] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R u64 (R Z3287 u60 60) 64),(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩,⟨⟨Z936,(zp true [35,61] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1972,(R (zp true [19,21,47] [] 0 0 (by decide)) u84 84),Z1972,Z1972⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3545,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z146,(zb 55 2 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z146⟩,⟨(R u87 Z1194 87),(zp true [7,21,38] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2175,(zp true [21,61,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2859,(zp false [3,20,23] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z365,(R (zp true [11,38] [16] 1 0 (by decide)) u76 76),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z365⟩,⟨(R Z1515 u94 94),(R (R (zp true [11,19,35] [] 0 0 (by decide)) u76 76) u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2328 109),(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk109.2.2.2.1.2.2,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1837,(zp true [14,21,55] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.1.2.2.2.2.2,(zp true [47,61,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3373,(zp false [6,17,53] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨Z1008,(zp true [38,55] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z2020,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u96 96),Z2020,Z2020⟩,⟨Z2760,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2760,Z2760⟩,⟨Z3614,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 37 5 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1101,(zp true [55,62] [32] 0 1 (by decide)),Z1101,Z1101⟩,⟨Z2059,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z2059,Z2059⟩,⟨Z2784,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z2784,Z2784⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [62] [16,32] 0 1 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.2⟩,⟨(R Z1225 u23 23),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [26,55,61] [] 0 0 (by decide)) u91 91),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk49.2.2.2.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z403 u70 70),(zp true [14,41] [16] 1 0 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),(R Z403 u70 70)⟩,⟨Z1588,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u76 76) u96 96),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [35,38,47] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R Z3205 u128 128),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z772,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z772,Z772⟩,⟨Z1884,(R (zp true [14,31,61] [] 0 0 (by decide)) u96 96),Z1884,Z1884⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3436,(zp false [6,30,53] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 42 5 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.1⟩,⟨Z1125,(R (zp true [7,11,61] [] 0 0 (by decide)) u76 76),Z1125,Z1125⟩,⟨Z2080,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z2080,Z2080⟩,⟨Z2821,(zp false [3,6,54] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z305,(zp true [7,37] [16] 1 0 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Z305⟩,⟨(R u92 (R u90 Z1337 90) 92),(zp true [7,37,61] [] 0 0 (by decide)),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨bk43.2.1.2.1.1,(zp true [28,37,61] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u90 Z2979 90),(zp false [3,39,53] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [19,55] [16] 1 0 (by decide)) u84 84),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.1.2.2.1,(zp true [37,38,61] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R Z3262 u128 128),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z883,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Z883,Z883⟩,⟨Z1943,(zp true [14,47,61] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u124 Z2662 124),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3500,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 51 4 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨(R u87 Z1182 87),(R (R (zp true [7,19,31] [] 0 0 (by decide)) u84 84) u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2096,(zp true [21,37,62] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨Z2846,(zp false [3,17,51] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z342 87),(zp true [7,61] [32] 0 1 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),(R u87 Z342 87)⟩,⟨Z1468,(zp true [7,61,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [26,28] [32] 0 1 (by decide)) u91 91),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1784,(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),Z1784,Z1784⟩,⟨bk113.1.1.2.2.2.1,(zp true [38,47,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3319,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z3319,Z3319⟩⟩,⟨⟨(R Z962 u23 23),(zp true [37,38] [32] 0 1 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1986,(R (R (R (zp true [19,26,31] [] 0 0 (by decide)) u84 84) u91 91) u96 96),Z1986,Z1986⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3551,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z159,(zb 57 4 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),Z159⟩,⟨(R u87 Z1199 87),(zp true [7,21,62] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2201,(R (zp true [26,28,61] [] 0 0 (by decide)) u91 91),Z2201,Z2201⟩,⟨Z2869,(zp false [3,20,39] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [11,55] [16] 1 0 (by decide)) u76 76),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R Z375 u16 16)⟩,⟨Z1523,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84),Z1523,Z1523⟩,⟨bk45.2.2.1.1.2.2,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(zp true [28,37] [32] 0 1 (by decide)),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1856,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z1856,Z1856⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,23] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3382,(zp false [6,20,39] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R Z1064 u23 23),(zp true [38,61] [32] 0 1 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2032,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z2032,Z2032⟩,⟨Z2768,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2768,Z2768⟩,⟨Z3632,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 33 5 (by decide)),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.1⟩,⟨(R u87 Z1071 87),(zp true [41,62] [16] 1 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2048,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),Z2048,Z2048⟩,⟨Z2773,(zp false [30,54] [40] 1 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z174,(m.conC 1 (by decide)),(zp false [18,39,57] [] 0 0 (by decide)),Z174⟩,⟨Z1214,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z1214,Z1214⟩,⟨Z2206,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u91 91) u96 96),Z2206,Z2206⟩,⟨Z2878,(zp false [3,23,30] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z385,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z385⟩,⟨(R (R Z1544 u14 14) u26 26),(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.2.1.2.2.2.2,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3153,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z3153,Z3153⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(zp true [28,47] [32] 0 1 (by decide)),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1864,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1864,Z1864⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u70 70),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3392,(zp false [6,23,39] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 5 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1106,(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),Z1106,Z1106⟩,⟨Z2064,(R (zp true [21,26,47] [] 0 0 (by decide)) u91 91),Z2064,Z2064⟩,⟨(R Z2809 u23 23),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z251,(zp true [7,14] [32] 0 1 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z251⟩,⟨Z1243,(zp true [7,35,37] [] 0 0 (by decide)),Z1243,Z1243⟩,⟨bk107.1.2.2.1.1,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2942,(zp false [3,30,33] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,61] [16] 1 0 (by decide)),(zp false [33,39,54] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨(R u87 Z1618 87),(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [35,41,61] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R u78 Z807 78),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1889,(zp true [14,35,62] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3463,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 47 1 (by decide)),(zp false [17,30,33] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R Z1144 u70 70),(zp true [7,14,28] [] 0 0 (by decide)),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2085,(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),Z2085,Z2085⟩,⟨Z2830,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z323 u23 23),(zp true [7,38] [32] 0 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R Z323 u23 23)⟩,⟨(R u92 (R u90 Z1348 90) 92),(zp true [7,38,61] [] 0 0 (by decide)),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨bk107.2.1.2.1.2.1,(zp true [28,41,55] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u124 (R u90 Z2988 90) 124),(zp false [3,53,54] [] 0 0 (by decide)),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [21,28] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1755,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),Z1755,Z1755⟩,⟨bk113.1.1.1.2.1,(zp true [37,41,62] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R u64 Z3272 64),(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z907 u26 26),(zp true [35,38] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1959,(R (R (zp true [19,21,26] [] 0 0 (by decide)) u84 84) u91 91),Z1959,Z1959⟩,⟨(R Z2677 u84 84),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3512,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 53 4 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R u87 Z1187 87),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2101,(zp true [21,41,61] [] 0 0 (by decide)),Z2101,Z2101⟩,⟨(R u64 Z2851 64),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z353,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(zp false [23,53,54] [] 0 0 (by decide)),Z353⟩,⟨Z1477,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1477,Z1477⟩,⟨bk109.2.1.1.1.2,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u70 70),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [26,47] [16] 1 0 (by decide)) u91 91),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.2.2,(zp true [41,47,61] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3325,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z3325,Z3325⟩⟩,⟨⟨Z993,(zp true [37,62] [16] 1 0 (by decide)),Z993,Z993⟩,⟨(R Z1994 u70 70),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2749,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2749,Z2749⟩,⟨Z3572,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 35 2 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1093,(zp true [47,61] [16] 1 0 (by decide)),Z1093,Z1093⟩,⟨Z2052,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z2052,Z2052⟩,⟨Z2777,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z2777,Z2777⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(m.conC 6 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),(R (R Z191 u76 76) u84 84)⟩,⟨Z1218,(zp true [7,28,47] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨bk43.1.2.2.1.1,(R (zp true [26,35,62] [] 0 0 (by decide)) u91 91),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R Z2887 u128 128),(zp false [3,23,53] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z389,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z389⟩,⟨Z1575,(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76),Z1575,Z1575⟩,⟨bk109.2.1.2.2.2.1,(zp true [35,37,38] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R u64 Z3171 64),(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [28,62] [16] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1874,(zp true [14,28,62] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2574,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z2574,Z2574⟩,⟨Z3399,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 41 2 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1110,(R (zp true [7,11,28] [] 0 0 (by decide)) u76 76),Z1110,Z1110⟩,⟨Z2068,(zp true [21,28,35] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨(R Z2813 u23 23),(zp false [3,6,23] [] 0 0 (by decide)),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z269 u14 14),(zp true [7,28] [16] 1 0 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨(R Z1276 u26 26),(zp true [7,35,55] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [28,31,61] [] 0 0 (by decide)) u96 96),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R Z2968 u26 26) u60 60),(zp false [3,30,54] [] 0 0 (by decide)),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨Z459,(R (zp true [19,21] [16] 1 0 (by decide)) u84 84),(zp false [39,51,54] [] 0 0 (by decide)),Z459⟩,⟨(R u64 Z1634 64),(R (R (zp true [11,31,41] [] 0 0 (by decide)) u76 76) u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2482 u128 128),(zp true [35,47,62] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3237,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z3237,Z3237⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk45.1.1.2.2.2.1,(zp true [14,37,62] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2647,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2647,Z2647⟩,⟨Z3488,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 10 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R u87 Z1175 87),(zp true [7,14,38] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2089,(zp true [21,35,41] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z2834,(zp false [3,17,18] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z331,(zp true [7,47] [32] 0 0 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),Z331⟩,⟨Z1371,(zp true [7,41,61] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp true [28,47,62] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [21,38] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1771,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z1771,Z1771⟩,⟨bk113.1.1.1.1.2.1,(zp true [37,55,61] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R u64 Z3279 64),(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z928,(zp true [35,55] [16] 1 0 (by decide)),Z928,Z928⟩,⟨Z1965,(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),Z1965,Z1965⟩,⟨bk49.2.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3522,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 54 2 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.2⟩,⟨(R u87 Z1191 87),(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [21,47,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z2855 64),(zp false [3,18,51] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z359,(R (R (zp true [11,31] [32] 0 1 (by decide)) u76 76) u96 96),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z359⟩,⟨Z1510,(R (R (zp true [11,19,21] [] 0 0 (by decide)) u76 76) u84 84),Z1510,Z1510⟩,⟨bk109.1.2.1.2.1,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [26,62] [16] 1 0 (by decide)) u91 91),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.1,(zp true [41,61,62] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3351,(zp false [6,17,23] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z1001,(zp true [38,47] [16] 1 0 (by decide)),Z1001,Z1001⟩,⟨Z2012,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96),Z2012,Z2012⟩,⟨Z2756,(zp false [23,51] [40] 1 0 (by decide)),Z2756,Z2756⟩,⟨Z3602,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 37 1 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1098,(zp true [55,61] [16] 1 0 (by decide)),Z1098,Z1098⟩,⟨Z2056,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),Z2056,Z2056⟩,⟨Z2781,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2781,Z2781⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 63 1 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨(R Z1222 u23 23),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2225 43),(R (zp true [26,47,55] [] 0 0 (by decide)) u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2891 u128 128),(zp false [3,24,53] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z399,(zp true [14,37] [16] 1 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z399⟩,⟨Z1582,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u76 76) u91 91),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp true [35,37,61] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3183,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),Z3183,Z3183⟩⟩,⟨⟨Z755,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z755,Z755⟩,⟨Z1879,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1879,Z1879⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3432,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 42 1 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.1⟩,⟨Z1114,(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),Z1114,Z1114⟩,⟨Z2077,(zp true [21,28,55] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2818,(zp false [3,6,39] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨(R Z273 u14 14),(R (zp true [7,31] [32] 0 0 (by decide)) u96 96),(zp false [20,39,53] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨(R Z1306 u91 91),(zp true [7,37,41] [] 0 0 (by decide)),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2242,(zp true [28,35,61] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u124 Z2975 124),(zp false [3,33,53] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (zp true [19,31] [32] 0 1 (by decide)) u84 84) u96 96),(zp false [51,53,54] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u76 76) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2486 u128 128),(zp true [37,38,41] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3258 u128 128),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [31,61] [32] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk109.1.1.2.2.2.2,(zp true [14,41,61] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2654 u60 60),(zp false [17,20] [40] 1 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3495,(zp false [9,23,39] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 48 4 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R u87 Z1179 87),(zp true [7,14,62] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2093,(zp true [21,35,62] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z2843,(zp false [3,17,30] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u87 Z336 87),(zp true [7,55] [32] 0 1 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),(R u87 Z336 87)⟩,⟨(R Z1385 u28 28),(zp true [7,47,62] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.1.2.1.2.1,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [21,61] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1780,(R (zp true [11,47,61] [] 0 0 (by decide)) u76 76),Z1780,Z1780⟩,⟨bk113.1.1.2.1.1,(zp true [38,41,62] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R u64 (R Z3290 u60 60) 64),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨(R Z957 u23 23),(zp true [35,62] [16] 1 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1975,(R (zp true [19,21,55] [] 0 0 (by decide)) u84 84),Z1975,Z1975⟩,⟨bk113.2.2.1.1.1,(zp false [20,33] [40] 1 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3546,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z148,(m.conC 9 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z148⟩,⟨(R u87 Z1195 87),(zp true [7,21,47] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2176,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u91 91) u96 96),Z2176,Z2176⟩,⟨(R u64 Z2860 64),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z366,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z366⟩,⟨(R Z1516 u94 94),(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2329,(R (zp true [31,38,61] [] 0 0 (by decide)) u96 96),Z2329,Z2329⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [28,35] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1849,(zp true [14,21,61] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk49.1.2.2.2.2.1,(zp true [55,61,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3375,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R Z1010 u28 28),(zp true [38,61] [16] 0 0 (by decide)),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z2021,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u84 84) u96 96),Z2021,Z2021⟩,⟨Z2762,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z2762,Z2762⟩,⟨Z3616,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 38 0 (by decide)),(zp false [17,20,33] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1102,(zp true [61,62] [16] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z2060,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z2060,Z2060⟩,⟨Z2785,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z2785,Z2785⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [7,11] [16] 1 0 (by decide)) u76 76),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk65.2.2.2.1.1⟩,⟨(R Z1226 u23 23),(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨bk107.2.1.1.1.1,(R (zp true [26,55,62] [] 0 0 (by decide)) u91 91),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z405 u70 70),(zp true [14,41] [32] 0 1 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),(R Z405 u70 70)⟩,⟨Z1591,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [35,38,55] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z773,(R (zp true [31,38] [16] 0 0 (by decide)) u96 96),Z773,Z773⟩,⟨Z1885,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,⟨bk113.2.1.2.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3437,(zp false [6,30,54] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 44 0 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.2⟩,⟨Z1128,(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),Z1128,Z1128⟩,⟨Z2081,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z2081,Z2081⟩,⟨(R u87 Z2822 87),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z309,(zp true [7,37] [32] 0 0 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z309⟩,⟨(R u90 Z1341 90),(zp true [7,37,62] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.2.1.2.2.2.1,(zp true [28,37,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u124 Z2983 124),(zp false [3,39,54] [] 0 0 (by decide)),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.2.1.2.1,(zp true [37,38,62] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3263,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z3263,Z3263⟩⟩,⟨⟨Z899,(R (zp true [31,62] [32] 0 0 (by decide)) u96 96),Z899,Z899⟩,⟨Z1947,(zp true [14,47,62] [] 0 0 (by decide)),Z1947,Z1947⟩,⟨(R u124 Z2665 124),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3501,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 51 5 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨(R u87 Z1183 87),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2097,(zp true [21,38,55] [] 0 0 (by decide)),Z2097,Z2097⟩,⟨Z2847,(zp false [3,17,53] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z343 87),(zp true [7,62] [16] 1 0 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),(R u87 Z343 87)⟩,⟨Z1471,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),Z1471,Z1471⟩,⟨bk109.1.2.2.2.1,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (zp true [26,31] [16] 1 0 (by decide)) u91 91) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [11,61,62] [] 0 0 (by decide)) u76 76),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.1.2.2,(zp true [38,55,61] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3321,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u87 Z981 87),(zp true [37,41] [32] 0 1 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1990,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u84 84) u91 91),Z1990,Z1990⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3553,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z160,(zb 57 5 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),Z160⟩,⟨(R u87 Z1200 87),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u91 91) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2202,(R (zp true [26,28,62] [] 0 0 (by decide)) u91 91),Z2202,Z2202⟩,⟨Z2870,(zp false [3,20,51] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z377 u16 16)⟩,⟨Z1528,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u76 76) u84 84),Z1528,Z1528⟩,⟨bk45.2.1.2.2.1,(R (zp true [31,41,61] [] 0 0 (by decide)) u96 96),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(zp true [28,38] [16] 1 0 (by decide)),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1858,(R (zp true [14,26,47] [] 0 0 (by decide)) u91 91),Z1858,Z1858⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3384,(zp false [6,20,53] [] 0 0 (by decide)),Z3384,Z3384⟩⟩,⟨⟨(R Z1065 u23 23),(zp true [38,62] [32] 0 1 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2043,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z2043,Z2043⟩,⟨Z2769,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2769,Z2769⟩,⟨Z3633,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 34 5 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R u87 Z1072 87),(zp true [41,62] [32] 0 1 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2049,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z2049,Z2049⟩,⟨Z2774,(zp false [30,57] [46] 0 1 (by decide)),Z2774,Z2774⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(zb 61 1 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),(R (R Z188 u76 76) u84 84)⟩,⟨Z1215,(zp true [7,28,35] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u91 91) u96 96),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2879,(zp false [3,23,33] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨Z386,(zp true [14,21] [16] 1 0 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z386⟩,⟨(R (R Z1545 u14 14) u26 26),(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.2.2.1.1.2,(R (zp true [31,55,61] [] 0 0 (by decide)) u96 96),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3158,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z3158,Z3158⟩⟩,⟨⟨Z724,(zp true [28,55] [16] 1 0 (by decide)),Z724,Z724⟩,⟨Z1866,(zp true [14,28,35] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3393,(zp false [6,24,39] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 39 1 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z1107,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u76 76) u84 84),Z1107,Z1107⟩,⟨Z2065,(R (zp true [21,26,61] [] 0 0 (by decide)) u91 91),Z2065,Z2065⟩,⟨(R Z2810 u23 23),(zp false [3,6,17] [] 0 0 (by decide)),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z260,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z260⟩,⟨(R (R Z1253 u84 84) u96 96),(zp true [7,35,38] [] 0 0 (by decide)),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2946,(zp false [3,30,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,61] [32] 0 1 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R (zp true [11,31,35] [] 0 0 (by decide)) u76 76) u96 96),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨Z2435,(zp true [35,41,62] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3211,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z818 78),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1890,(zp true [14,37,41] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3464,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 47 2 (by decide)),(zp false [17,30,39] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R (R Z1145 u70 70) u94 94),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2086,(R (zp true [21,31,61] [] 0 0 (by decide)) u96 96),Z2086,Z2086⟩,⟨(R u87 Z2831 87),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z326 u23 23),(zp true [7,41] [16] 1 0 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R Z326 u23 23)⟩,⟨(R u92 (R u90 Z1349 90) 92),(zp true [7,38,62] [] 0 0 (by decide)),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp true [28,41,62] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z2989,(zp false [3,53,57] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1756,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1756,Z1756⟩,⟨bk113.1.1.1.2.2.1,(zp true [37,47,55] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R u64 Z3273 64),(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z908 u26 26),(zp true [35,41] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1961,(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),Z1961,Z1961⟩,⟨Z2681,(zp false [18,30] [46] 0 1 (by decide)),Z2681,Z2681⟩,⟨Z3517,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 53 5 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u87 Z1188 87),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [21,41,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2852,(zp false [3,18,30] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z354,(R (R (zp true [11,26] [32] 0 1 (by decide)) u76 76) u91 91),(zp false [23,53,57] [] 0 0 (by decide)),Z354⟩,⟨Z1503,(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),Z1503,Z1503⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3105,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [26,47] [32] 0 1 (by decide)) u91 91),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.1,(zp true [41,47,62] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3326,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z3326,Z3326⟩⟩,⟨⟨Z995,(zp true [37,62] [32] 0 1 (by decide)),Z995,Z995⟩,⟨(R Z1995 u70 70),(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2750,(zp false [23,30] [46] 0 0 (by decide)),Z2750,Z2750⟩,⟨Z3575,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 35 3 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z1095,(zp true [47,61] [32] 0 1 (by decide)),Z1095,Z1095⟩,⟨Z2053,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),Z2053,Z2053⟩,⟨Z2778,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u70 70),Z2778,Z2778⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(zb 62 2 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),(R (R Z192 u76 76) u84 84)⟩,⟨Z1219,(zp true [7,28,55] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [26,37,41] [] 0 0 (by decide)) u91 91),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z2888 u128 128),(zp false [3,23,54] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z396,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z396⟩,⟨Z1576,(R (zp true [11,21,61] [] 0 0 (by decide)) u76 76),Z1576,Z1576⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp true [35,37,41] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3173 64),(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [28,62] [16] 1 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1875,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1875,Z1875⟩,⟨Z2575,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z2575,Z2575⟩,⟨Z3412,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 41 3 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1111,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u76 76) u96 96),Z1111,Z1111⟩,⟨Z2069,(zp true [21,28,37] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2815,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2815,Z2815⟩⟩,⟨⟨Z270,(zp true [7,28] [32] 0 1 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),Z270⟩,⟨(R Z1279 u26 26),(zp true [7,35,61] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z2971 u26 26),(zp false [3,30,57] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z463,(R (zp true [19,21] [32] 0 1 (by decide)) u84 84),(zp false [39,51,57] [] 0 0 (by decide)),Z463⟩,⟨(R u64 Z1640 64),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u76 76) u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2483,(zp true [35,55,61] [] 0 0 (by decide)),Z2483,Z2483⟩,⟨Z3248,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z3248,Z3248⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk109.1.1.2.1.1,(zp true [14,38,61] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2650 u60 60),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3489,(zp false [9,20,23] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 47 5 (by decide)),(zp false [17,33,51] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R u87 Z1176 87),(zp true [7,14,41] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2090,(zp true [21,35,47] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z2840,(zp false [3,17,20] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u87 Z332 87),(zp true [7,47] [32] 0 1 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),(R u87 Z332 87)⟩,⟨(R Z1381 u28 28),(zp true [7,41,62] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.1.2.2.2.1,(zp true [28,55,61] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(zp true [21,47] [16] 1 0 (by decide)),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1774,(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),Z1774,Z1774⟩,⟨bk113.1.1.2.1.2.2,(zp true [37,55,62] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R u64 Z3280 64),(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u90 Z929 90),(zp true [35,55] [32] 0 1 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1967,(R (zp true [19,21,38] [] 0 0 (by decide)) u84 84),Z1967,Z1967⟩,⟨bk113.2.2.1.2.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3524,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,(m.conC 3 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z139⟩,⟨(R u87 Z1192 87),(zp true [7,21,35] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [21,55,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u64 Z2857 64),(zp false [3,18,53] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z360,(R (zp true [11,37] [16] 1 0 (by decide)) u76 76),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z360⟩,⟨(R Z1513 u94 94),(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.1.2.1.1.2,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk45.2.2.1.2.2.2,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u70 70),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [26,62] [32] 0 1 (by decide)) u91 91),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨bk107.1.2.1.1.1,(zp true [14,21,41] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.2.1.2.2,(zp true [47,55,61] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3357,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z1002,(zp true [38,47] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨Z2017,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),Z2017,Z2017⟩,⟨Z2757,(zp false [23,57] [46] 0 1 (by decide)),Z2757,Z2757⟩,⟨Z3604,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 37 2 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1099,(zp true [55,61] [32] 0 1 (by decide)),Z1099,Z1099⟩,⟨Z2057,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z2057,Z2057⟩,⟨Z2782,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),Z2782,Z2782⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7] [16,32] 1 0 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R Z1223 u23 23),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [26,47,61] [] 0 0 (by decide)) u91 91),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z2892 u128 128),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z400 u70 70),(zp true [14,37] [32] 0 1 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R Z400 u70 70)⟩,⟨Z1584,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u91 91),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [35,37,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3189,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z3189,Z3189⟩⟩,⟨⟨Z756,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z756,Z756⟩,⟨Z1882,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1882,Z1882⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3433,(zp false [6,30,39] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 42 2 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z1115,(R (zp true [7,11,47] [] 0 0 (by decide)) u76 76),Z1115,Z1115⟩,⟨Z2078,(zp true [21,28,61] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z2819,(zp false [3,6,51] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z300,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(zp false [20,51,53] [] 0 0 (by decide)),Z300⟩,⟨(R u92 (R u90 Z1335 90) 92),(zp true [7,37,47] [] 0 0 (by decide)),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨bk43.2.1.2.1.2.2,(zp true [28,35,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u124 (R u90 Z2976 90) 124),(zp false [3,33,54] [] 0 0 (by decide)),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.1.1.1.2.2,(zp true [37,38,47] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R Z3260 u128 128),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [31,61] [32] 0 1 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk109.1.1.2.2.2.1,(zp true [14,41,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u124 Z2659 124),(zp false [17,23] [40] 1 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3496,(zp false [9,23,53] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 51 0 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u87 Z1180 87),(R (zp true [7,19,21] [] 0 0 (by decide)) u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2094,(zp true [21,37,47] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨Z2844,(zp false [3,17,33] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u87 Z340 87),(zp true [7,61] [16] 1 0 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),(R u87 Z340 87)⟩,⟨Z1466,(zp true [7,55,61] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk107.2.2.2.1.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [21,62] [16] 1 0 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1781,(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),Z1781,Z1781⟩,⟨bk113.1.2.1.1.1,(zp true [38,47,55] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3317,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),Z3317,Z3317⟩⟩,⟨⟨(R Z958 u23 23),(zp true [35,62] [32] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1981,(R (zp true [19,21,61] [] 0 0 (by decide)) u84 84),Z1981,Z1981⟩,⟨bk113.2.2.2.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3547,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z156,(zb 57 0 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z156⟩,⟨(R u87 Z1197 87),(zp true [7,21,55] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2177,(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),Z2177,Z2177⟩,⟨Z2863,(zp false [3,20,30] [] 0 0 (by decide)),Z2863,Z2863⟩⟩,⟨⟨Z369,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z369⟩,⟨(R Z1517 u94 94),(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z698 78),(zp true [28,35] [32] 0 1 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1850,(zp true [14,21,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3378,(zp false [6,18,39] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨Z1042,(zp true [38,61] [16] 1 0 (by decide)),Z1042,Z1042⟩,⟨Z2026,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u84 84) u96 96),Z2026,Z2026⟩,⟨Z2763,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2763,Z2763⟩,⟨Z3618,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 38 1 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1103,(zp true [61,62] [16] 1 0 (by decide)),Z1103,Z1103⟩,⟨Z2061,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z2061,Z2061⟩,⟨Z2786,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2786,Z2786⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,11] [32] 0 0 (by decide)) u76 76),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1230 87),(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [26,61,62] [] 0 0 (by decide)) u91 91),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z406,(zp true [14,47] [32] 0 1 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),Z406⟩,⟨(R u87 Z1612 87),(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp true [35,38,61] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z774,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Z774,Z774⟩,⟨Z1886,(zp true [14,35,38] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.1.2.1.1,(zp false [6,30] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3439,(zp false [6,33,39] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 44 1 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.1⟩,⟨Z1134,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z1134,Z1134⟩,⟨Z2082,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z2082,Z2082⟩,⟨(R u87 Z2823 87),(zp false [3,9,30] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z315,(zp true [7,37] [32] 0 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z315⟩,⟨(R u90 Z1342 90),(zp true [7,38,41] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.1.2.2.1.2,(zp true [28,38,55] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u124 Z2984 124),(zp false [3,39,57] [] 0 0 (by decide)),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1731,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1731,Z1731⟩,⟨bk49.1.1.2.1.2.2,(zp true [37,41,47] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u64 Z3266 64),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z904 u26 26),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1950,(zp true [14,55,61] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨Z2666,(zp false [17,30] [46] 0 1 (by decide)),Z2666,Z2666⟩,⟨Z3503,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 53 0 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R u87 Z1184 87),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2098,(zp true [21,38,61] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨(R u64 Z2848 64),(zp false [3,17,54] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u87 Z345 87),(zp true [7,62] [32] 0 0 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),(R u87 Z345 87)⟩,⟨Z1472,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z1472,Z1472⟩,⟨bk109.2.1.1.1.1,(R (zp true [31,35,61] [] 0 0 (by decide)) u96 96),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z618,(R (R (zp true [26,31] [32] 0 1 (by decide)) u91 91) u96 96),Z618,Z618⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [14,19,21] [] 0 0 (by decide)) u84 84),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.1.1.1.1,(zp true [38,55,62] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3322,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(zp true [37,47] [32] 0 1 (by decide)),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R Z1991 u70 70),(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u91 91),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3555,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z161,(m.conC 2 (by decide)),(zp false [18,30,57] [] 0 0 (by decide)),Z161⟩,⟨Z1201,(R (zp true [7,26,41] [] 0 0 (by decide)) u91 91),Z1201,Z1201⟩,⟨Z2203,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u91 91) u96 96),Z2203,Z2203⟩,⟨Z2872,(zp false [3,20,53] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [11,61] [16] 1 0 (by decide)) u76 76),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R Z378 u16 16)⟩,⟨Z1534,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u76 76) u91 91),Z1534,Z1534⟩,⟨bk45.2.1.2.2.2.1,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(zp true [28,38] [32] 0 1 (by decide)),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1859,(R (zp true [14,26,55] [] 0 0 (by decide)) u91 91),Z1859,Z1859⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3385,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z3385,Z3385⟩⟩,⟨⟨Z1067,(zp true [41,47] [32] 0 1 (by decide)),Z1067,Z1067⟩,⟨Z2044,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z2044,Z2044⟩,⟨Z2770,(zp false [30,39] [40] 0 0 (by decide)),Z2770,Z2770⟩,⟨Z3635,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 35 0 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u87 Z1082 87),(zp true [47,55] [16] 1 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2050,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z2050,Z2050⟩,⟨Z2775,(zp false [33,39] [46] 0 1 (by decide)),Z2775,Z2775⟩⟩,⟨⟨(R Z189 u76 76),(m.conC 7 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),(R Z189 u76 76)⟩,⟨Z1216,(zp true [7,28,38] [] 0 0 (by decide)),Z1216,Z1216⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u91 91) u96 96),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2882,(zp false [3,23,39] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z387,(zp true [14,21] [32] 0 1 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z387⟩,⟨Z1572,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3162 64),(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [28,55] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1870,(zp true [14,28,47] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3394,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 41 0 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1108,(R (zp true [7,11,21] [] 0 0 (by decide)) u76 76),Z1108,Z1108⟩,⟨Z2066,(R (zp true [21,26,62] [] 0 0 (by decide)) u91 91),Z2066,Z2066⟩,⟨(R Z2811 u23 23),(zp false [3,6,18] [] 0 0 (by decide)),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z263,(R (zp true [7,19] [32] 0 0 (by decide)) u84 84),(zp false [20,30,39] [] 0 0 (by decide)),Z263⟩,⟨Z1254,(zp true [7,35,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2952,(zp false [3,30,51] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,62] [16] 1 0 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1627,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u76 76) u96 96),Z1627,Z1627⟩,⟨(R Z2457 u16 16),(zp true [35,47,55] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3216 64),(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨bk45.1.1.2.2.1,(zp true [14,37,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2626,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2626,Z2626⟩,⟨Z3465,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 47 3 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R (R Z1146 u70 70) u94 94),(zp true [7,14,35] [] 0 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2087,(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),Z2087,Z2087⟩,⟨(R u87 Z2832 87),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z329 87),(zp true [7,41] [32] 0 1 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u87 Z329 87)⟩,⟨(R u90 Z1353 90),(zp true [7,41,47] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.2.1.2.2.2.1,(zp true [28,47,55] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u90 Z2990 90),(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1768,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1768,Z1768⟩,⟨bk113.1.1.1.2.2.2,(zp true [37,47,61] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R u64 Z3274 64),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u90 Z926 90),(zp true [35,47] [16] 1 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1962,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u84 84) u96 96),Z1962,Z1962⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3519,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 54 0 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u87 Z1189 87),(R (zp true [7,21,26] [] 0 0 (by decide)) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [21,47,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2853,(zp false [3,18,33] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z356,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z356⟩,⟨Z1506,(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),Z1506,Z1506⟩,⟨bk109.1.2.2.1.1,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [26,55] [16] 1 0 (by decide)) u91 91),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [14,21,26] [] 0 0 (by decide)) u91 91),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.1.2.2.1,(zp true [41,55,61] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3328,(zp false [6,17,18] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z996,(zp true [38,41] [16] 1 0 (by decide)),Z996,Z996⟩,⟨Z1996,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z1996,Z1996⟩,⟨Z2754,(zp false [23,30] [46] 0 1 (by decide)),Z2754,Z2754⟩,⟨Z3598,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 35 5 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1096,(zp true [47,62] [16] 1 0 (by decide)),Z1096,Z1096⟩,⟨Z2054,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z2054,Z2054⟩,⟨Z2779,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z2779,Z2779⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(zb 62 5 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),(R (R Z193 u76 76) u84 84)⟩,⟨Z1220,(zp true [7,28,61] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [26,38,61] [] 0 0 (by decide)) u91 91),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2889,(zp false [3,24,30] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨Z397,(zp true [14,35] [16] 1 0 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z397⟩,⟨Z1578,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z1578,Z1578⟩,⟨bk109.2.1.2.1.2,(zp true [35,37,47] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨(R u64 Z3174 64),(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z750,(zp true [28,62] [32] 0 0 (by decide)),Z750,Z750⟩,⟨Z1876,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1876,Z1876⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3417,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,(zb 41 5 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),Z35⟩,⟨Z1112,(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),Z1112,Z1112⟩,⟨Z2072,(zp true [21,28,38] [] 0 0 (by decide)),Z2072,Z2072⟩,⟨Z2816,(zp false [3,6,30] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R Z271 u14 14),(R (zp true [7,31] [16] 0 0 (by decide)) u96 96),(zp false [20,33,51] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨(R u90 Z1286 90),(zp true [7,35,62] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.2.1.1.2.1.2,(zp true [28,35,47] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R Z2972 u26 26) u60 60),(zp false [3,33,39] [] 0 0 (by decide)),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z474,(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),(zp false [39,53,54] [] 0 0 (by decide)),Z474⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u76 76) u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R Z2484 u128 128),(zp true [35,55,62] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3252,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),Z3252,Z3252⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [31,61] [16] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk109.1.1.2.2.1,(zp true [14,38,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2651,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z2651,Z2651⟩,⟨Z3491,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 48 0 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R u87 Z1177 87),(zp true [7,14,55] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2091,(zp true [21,35,55] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨Z2841,(zp false [3,17,23] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z333,(zp true [7,55] [16] 1 0 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),Z333⟩,⟨(R Z1382 u28 28),(zp true [7,47,55] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.1.2.2.1.2.2,(zp true [28,55,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z567,(zp true [21,47] [32] 0 1 (by decide)),Z567,Z567⟩,⟨Z1778,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1778,Z1778⟩,⟨bk113.1.1.2.2.1,(zp true [37,61,62] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R u64 Z3284 64),(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z932 u84 84),(zp true [35,61] [16] 1 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1969,(R (zp true [19,21,41] [] 0 0 (by decide)) u84 84),Z1969,Z1969⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3525,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,(zb 54 5 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z141⟩,⟨(R u87 Z1193 87),(zp true [7,21,37] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,(zp true [21,55,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u64 Z2858 64),(zp false [3,18,54] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z363,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z363⟩,⟨(R Z1514 u94 94),(R (R (R (zp true [11,19,31] [] 0 0 (by decide)) u76 76) u84 84) u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.2.1.2.1.1,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk45.2.2.1.2.2.1,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u70 70),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1833,(zp true [14,21,47] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.1.2.2.1.2.1,(zp true [47,55,62] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3372,(zp false [6,17,30] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨Z1005,(zp true [38,55] [16] 1 0 (by decide)),Z1005,Z1005⟩,⟨Z2018,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u84 84) u96 96),Z2018,Z2018⟩,⟨Z2759,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2759,Z2759⟩,⟨Z3613,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 37 3 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨Z1100,(zp true [55,62] [16] 1 0 (by decide)),Z1100,Z1100⟩,⟨Z2058,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),Z2058,Z2058⟩,⟨Z2783,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),Z2783,Z2783⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [55] [16,32] 0 1 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R Z1224 u23 23),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [26,47,62] [] 0 0 (by decide)) u91 91),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2893,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z402 u70 70),(zp true [14,38] [32] 0 1 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),(R Z402 u70 70)⟩,⟨Z1585,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u76 76) u91 91),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [35,38,41] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3201,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z3201,Z3201⟩⟩,⟨⟨Z758,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),Z758,Z758⟩,⟨Z1883,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z1883,Z1883⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3434,(zp false [6,30,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 42 3 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.1⟩,⟨Z1122,(R (zp true [7,11,55] [] 0 0 (by decide)) u76 76),Z1122,Z1122⟩,⟨Z2079,(zp true [21,28,62] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R u87 Z2820 87),(zp false [3,6,53] [] 0 0 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z302,(zp true [7,35] [32] 0 0 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),Z302⟩,⟨(R u92 (R u90 Z1336 90) 92),(zp true [7,37,55] [] 0 0 (by decide)),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨bk43.2.1.2.1.2.1,(zp true [28,37,55] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2978,(zp false [3,39,51] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.1.2.1,(zp true [37,38,55] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R Z3261 u128 128),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [31,62] [16] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1939,(zp true [14,47,55] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2660,(zp false [17,23] [46] 0 1 (by decide)),Z2660,Z2660⟩,⟨Z3498,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 2 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u87 Z1181 87),(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2095,(zp true [21,37,61] [] 0 0 (by decide)),Z2095,Z2095⟩,⟨(R u64 Z2845 64),(zp false [3,17,39] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z341,(zp true [7,61] [32] 0 0 (by decide)),(zp false [23,33,57] [] 0 0 (by decide)),Z341⟩,⟨Z1467,(zp true [7,55,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z589 u28 28),(zp true [21,62] [32] 0 1 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1782,(R (zp true [11,55,61] [] 0 0 (by decide)) u76 76),Z1782,Z1782⟩,⟨bk113.1.1.2.2.2.2,(zp true [38,47,61] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3318,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z3318,Z3318⟩⟩,⟨⟨(R Z959 u23 23),(zp true [37,38] [16] 1 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1983,(R (zp true [19,21,62] [] 0 0 (by decide)) u84 84),Z1983,Z1983⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3550,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z158,(zb 57 3 (by decide)),(zp false [18,30,39] [] 0 0 (by decide)),Z158⟩,⟨(R u87 Z1198 87),(zp true [7,21,61] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2178,(R (zp true [26,28,55] [] 0 0 (by decide)) u91 91),Z2178,Z2178⟩,⟨Z2867,(zp false [3,20,33] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z372,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z372⟩,⟨Z1521,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u76 76) u84 84),Z1521,Z1521⟩,⟨bk45.2.2.1.1.1,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z710 78),(zp true [28,37] [16] 1 0 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1853,(R (zp true [14,26,28] [] 0 0 (by decide)) u91 91),Z1853,Z1853⟩,⟨bk113.1.2.2.1.1,(zp false [3,20] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3380,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R Z1063 u23 23),(zp true [38,61] [32] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2028,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u96 96),Z2028,Z2028⟩,⟨Z2764,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2764,Z2764⟩,⟨Z3620,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 38 2 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1104,(zp true [61,62] [32] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2062,(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),Z2062,Z2062⟩,⟨Z2787,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,14] [16] 1 0 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.1⟩,⟨(R u87 Z1231 87),(R (zp true [7,31,61] [] 0 0 (by decide)) u96 96),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,55] [16] 1 0 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R u87 Z1613 87),(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [35,38,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z776,(R (zp true [31,38] [32] 0 0 (by decide)) u96 96),Z776,Z776⟩,⟨Z1887,(zp true [14,35,55] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,39] [46] 0 1 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3460,(zp false [6,39,54] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 4 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨(R (R Z1142 u70 70) u94 94),(zp true [7,14,21] [] 0 0 (by decide)),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2083,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z2083,Z2083⟩,⟨Z2827,(zp false [3,9,39] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z318,(zp true [7,38] [16] 1 0 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z318⟩,⟨(R u90 Z1343 90),(zp true [7,38,47] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.2.1.1.2.2.1,(zp true [28,38,61] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u124 (R u90 Z2985 90) 124),(zp false [3,51,53] [] 0 0 (by decide)),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨Z512,(R (zp true [19,62] [16] 1 0 (by decide)) u84 84),Z512,Z512⟩,⟨Z1742,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1742,Z1742⟩,⟨bk49.1.1.2.2.2.2,(zp true [37,41,55] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R u64 Z3267 64),(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z905 u26 26),(zp true [35,37] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1955,(zp true [14,55,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u124 Z2668 124),(zp false [17,53] [40] 1 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3505,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 1 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u87 Z1185 87),(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2099,(zp true [21,38,62] [] 0 0 (by decide)),Z2099,Z2099⟩,⟨(R u64 Z2849 64),(zp false [3,18,20] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u87 Z346 87),(zp true [7,62] [32] 0 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),(R u87 Z346 87)⟩,⟨Z1473,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z1473,Z1473⟩,⟨bk109.1.2.2.1.2,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u124 (R u92 Z3094 92) 124),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [26,35] [32] 0 1 (by decide)) u91 91),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u113 Z2521 113),(zp true [38,61,62] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3323,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z3323,Z3323⟩⟩,⟨⟨Z990,(zp true [37,55] [32] 0 1 (by decide)),Z990,Z990⟩,⟨(R Z1992 u70 70),(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u96 96),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2734,(zp false [23,24] [46] 0 1 (by decide)),Z2734,Z2734⟩,⟨Z3557,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z162,(m.conC 8 (by decide)),(zp false [18,33,39] [] 0 0 (by decide)),Z162⟩,⟨Z1212,(R (zp true [7,26,55] [] 0 0 (by decide)) u91 91),Z1212,Z1212⟩,⟨Z2204,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u91 91) u96 96),Z2204,Z2204⟩,⟨Z2873,(zp false [3,20,54] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),(R Z379 u16 16)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk45.2.1.2.1.2.1,(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(zp true [28,41] [32] 0 1 (by decide)),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1862,(R (zp true [14,26,61] [] 0 0 (by decide)) u91 91),Z1862,Z1862⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3388,(zp false [6,23,30] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨(R Z1068 u23 23),(zp true [41,55] [16] 1 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2046,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z2046,Z2046⟩,⟨Z2771,(zp false [30,51] [40] 1 0 (by decide)),Z2771,Z2771⟩,⟨Z3637,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
