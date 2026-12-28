import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s28449 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 26218127406) (lf 3589) (lf 3589)) (node (lf 14107824649) (lf 11840973199390) (lf 14107824649) (lf 14107824649)) (node (lf 38467) (lf 27678252096) (lf 38467) (lf 38467)) (node (lf 33353319) (lf 8598065532402724) (lf 33353319) (lf 33353319))) (node (node (lf 5921439234722948) (lf 42793072) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14911036971) (lf 7189454224644136) (lf 14911036971) (lf 14911036971)) (node (lf 11759152057322510) (lf 14526160865322) (lf 11759152057322510) (lf 11759152057322510)) (node (lf 207141) (lf 8316592432643122) (lf 207141) (lf 207141))) (node (node (lf 47000211) (lf 7190138198191120) (lf 47000211) (lf 47000211)) (node (lf 30702131) (lf 12804941181996) (lf 30702131) (lf 30702131)) (node (lf 108187) (lf 6696731277808648) (lf 108187) (lf 108187)) (lf 213335)) (node (node (lf 21381065870) (lf 11840180475928) (lf 21381065870) (lf 21381065870)) (node (lf 33738816187) (lf 12806282834998) (lf 33738816187) (lf 33738816187)) (node (lf 61197993) (lf 16386939738124) (lf 61197993) (lf 61197993)) (lf 26210269200))) (node (node (node (lf 83603) (lf 26220231734) (lf 83603) (lf 83603)) (node (lf 87595) (lf 11978428406814) (lf 87595) (lf 87595)) (node (lf 8036632260609156) (lf 14595405162568) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 32831035) (lf 8175853332626470) (lf 32831035) (lf 32831035))) (node (node (lf 9432437527680004) (lf 7469551592681488) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 25681548943) (lf 12804388058152) (lf 25681548943) (lf 25681548943)) (node (lf 27702431888) (lf 14525359225912) (lf 27702431888) (lf 27702431888)) (node (lf 201009) (lf 8390123078604856) (lf 201009) (lf 201009))) (node (node (lf 40185491) (lf 14175560040464) (lf 40185491) (lf 40185491)) (node (lf 93751) (lf 14041888102444) (lf 93751) (lf 93751)) (node (lf 117443) (lf 8175436989231112) (lf 117443) (lf 117443)) (lf 197999)) (node (node (lf 84643) (lf 7190139271932952) (lf 84643) (lf 84643)) (node (lf 32799291) (lf 14043233425462) (lf 32799291) (lf 32799291)) (node (lf 121453) (lf 12664262647828) (lf 121453) (lf 121453)) (lf 26212366360))) (node (node (node (lf 3936775) (lf 42786880) (lf 3936775) (lf 3936775)) (node (lf 6588487181) (lf 12803061609502) (lf 6588487181) (lf 6588487181)) (node (lf 52792969) (lf 14596210993230) (lf 52792969) (lf 52792969)) (node (lf 6885977045520137278) (lf 8390121199556650) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 23526186631) (lf 10877037722640) (lf 23526186631) (lf 23526186631)) (node (lf 6589010449) (lf 14178793331752) (lf 6589010449) (lf 6589010449)) (node (lf 45639) (lf 11288257239048) (lf 45639) (lf 45639)) (node (lf 215361) (lf 8600955240108094) (lf 215361) (lf 215361))) (node (node (lf 5047131659050690568) (lf 14587885824016) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 33201942183) (lf 7260510969424942) (lf 33201942183) (lf 33201942183)) (node (lf 27576869) (lf 12663457324044) (lf 27576869) (lf 27576869)) (lf 219517)) (node (node (lf 5298136284355380230) (lf 20430487576) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740691487) (lf 24993890362) (lf 8740691487) (lf 8740691487)) (node (lf 15195754063) (lf 8174203796737060) (lf 15195754063) (lf 15195754063)) (lf 26213933086))) (node (node (node (lf 9808654857) (lf 27431592012) (lf 9808654857) (lf 9808654857)) (node (lf 14641547789) (lf 14040009054238) (lf 14641547789) (lf 14641547789)) (node (lf 14649955909) (lf 31999187980) (lf 14649955909) (lf 14649955909)) (node (lf 206095) (lf 16243326221360) (lf 206095) (lf 206095))) (node (node (lf 74257) (lf 7470925982226448) (lf 74257) (lf 74257)) (node (lf 5480322201191733288) (lf 11980307455020) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 23374409) (lf 6625950216243208) (lf 23374409) (lf 23374409)) (lf 215373)) (node (node (lf 95899) (lf 10878107794456) (lf 95899) (lf 95899)) (node (lf 14963225) (lf 7473129032030254) (lf 14963225) (lf 14963225)) (node (lf 118375) (lf 24710766604) (lf 118375) (lf 118375)) (lf 12528860032016)) (node (node (lf 5513169417) (lf 14176646372376) (lf 5513169417) (lf 5513169417)) (node (lf 25683648159) (lf 14593526638650) (lf 25683648159) (lf 25683648159)) (node (lf 25303962933296) (lf 6486178557617188) (lf 25303962933296) (lf 25303962933296)) (lf 13770112929836)))) (node (node (node (node (lf 69253) (lf 24470388790) (lf 69253) (lf 69253)) (node (lf 31317118629) (lf 7470927861274654) (lf 31317118629) (lf 31317118629)) (node (lf 100933) (lf 28486707264) (lf 100933) (lf 100933)) (node (lf 126647) (lf 12666678566950) (lf 126647) (lf 126647))) (node (node (lf 7048439728771718) (lf 42794108) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8468585999) (lf 11842331105320) (lf 8468585999) (lf 8468585999)) (node (lf 62758599) (lf 16795916888106) (lf 62758599) (lf 62758599)) (node (lf 207143) (lf 6697974670850104) (lf 207143) (lf 207143))) (node (node (lf 76309) (lf 12526304652304) (lf 76309) (lf 76309)) (node (lf 16020005) (lf 14591636570156) (lf 16020005) (lf 16020005)) (node (lf 24422989) (lf 13074970468360) (lf 24422989) (lf 24422989)) (lf 212315)) (node (node (lf 13078081645710) (lf 6556270813797400) (lf 13078081645710) (lf 13078081645710)) (node (lf 33738290859) (lf 14180660314166) (lf 33738290859) (lf 33738290859)) (node (lf 29153899) (lf 16236883763214) (lf 29153899) (lf 29153899)) (lf 13421544225816))) (node (node (node (lf 3412485) (lf 14044994508858) (lf 3412485) (lf 3412485)) (node (lf 23533541003) (lf 7190140077239326) (lf 23533541003) (lf 23533541003)) (node (lf 52792967) (lf 26876639304) (lf 52792967) (lf 52792967)) (node (lf 65922747) (lf 8390120662685734) (lf 65922747) (lf 65922747))) (node (node (lf 9434640309819908) (lf 5921851526102032) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 32128196263) (lf 14041341788200) (lf 32128196263) (lf 32128196263)) (node (lf 124627) (lf 13081955302460) (lf 124627) (lf 124627)) (node (lf 212277) (lf 8386962519522364) (lf 212277) (lf 212277))) (node (node (lf 41758355) (lf 19360415760) (lf 41758355) (lf 41758355)) (node (lf 5588619561984091174) (lf 14179327056940) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 118467) (lf 6697968228399112) (lf 118467) (lf 118467)) (lf 216433)) (node (node (lf 84517) (lf 12527378918424) (lf 84517) (lf 84517)) (node (lf 16794286637) (lf 14180672379958) (lf 16794286637) (lf 16794286637)) (node (lf 16805829165) (lf 6627326216400916) (lf 16805829165) (lf 16805829165)) (lf 26212367384))) (node (node (node (lf 39654023) (lf 42794048) (lf 39654023) (lf 39654023)) (node (lf 14641550885) (lf 14177439088670) (lf 14641550885) (lf 14641550885)) (node (lf 61182601) (lf 28486721620) (lf 61182601) (lf 61182601)) (node (lf 209815) (lf 16791473513520) (lf 209815) (lf 209815))) (node (node (lf 27824823947) (lf 11564216242192) (lf 27824823947) (lf 27824823947)) (node (lf 15179472401) (lf 22581141544) (lf 15179472401) (lf 15179472401)) (node (lf 42519) (lf 12937530972168) (lf 42519) (lf 42519)) (node (lf 198981) (lf 8390129521055848) (lf 198981) (lf 198981))) (node (node (lf 24870464137) (lf 19360440336) (lf 24870464137) (lf 24870464137)) (node (lf 8668024526163094) (lf 12805193364526) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 30722597) (lf 22024308748) (lf 30722597) (lf 30722597)) (lf 213375)) (node (node (lf 23532490375) (lf 7261744967225368) (lf 23532490375) (lf 23532490375)) (node (lf 8471211551) (lf 13768892387386) (lf 8471211551) (lf 8471211551)) (node (lf 17074789935) (lf 6485628801799204) (lf 17074789935) (lf 17074789935)) (lf 26213940254))) (node (node (node (lf 4758337233298133508) (lf 14596220692558) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 25412589221) (lf 14177448008734) (lf 25412589221) (lf 25412589221)) (node (lf 11688645605233732) (lf 14525349788692) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 217369) (lf 16386939738160) (lf 217369) (lf 217369))) (node (node (lf 4464137) (lf 6415532250651664) (lf 4464137) (lf 4464137)) (node (lf 15494707) (lf 7190141956287532) (lf 15494707) (lf 15494707)) (node (lf 47691) (lf 8385168833792008) (lf 47691) (lf 47691)) (lf 210255)) (node (node (lf 49624725) (lf 6415121007530008) (lf 49624725) (lf 49624725)) (node (lf 48590489) (lf 7473266470984750) (lf 48590489) (lf 48590489)) (node (lf 62771943) (lf 31703719948) (lf 62771943) (lf 62771943)) (lf 19344949264)) (node (node (lf 14105727527) (lf 20434182168) (lf 14105727527) (lf 14105727527)) (node (lf 25683385502) (lf 14045636759616) (lf 25683385502) (lf 25683385502)) (node (lf 64349875) (lf 8597240898675748) (lf 64349875) (lf 64349875)) (lf 14591657289772)))) (node (node (node (node (lf 99973) (lf 14182432414774) (lf 99973) (lf 99973)) (node (lf 31321313957) (lf 6415534129699870) (lf 31321313957) (lf 31321313957)) (node (lf 5840189336935760900) (lf 33093696) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 126649) (lf 6486178826052646) (lf 126649) (lf 126649))) (node (node (lf 11279883) (lf 6062176698642448) (lf 11279883) (lf 11279883)) (node (lf 14910510631) (lf 7471066642406440) (lf 14910510631) (lf 14910510631)) (node (lf 16383071587470) (lf 25257867312) (lf 16383071587470) (lf 16383071587470)) (node (lf 199979) (lf 6909218343910456) (lf 199979) (lf 199979))) (node (node (lf 40184453) (lf 7190413076100112) (lf 40184453) (lf 40184453)) (node (lf 30700069) (lf 7191378906877996) (lf 30700069) (lf 30700069)) (node (lf 65119) (lf 16373517934600) (lf 65119) (lf 65119)) (lf 197987)) (node (node (lf 17052177) (lf 7259958260816920) (lf 17052177) (lf 17052177)) (node (lf 8809175004832938) (lf 24460689462) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 65919723) (lf 8389842563551246) (lf 65919723) (lf 65919723)) (lf 13425302336536))) (node (node (node (lf 18098693) (lf 26221280314) (lf 18098693) (lf 18098693)) (node (lf 6556273527833738) (lf 12528183700510) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 102985) (lf 14595938887756) (lf 102985) (lf 102985)) (node (lf 13378667733375036) (lf 13079533871146) (lf 13378667733375036) (lf 13378667733375036))) (node (node (lf 10615529999) (lf 6555170228419600) (lf 10615529999) (lf 10615529999)) (node (lf 16380782793894) (lf 22581116968) (lf 16380782793894) (lf 16380782793894)) (node (lf 6128138514200037396) (lf 16243326232126) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 214327) (lf 8319479992864828) (lf 214327) (lf 214327))) (node (node (lf 48049799) (lf 7262018771392528) (lf 48049799) (lf 48049799)) (node (lf 25684176551) (lf 14591647066156) (lf 25684176551) (lf 25684176551)) (node (lf 120483) (lf 8597924335351816) (lf 120483) (lf 120483)) (lf 215971)) (node (node (lf 30781297317) (lf 7260782894543896) (lf 30781297317) (lf 30781297317)) (node (lf 97855) (lf 14592989767734) (lf 97855) (lf 97855)) (node (lf 31869737645) (lf 8316450967156756) (lf 31869737645) (lf 31869737645)) (lf 13425303909406))) (node (node (node (lf 43851399) (lf 14595415386184) (lf 43851399) (lf 43851399)) (node (lf 8200149541) (lf 21239463966) (lf 8200149541) (lf 8200149541)) (node (lf 28089931) (lf 14521856968712) (lf 28089931) (lf 28089931)) (node (lf 206089) (lf 16242520911920) (lf 206089) (lf 206089))) (node (node (lf 27829018247) (lf 11564232495120) (lf 27829018247) (lf 27829018247)) (node (lf 8737020433) (lf 6556273498151980) (lf 8737020433) (lf 8737020433)) (node (lf 60951) (lf 6483700898339848) (lf 60951) (lf 60951)) (lf 209221)) (node (node (lf 24736246920) (lf 6132958833949720) (lf 24736246920) (lf 24736246920)) (node (lf 17068599) (lf 14042147094574) (lf 17068599) (lf 17068599)) (node (lf 61196965) (lf 16239836547084) (lf 61196965) (lf 61196965)) (lf 221567)) (node (node (lf 6415535501558918) (lf 7262019845134360) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062196767) (lf 14043770296378) (lf 17062196767) (lf 17062196767)) (node (lf 16455422287022) (lf 12254091698212) (lf 16455422287022) (lf 16455422287022)) (lf 14591120418856))) (node (node (node (lf 27017941639) (lf 27691645006) (lf 27017941639) (lf 27017941639)) (node (lf 25278370980) (lf 14589768017950) (lf 25278370980) (lf 25278370980)) (node (lf 53843653) (lf 16246159497252) (lf 53843653) (lf 53843653)) (node (lf 217375) (lf 6908805221740594) (lf 217375) (lf 217375))) (node (node (lf 6581131785) (lf 7259957187075088) (lf 6581131785) (lf 6581131785)) (node (lf 16655125669538) (lf 12530062748716) (lf 16655125669538) (lf 16655125669538)) (node (lf 63059) (lf 6485350165793800) (lf 63059) (lf 63059)) (lf 218447)) (node (node (lf 96410) (lf 11565305712664) (lf 96410) (lf 96410)) (node (lf 8471737899) (lf 14591916025902) (lf 8471737899) (lf 8471737899)) (node (lf 62770855) (lf 13081412923404) (lf 62770855) (lf 62770855)) (lf 14182422453264)) (node (node (lf 7663276581) (lf 6555859302240286) (lf 7663276581) (lf 7663276581)) (node (lf 17071673) (lf 26876088384) (lf 17071673) (lf 17071673)) (node (lf 125557) (lf 8316178236731428) (lf 125557) (lf 125557)) (lf 23117989420)))) (node (node (node (node (lf 99975) (lf 26220224566) (lf 99975) (lf 99975)) (node (lf 15965644998792) (lf 7259959066123294) (lf 15965644998792) (lf 15965644998792)) (node (lf 28642216581) (lf 7473269960645704) (lf 28642216581) (lf 28642216581)) (node (lf 119481) (lf 8175441015762982) (lf 119481) (lf 119481))) (node (node (lf 44906123) (lf 10464704606224) (lf 44906123) (lf 44906123)) (node (lf 5444222897855679502) (lf 12529510149160) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 105161) (lf 31999188016) (lf 105161) (lf 105161)) (node (lf 216365) (lf 8598068216757304) (lf 216365) (lf 216365))) (node (node (lf 77335) (lf 12801182561296) (lf 77335) (lf 77335)) (node (lf 30702101) (lf 13767013339180) (lf 30702101) (lf 30702101)) (node (lf 6381115388755739682) (lf 8597237140579336) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 207209)) (node (node (lf 18979) (lf 11977623100440) (lf 18979) (lf 18979)) (node (lf 8809174868251802) (lf 13768356040758) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 62772939) (lf 6625951826855956) (lf 62772939) (lf 62772939)) (lf 14044985595928))) (node (node (node (lf 43330181) (lf 27431573568) (lf 43330181) (lf 43330181)) (node (lf 8245948290253962) (lf 7190414955148318) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 11546531175368712) (lf 27413504076) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 13449173917031518) (lf 8316179042037802) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 4866635141830415366) (lf 7258857675439120) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8386960790473870) (lf 7473128226723880) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 28643526804) (lf 16248990390376) (lf 28643526804) (lf 28643526804)) (node (lf 220475) (lf 8317006360119358) (lf 220475) (lf 220475))) (node (node (lf 6564361) (lf 7473262444452880) (lf 6564361) (lf 6564361)) (node (lf 25683650215) (lf 23118542892) (lf 25683650215) (lf 25683650215)) (node (lf 117349) (lf 8319473013542920) (lf 117349) (lf 117349)) (lf 212349)) (node (node (lf 15690632610948) (lf 13764315349016) (lf 15690632610948) (lf 15690632610948)) (node (lf 17062723131) (lf 13768878751802) (lf 17062723131) (lf 17062723131)) (node (lf 31871047852) (lf 11429457447972) (lf 31871047852) (lf 31871047852)) (lf 14178131155998))) (node (node (node (lf 70153) (lf 14183643782220) (lf 70153) (lf 70153)) (node (lf 14645748269) (lf 13765134290974) (lf 14645748269) (lf 14645748269)) (node (lf 61710027) (lf 15971274248200) (lf 61710027) (lf 61710027)) (node (lf 203021) (lf 13494268229680) (lf 203021) (lf 203021))) (node (node (lf 7259957204161670) (lf 11839094151184) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 15183667753) (lf 7259960945171500) (lf 15183667753) (lf 15183667753)) (node (lf 108183) (lf 5851894024521736) (lf 108183) (lf 108183)) (lf 216393)) (node (node (lf 15480331) (lf 7047752515075096) (lf 15480331) (lf 15480331)) (node (lf 8739122713) (lf 23386423342) (lf 8739122713) (lf 8739122713)) (node (lf 64342725) (lf 12667215434764) (lf 64342725) (lf 64342725)) (lf 10877022256144)) (node (node (lf 8104935922943110) (lf 14039207417880) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062190623) (lf 14181209250874) (lf 17062190623) (lf 17062190623)) (node (lf 15195757105) (lf 15964957597732) (lf 15195757105) (lf 15195757105)) (lf 13424770706476))) (node (node (node (lf 22722974341) (lf 28505333844) (lf 22722974341) (lf 22722974341)) (node (lf 31724755620) (lf 21239494686) (lf 31724755620) (lf 31724755620)) (node (lf 106063) (lf 14523744937002) (lf 106063) (lf 106063)) (node (lf 203041) (lf 6697973865543730) (lf 203041) (lf 203041))) (node (node (lf 38083720) (lf 11976549358608) (lf 38083720) (lf 38083720)) (node (lf 14968357) (lf 7190416834196524) (lf 14968357) (lf 14968357)) (node (lf 63003) (lf 8385306272746504) (lf 63003) (lf 63003)) (lf 214357)) (node (node (lf 8140303) (lf 11840167893016) (lf 8140303) (lf 8140303)) (node (lf 5660817894048293914) (lf 12806267106358) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 15194180169) (lf 16243057784844) (lf 15194180169) (lf 15194180169)) (lf 19356747280)) (node (node (lf 14103628297) (lf 11566111543326) (lf 14103628297) (lf 14103628297)) (node (lf 17068593) (lf 27409815616) (lf 17068593) (lf 17068593)) (node (lf 64349909) (lf 8597928093448228) (lf 64349909) (lf 64349909)) (lf 12805219316782))))) (node (node (node (node (node (lf 5637) (lf 23396677678) (lf 5637) (lf 5637)) (node (lf 5335924988247821320) (lf 7048715393062942) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 101059) (lf 27681397824) (lf 101059) (lf 101059)) (node (lf 33353271) (lf 8317002870458404) (lf 33353271) (lf 33353271))) (node (node (lf 7047339141565572) (lf 51181680) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8468586023) (lf 7259822969346088) (lf 8468586023) (lf 8468586023)) (node (lf 54367943) (lf 15971283161130) (lf 54367943) (lf 54367943)) (node (lf 197927) (lf 8386961177345074) (lf 197927) (lf 197927))) (node (node (lf 47001235) (lf 7260506942893072) (lf 47001235) (lf 47001235)) (node (lf 13388309) (lf 13766999703596) (lf 13388309) (lf 13388309)) (node (lf 104091) (lf 8315212405953544) (lf 104091) (lf 104091)) (lf 214359)) (node (node (lf 25543128214) (lf 11840183621656) (lf 25543128214) (lf 25543128214)) (node (lf 25416263339) (lf 12806283359286) (lf 25416263339) (lf 25416263339)) (node (lf 61196969) (lf 11289065703438) (lf 61196969) (lf 61196969)) (lf 21915302928))) (node (node (node (lf 99987) (lf 25007259706) (lf 99987) (lf 99987)) (node (lf 5370334616419582986) (lf 6556821374921758) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8036632797480068) (lf 14595405686856) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 33355379) (lf 8386959566732326) (lf 33355379) (lf 33355379))) (node (node (lf 9434636550935556) (lf 10464717189136) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 32128196267) (lf 12804403786792) (lf 32128196267) (lf 32128196267)) (node (lf 43603) (lf 16242520925752) (lf 43603) (lf 43603)) (node (lf 207153) (lf 6909218880781372) (lf 207153) (lf 207153))) (node (node (lf 41759383) (lf 14587878473744) (lf 41759383) (lf 41759383)) (node (lf 7664854567) (lf 14041891248172) (lf 7664854567) (lf 7664854567)) (node (lf 117411) (lf 8316174478635016) (lf 117411) (lf 117411)) (lf 211313)) (node (node (lf 85667) (lf 7260508016634904) (lf 85667) (lf 85667)) (node (lf 16793237037) (lf 14043233949750) (lf 16793237037) (lf 16793237037)) (node (lf 16806894157) (lf 16237689069588) (lf 16806894157) (lf 16806894157)) (lf 20434142744))) (node (node (node (lf 10228231) (lf 51175488) (lf 10228231) (lf 10228231)) (node (lf 14642600491) (lf 12803062133790) (lf 14642600491) (lf 14642600491)) (node (lf 61182661) (lf 27681415246) (lf 61182661) (lf 61182661)) (node (lf 199555) (lf 12668289180720) (lf 199555) (lf 199555))) (node (node (lf 23529857679) (lf 6063276210278416) (lf 23529857679) (lf 23529857679)) (node (lf 15179472425) (lf 14591107049512) (lf 15179472425) (lf 15179472425)) (node (lf 61017) (lf 11700575672328) (lf 61017) (lf 61017)) (node (lf 217409) (lf 8390123883911230) (lf 217409) (lf 217409))) (node (node (lf 20574972553) (lf 14587888969744) (lf 20574972553) (lf 20574972553)) (node (lf 6697699689188502) (lf 12530328038446) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 28625477) (lf 12938336279564) (lf 28625477) (lf 28625477)) (lf 221565)) (node (node (lf 5299825684777029154) (lf 20433633304) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062723119) (lf 24997036090) (lf 17062723119) (lf 17062723119)) (node (lf 17075330639) (lf 8385310030842916) (lf 17075330639) (lf 17075330639)) (lf 21918971934))) (node (node (node (lf 4757210232804084740) (lf 27431598156) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14645746189) (lf 14040012199966) (lf 14645746189) (lf 14645746189)) (node (lf 10354461197) (lf 14522663851022) (lf 10354461197) (lf 10354461197)) (node (lf 211225) (lf 16380765699120) (lf 211225) (lf 211225))) (node (node (lf 2285640201) (lf 11839106734096) (lf 2285640201) (lf 2285640201)) (node (lf 5480321169996402704) (lf 6556823253969964) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 23374361) (lf 6696318960945160) (lf 23374361) (lf 23374361)) (lf 216397)) (node (node (lf 41760403) (lf 10878110940184) (lf 41760403) (lf 41760403)) (node (lf 8739115545) (lf 14042156537902) (lf 8739115545) (lf 8739115545)) (node (lf 29151847) (lf 25248686092) (lf 29151847) (lf 29151847)) (lf 13424763366416)) (node (node (lf 14103629349) (lf 14588959565848) (lf 14103629349) (lf 14103629349)) (node (lf 25684438190) (lf 24997060666) (lf 25684438190) (lf 25684438190)) (node (lf 25303962931248) (lf 6626916047021092) (lf 25303962931248) (lf 25303962931248)) (lf 14041901471788)))) (node (node (node (node (lf 71301) (lf 26220199990) (lf 71301) (lf 71301)) (node (lf 31321313959) (lf 11840985782302) (lf 31321313959) (lf 31321313959)) (node (lf 11428729413) (lf 28487231552) (lf 11428729413) (lf 11428729413)) (node (lf 64874167) (lf 13078997000230) (lf 64874167) (lf 64874167))) (node (node (lf 7048439728771716) (lf 51182716) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14911036943) (lf 11842331629608) (lf 14911036943) (lf 14911036943)) (node (lf 54365839) (lf 28366627888) (lf 54365839) (lf 54365839)) (node (lf 208167) (lf 8316455798995000) (lf 208167) (lf 208167))) (node (node (lf 22295061) (lf 12526305176592) (lf 22295061) (lf 22295061)) (node (lf 16019989) (lf 23114842156) (lf 16019989) (lf 16019989)) (node (lf 32815701) (lf 13487288901640) (lf 32815701) (lf 32815701)) (lf 218459)) (node (node (lf 8139281) (lf 11977606847512) (lf 8139281) (lf 8139281)) (node (lf 25684698795) (lf 14592978747446) (lf 25684698795) (lf 25684698795)) (node (lf 28628523) (lf 8175437794537486) (lf 28628523) (lf 28628523)) (lf 13423423281176))) (node (node (node (lf 9703941) (lf 14182433463354) (lf 9703941) (lf 9703941)) (node (lf 31587130027) (lf 7260508821941278) (lf 31587130027) (lf 31587130027)) (node (lf 54365831) (lf 7473270497516620) (lf 54365831) (lf 54365831)) (node (lf 65918651) (lf 12254897004586) (lf 65918651) (lf 65918651))) (node (node (lf 73231) (lf 6062589015505936) (lf 73231) (lf 73231)) (node (lf 32123997839) (lf 14178781265960) (lf 32123997839) (lf 32123997839)) (node (lf 108179) (lf 14525360274492) (lf 108179) (lf 108179)) (node (lf 214325) (lf 8598068753628220) (lf 214325) (lf 214325))) (node (node (lf 48049811) (lf 7472850127589392) (lf 48049811) (lf 48049811)) (node (lf 5588619561984091158) (lf 14179330202668) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 118435) (lf 8175711867140104) (lf 118435) (lf 118435)) (lf 218023)) (node (node (lf 11817509) (lf 12802240574488) (lf 11817509) (lf 11817509)) (node (lf 32799277) (lf 14180672904246) (lf 32799277) (lf 32799277)) (node (lf 6561189211801688108) (lf 6697694961102868) (lf 6561189211801688108) (lf 6561189211801688108)) (lf 13423424854046))) (node (node (node (lf 43848327) (lf 51182656) (lf 43848327) (lf 43848327)) (node (lf 8199099917) (lf 14589757521950) (lf 8199099917) (lf 8199099917)) (node (lf 15969948371080) (lf 28487245908) (lf 15969948371080) (lf 15969948371080)) (node (lf 220075) (lf 12943973445680) (lf 220075) (lf 220075))) (node (node (lf 27829018251) (lf 7470651104317456) (lf 27829018251) (lf 27829018251)) (node (lf 8737020457) (lf 22581665832) (lf 8737020457) (lf 8737020457)) (node (lf 48663) (lf 13074970449928) (lf 48663) (lf 48663)) (node (lf 200005) (lf 8601373730987116) (lf 200005) (lf 200005))) (node (node (lf 20574709896) (lf 19360446480) (lf 20574709896) (lf 20574709896)) (node (lf 8668436978551958) (lf 12805205947438) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 62247653) (lf 12666410125324) (lf 62247653) (lf 62247653)) (lf 215423)) (node (node (lf 24606232199) (lf 13764325838872) (lf 24606232199) (lf 24606232199)) (node (lf 17062196791) (lf 13768892911674) (lf 17062196791) (lf 17062196791)) (node (lf 6597710796861000750) (lf 6626366291203108) (lf 6597710796861000750) (lf 6597710796861000750)) (lf 11842341328936))) (node (node (node (lf 20573393543) (lf 14596229081166) (lf 20573393543) (lf 20573393543)) (node (lf 31855040165) (lf 14177451154462) (lf 31855040165) (lf 31855040165)) (node (lf 11688643591178252) (lf 14522669618212) (lf 11688643591178252) (lf 11688643591178252)) (node (lf 218393) (lf 16799258171440) (lf 218393) (lf 218393))) (node (node (lf 6581132809) (lf 6556269740055568) (lf 6581132809) (lf 6581132809)) (node (lf 30176819) (lf 7260510700989484) (lf 30176819) (lf 30176819)) (node (lf 63069) (lf 8596275067897864) (lf 63069) (lf 63069)) (lf 213327)) (node (node (lf 49362068) (lf 11565289984024) (lf 49362068) (lf 49362068)) (node (lf 48583321) (lf 14179598638126) (lf 48583321) (lf 48583321)) (node (lf 61198023) (lf 31972679692) (lf 61198023) (lf 61198023)) (lf 26210238480)) (node (node (lf 7661178377) (lf 20434188312) (lf 7661178377) (lf 7661178377)) (node (lf 8740698673) (lf 14183076237376) (lf 8740698673) (lf 8740698673)) (node (lf 64874163) (lf 6627328363884580) (lf 64874163) (lf 64874163)) (lf 26217603116)))) (node (node (node (node (lf 71303) (lf 14592999467062) (lf 71303) (lf 71303)) (node (lf 31317117577) (lf 6556271619103774) (lf 31317117577) (lf 31317117577)) (node (lf 28642218693) (lf 7473132521691208) (lf 28642218693) (lf 28642218693)) (node (lf 125673) (lf 6697285060158502) (lf 125673) (lf 125673))) (node (node (lf 40705675) (lf 6132545443344400) (lf 40705675) (lf 40705675)) (node (lf 14910510607) (lf 11979766914088) (lf 14910510607) (lf 14910510607)) (node (lf 106189) (lf 28369779760) (lf 106189) (lf 106189)) (node (lf 203051) (lf 8175855748545592) (lf 203051) (lf 203051))) (node (node (lf 55915157) (lf 7260781820802064) (lf 55915157) (lf 55915157)) (node (lf 30700053) (lf 7261747651579948) (lf 30700053) (lf 30700053)) (node (lf 48671) (lf 16785836367880) (lf 48671) (lf 48671)) (lf 202083)) (node (node (lf 38662582288) (lf 7471064494922776) (lf 38662582288) (lf 38662582288)) (node (lf 8809175004832922) (lf 7261748993757238) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 62248651) (lf 11289871009812) (lf 62248651) (lf 62248651)) (lf 21917368344))) (node (node (node (lf 39129733) (lf 26886312000) (lf 39129733) (lf 39129733)) (node (lf 8245948290520738) (lf 12528184224798) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14112033289) (lf 14595942033484) (lf 14112033289) (lf 14112033289)) (node (lf 13378667733366844) (lf 16240641859626) (lf 13378667733366844) (lf 13378667733366844))) (node (node (lf 10611334663) (lf 10877021469712) (lf 10611334663) (lf 10611334663)) (node (lf 16378768215182) (lf 22581641256) (lf 16378768215182) (lf 16378768215182)) (node (lf 6128983214411523092) (lf 16246166313022) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 220471) (lf 8389848737566780) (lf 220471) (lf 220471))) (node (node (lf 6414433838244998) (lf 7473125005498384) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25684176535) (lf 14591647590444) (lf 25684176535) (lf 25684176535)) (node (lf 124611) (lf 8175849306094600) (lf 124611) (lf 124611)) (lf 199555)) (node (node (lf 11842341913732) (lf 12802253157400) (lf 11842341913732) (lf 11842341913732)) (node (lf 8740697655) (lf 24460189750) (lf 8740697655) (lf 8740697655)) (node (lf 31871060172) (lf 8597925945964564) (lf 31871060172) (lf 31871060172)) (lf 21918941214))) (node (node (node (lf 52240007) (lf 26886332488) (lf 52240007) (lf 52240007)) (node (lf 6588484109) (lf 7191377027829790) (lf 6588484109) (lf 6588484109)) (node (lf 20747787) (lf 14522662278152) (lf 20747787) (lf 20747787)) (node (lf 208137) (lf 16379960389680) (lf 208137) (lf 208137))) (node (node (lf 27829026447) (lf 6133919832889360) (lf 27829026447) (lf 27829026447)) (node (lf 15183667757) (lf 11980291202092) (lf 15183667757) (lf 15183667757)) (node (lf 6165082517612825622) (lf 6624438387743752) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 211273)) (node (node (lf 24736245896) (lf 6414433812757528) (lf 24736245896) (lf 24736245896)) (node (lf 14970409) (lf 14179586572334) (lf 14970409) (lf 14970409)) (node (lf 64346853) (lf 22292745228) (lf 64346853) (lf 64346853)) (lf 10464697004048)) (node (node (lf 8104935923207842) (lf 7473126079240216) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8470158879) (lf 14043770820666) (lf 8470158879) (lf 8470158879)) (node (lf 32139484334) (lf 12666410131492) (lf 32139484334) (lf 32139484334)) (lf 22591371304))) (node (node (node (lf 27022135943) (lf 27700033614) (lf 27022135943) (lf 27022135943)) (node (lf 31720821924) (lf 14589768542238) (lf 31720821924) (lf 31720821924)) (node (lf 62233291) (lf 14522670142502) (lf 62233291) (lf 62233291)) (node (lf 218399) (lf 8175442626375730) (lf 218399) (lf 218399))) (node (node (lf 12853773) (lf 7471063421180944) (lf 12853773) (lf 12853773)) (node (lf 16654588003474) (lf 12530063273004) (lf 16654588003474) (lf 16654588003474)) (node (lf 42523) (lf 6626087655197704) (lf 42523) (lf 42523)) (lf 221519)) (node (node (lf 49362068) (lf 11565306236952) (lf 49362068) (lf 49362068)) (node (lf 8202774059) (lf 23386447918) (lf 8202774059) (lf 8202774059)) (node (lf 60657319) (lf 16242520911884) (lf 60657319) (lf 60657319)) (lf 14590444349456)) (node (node (lf 6587435529) (lf 11566095290398) (lf 6587435529) (lf 6587435529)) (node (lf 17071665) (lf 26876612672) (lf 17071665) (lf 17071665)) (node (lf 32828019) (lf 8597653215539236) (lf 32828019) (lf 32828019)) (lf 26217609260)))) (node (node (node (node (lf 75403) (lf 24470419510) (lf 75403) (lf 75403)) (node (lf 8175441434724488) (lf 7471065300229150) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 8036632798268098) (lf 14183088299080) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 33081643192) (lf 6697972254930982) (lf 33081643192) (lf 33081643192))) (node (node (lf 53302923) (lf 7047339124469776) (lf 53302923) (lf 53302923)) (node (lf 25681548967) (lf 7471616398224424) (lf 25681548967) (lf 25681548967)) (node (lf 53842577) (lf 13080613125170) (lf 53842577) (lf 53842577)) (node (lf 210223) (lf 8317005554812984) (lf 210223) (lf 210223))) (node (node (lf 8139287) (lf 12801183085584) (lf 8139287) (lf 8139287)) (node (lf 30689813) (lf 13767013863468) (lf 30689813) (lf 30689813)) (node (lf 118501) (lf 6627324605788168) (lf 118501) (lf 118501)) (lf 209257)) (node (node (lf 20003) (lf 6556820569615384) (lf 20003) (lf 20003)) (node (lf 96829) (lf 7262023871666230) (lf 96829) (lf 96829)) (node (lf 62772907) (lf 8596276678510612) (lf 62772907) (lf 62772907)) (lf 14182424550424))) (node (node (node (lf 51718789) (lf 27691621440) (lf 51718789) (lf 51718789)) (node (lf 88621) (lf 7260783699850270) (lf 88621) (lf 88621)) (node (lf 11547632701049864) (lf 27413510220) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 13449173917023294) (lf 8316453919946794) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 21378702987) (lf 7469963909544976) (lf 21378702987) (lf 21378702987)) (node (lf 8737021485) (lf 14041354377256) (lf 8737021485) (lf 8737021485)) (node (lf 32805069972) (lf 16386429344872) (lf 32805069972) (lf 32805069972)) (node (lf 209815) (lf 8387375104821310) (lf 209815) (lf 209815))) (node (node (lf 14955029) (lf 14175568960528) (lf 14955029) (lf 14955029)) (node (lf 25683650199) (lf 6556823522405422) (lf 25683650199) (lf 25683650199)) (node (lf 28627557) (lf 8389841758244872) (lf 28627557) (lf 28627557)) (lf 213919)) (node (node (lf 15691169481860) (lf 14039194304536) (lf 15691169481860) (lf 15691169481860)) (node (lf 8740695599) (lf 14043757707322) (lf 8740695599) (lf 8740695599)) (node (lf 31869474988) (lf 6485353923890212) (lf 31869474988) (lf 31869474988)) (lf 14182426123294))) (node (node (node (lf 5509489161) (lf 14595952257100) (lf 5509489161) (lf 5509489161)) (node (lf 14642600461) (lf 13765134815262) (lf 14642600461) (lf 14642600461)) (node (lf 54367883) (lf 28364526604) (lf 54367883) (lf 54367883)) (node (lf 206093) (lf 16243057784880) (lf 206093) (lf 206093))) (node (node (lf 7259959083474570) (lf 7048713514014736) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 15179469329) (lf 7471067179277356) (lf 15179469329) (lf 15179469329)) (node (lf 102039) (lf 11288260397064) (lf 102039) (lf 102039)) (lf 218441)) (node (node (lf 81563) (lf 7188490004479000) (lf 81563) (lf 81563)) (node (lf 7664849433) (lf 23386947630) (lf 7664849433) (lf 7664849433)) (node (lf 64342693) (lf 12942094390284) (lf 64342693) (lf 64342693)) (lf 13421542128656)) (node (node (lf 86569) (lf 7473263518194712) (lf 86569) (lf 86569)) (node (lf 25684700847) (lf 14181209775162) (lf 25684700847) (lf 25684700847)) (node (lf 15195755057) (lf 16239836553252) (lf 15195755057) (lf 15195755057)) (lf 23128211500))) (node (node (node (lf 27017941637) (lf 28505339988) (lf 27017941637) (lf 27017941637)) (node (lf 89647) (lf 6415398032922664) (lf 89647) (lf 89647)) (node (lf 11759152057324614) (lf 14524550246442) (lf 11759152057324614) (lf 11759152057324614)) (node (lf 198949) (lf 8316454993688626) (lf 198949) (lf 198949))) (node (node (lf 13380115) (lf 6556819495873552) (lf 13380115) (lf 13380115)) (node (lf 14968341) (lf 7260785578898476) (lf 14968341) (lf 14968341)) (node (lf 6237280849675981850) (lf 11700577260552) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 217429)) (node (node (lf 16530959) (lf 7048714587756568) (lf 16530959) (lf 16530959)) (node (lf 5660817894048289818) (lf 7190418176373814) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 15194165801) (lf 16243326221324) (lf 15194165801) (lf 15194165801)) (lf 26210263056)) (node (node (lf 7663276553) (lf 6133921711937566) (lf 7663276553) (lf 7663276553)) (node (lf 11263474171670576) (lf 27412961344) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 64342741) (lf 8175853064191012) (lf 64342741) (lf 64342741)) (lf 23396646958))))) (node (node (node (node (node (lf 5639) (lf 26218134574) (lf 5639) (lf 5639)) (node (lf 24874667685) (lf 7189452882466846) (lf 24874667685) (lf 24874667685)) (node (lf 102083) (lf 27681922112) (lf 102083) (lf 102083)) (node (lf 126707) (lf 8389845516341284) (lf 126707) (lf 126707))) (node (node (lf 7048438653193348) (lf 42794096) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 6589009423) (lf 7470929203451944) (lf 6589009423) (lf 6589009423)) (node (lf 62758603) (lf 16246161070122) (lf 62758603) (lf 62758603)) (node (lf 200999) (lf 8598067411450930) (lf 200999) (lf 200999))) (node (node (lf 47003283) (lf 7471613176998928) (lf 47003283) (lf 47003283)) (node (lf 30696997) (lf 14041878659116) (lf 30696997) (lf 30696997)) (node (lf 128667) (lf 12662652035080) (lf 128667) (lf 128667)) (lf 218455)) (node (node (lf 25543128206) (lf 11840184145944) (lf 25543128206) (lf 25543128206)) (node (lf 25416263323) (lf 13768341880886) (lf 25416263323) (lf 25416263323)) (node (lf 61182633) (lf 12663457341454) (lf 61182633) (lf 61182633)) (lf 19360417296))) (node (node (node (lf 6836920372497540) (lf 26221248570) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5372023466279846922) (lf 12528167971870) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 101959) (lf 26876108872) (lf 101959) (lf 101959)) (node (lf 33355371) (lf 8598065800838182) (lf 33355371) (lf 33355371))) (node (node (lf 9434640309819914) (lf 10464720334864) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 32123999887) (lf 12804404311080) (lf 32123999887) (lf 32123999887)) (node (lf 109267) (lf 16246164740152) (lf 109267) (lf 109267)) (node (lf 208177) (lf 8175856285416508) (lf 208177) (lf 208177))) (node (node (lf 40185479) (lf 19356745744) (lf 40185479) (lf 40185479)) (node (lf 8470687271) (lf 14041891772460) (lf 8470687271) (lf 8470687271)) (node (lf 120551) (lf 8386543223336968) (lf 120551) (lf 120551)) (lf 213361)) (node (node (lf 87715) (lf 12527375248408) (lf 87715) (lf 87715)) (node (lf 17070637) (lf 7473267544726582) (lf 17070637) (lf 17070637)) (node (lf 16806894125) (lf 6486176410133524) (lf 16806894125) (lf 16806894125)) (lf 21917400088))) (node (node (node (lf 10231303) (lf 42793024) (lf 10231303) (lf 10231303)) (node (lf 8199099941) (lf 13765120655390) (lf 8199099941) (lf 8199099941)) (node (lf 52791945) (lf 27681939534) (lf 52791945) (lf 52791945)) (node (lf 199939) (lf 16241715602480) (lf 199939) (lf 199939))) (node (node (lf 27829019279) (lf 6133644954980368) (lf 27829019279) (lf 27829019279)) (node (lf 8737021457) (lf 14591110195240) (lf 8737021457) (lf 8737021457)) (node (lf 45591) (lf 18266200072) (lf 45591) (lf 45591)) (node (lf 220481) (lf 8601230118017086) (lf 220481) (lf 220481))) (node (node (lf 24870465173) (lf 14587889494032) (lf 24870465173) (lf 24870465173)) (node (lf 8668436978558118) (lf 12530331184174) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 28625445) (lf 13075775757324) (lf 28625445) (lf 28625445)) (lf 210303)) (node (node (lf 5299825134215644166) (lf 20434157592) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062723103) (lf 24997560378) (lf 17062723103) (lf 17062723103)) (node (lf 17075330607) (lf 11704335356964) (lf 17075330607) (lf 17075330607)) (lf 26213939230))) (node (node (node (lf 4758337232222555140) (lf 27423210572) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5408123594653062156) (lf 14040012724254) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 12502469133) (lf 28357189646) (lf 12502469133) (lf 12502469133)) (node (lf 213273) (lf 16248963387440) (lf 213273) (lf 213273))) (node (node (lf 4464141) (lf 11839109879824) (lf 4464141) (lf 4464141)) (node (lf 5480322201191731216) (lf 12530047020076) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 23368217) (lf 8174062599686152) (lf 23368217) (lf 23368217)) (lf 218445)) (node (node (lf 41760395) (lf 10878111464472) (lf 41760395) (lf 41760395)) (node (lf 24878338713) (lf 14042159683630) (lf 24878338713) (lf 24878338713)) (node (lf 27577895) (lf 25517645836) (lf 27577895) (lf 27577895)) (lf 13425300239376)) (node (node (lf 7663276583) (lf 14588963235864) (lf 7663276583) (lf 7663276583)) (node (lf 25684438174) (lf 24997584954) (lf 25684438174) (lf 25684438174)) (node (lf 25303962406960) (lf 6697284791723044) (lf 25303962406960) (lf 25303962406960)) (lf 14044990838828)))) (node (node (node (node (lf 75397) (lf 14043243649078) (lf 75397) (lf 75397)) (node (lf 31317118601) (lf 11840988928030) (lf 31317118601) (lf 31317118601)) (node (lf 5840188786643076100) (lf 32563264) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 126709) (lf 15965226033190) (lf 126709) (lf 126709))) (node (node (lf 3938827) (lf 5569595485728784) (lf 3938827) (lf 3938827)) (node (lf 8468059687) (lf 6415535471877160) (lf 8468059687) (lf 8468059687)) (node (lf 62758543) (lf 28368203824) (lf 62758543) (lf 62758543)) (node (lf 214313) (lf 8386824543696952) (lf 214313) (lf 214313))) (node (node (lf 40184467) (lf 12801166832656) (lf 40184467) (lf 40184467)) (node (lf 30702137) (lf 23117987884) (lf 30702137) (lf 30702137)) (node (lf 32815693) (lf 15961199501320) (lf 32815693) (lf 32815693)) (lf 207763)) (node (node (lf 17055257) (lf 7048852026711064) (lf 17055257) (lf 17055257)) (node (lf 33738815147) (lf 24457019446) (lf 33738815147) (lf 33738815147)) (node (lf 29152811) (lf 8316450161850382) (lf 29152811) (lf 29152811)) (lf 12528862129176))) (node (node (node (lf 18092549) (lf 26221273146) (lf 18092549) (lf 18092549)) (node (lf 31586604683) (lf 7471615056047134) (lf 31586604683) (lf 31586604683)) (node (lf 60657287) (lf 14183625169996) (lf 60657287) (lf 60657287)) (node (lf 33752208570) (lf 12667215437866) (lf 33752208570) (lf 33752208570))) (node (node (lf 6316368399) (lf 6132957760207888) (lf 6316368399) (lf 6316368399)) (node (lf 32128196239) (lf 14591099699240) (lf 32128196239) (lf 32128196239)) (node (lf 15725791765) (lf 16243057796668) (lf 15725791765) (lf 15725791765)) (node (lf 210231) (lf 8317006091683900) (lf 210231) (lf 210231))) (node (node (lf 41758343) (lf 13763255242768) (lf 41758343) (lf 41758343)) (node (lf 5588619561984085014) (lf 14179330726956) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 124651) (lf 8316449356544008) (lf 124651) (lf 124651)) (lf 219505)) (node (node (lf 5263725831013024772) (lf 7049676660438040) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 49641133) (lf 14592986097718) (lf 49641133) (lf 49641133)) (node (lf 6561611424266754092) (lf 8316176089247764) (lf 6561611424266754092) (lf 6561611424266754092)) (lf 12528863702046))) (node (node (node (lf 52236935) (lf 14183098522696) (lf 52236935) (lf 52236935)) (node (lf 14645746219) (lf 21235793950) (lf 14645746219) (lf 14645746219)) (node (lf 104011) (lf 28487252052) (lf 104011) (lf 104011)) (node (lf 198921) (lf 13081412923440) (lf 198921) (lf 198921))) (node (node (lf 23529856647) (lf 11564228825104) (lf 23529856647) (lf 23529856647)) (node (lf 6588486161) (lf 22581671976) (lf 6588486161) (lf 6588486161)) (node (lf 60999) (lf 16236078438408) (lf 60999) (lf 60999)) (lf 202053)) (node (node (lf 24736246932) (lf 5921852599843864) (lf 24736246932) (lf 24736246932)) (node (lf 8668436843023510) (lf 12805209093166) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 64344805) (lf 12941289080844) (lf 64344805) (lf 64344805)) (lf 217471)) (node (node (lf 31052354215) (lf 13764328984600) (lf 31052354215) (lf 31052354215)) (node (lf 8471207455) (lf 7473130642643002) (lf 8471207455) (lf 8471207455)) (node (lf 32139496654) (lf 6696735035905060) (lf 32139496654) (lf 32139496654)) (lf 13423427475496))) (node (node (node (lf 22720877191) (lf 27691638862) (lf 22720877191) (lf 22720877191)) (node (lf 31859235499) (lf 14177451678750) (lf 31859235499) (lf 31859235499)) (node (lf 11688645605233676) (lf 28362956836) (lf 11688645605233676) (lf 11688645605233676)) (node (lf 210207) (lf 6627330242932786) (lf 210207) (lf 210207))) (node (node (lf 12853775) (lf 11976533105680) (lf 12853775) (lf 12853775)) (node (lf 32664022707) (lf 7471616935095340) (lf 32664022707) (lf 32664022707)) (node (lf 47643) (lf 5992768952880136) (lf 47643) (lf 47643)) (lf 215375)) (node (node (lf 78996) (lf 7189177199251480) (lf 78996) (lf 78996)) (node (lf 24878076056) (lf 14591912355886) (lf 24878076056) (lf 24878076056)) (node (lf 61197991) (lf 16241715602444) (lf 61197991) (lf 61197991)) (lf 14038120564240)) (node (node (lf 14107824679) (lf 6063278089326622) (lf 14107824679) (lf 14107824679)) (node (lf 17071677) (lf 14595394670656) (lf 17071677) (lf 17071677)) (node (lf 65922739) (lf 6697697108586532) (lf 65922739) (lf 65922739)) (lf 23117977635)))) (node (node (node (node (lf 75399) (lf 14594749278262) (lf 75399) (lf 75399)) (node (lf 12667110115464) (lf 11978412153886) (lf 12667110115464) (lf 12667110115464)) (node (lf 28641168005) (lf 14045649344584) (lf 28641168005) (lf 28641168005)) (node (lf 125625) (lf 6627328632320038) (lf 125625) (lf 125625))) (node (node (lf 44899979) (lf 6414020422152208) (lf 44899979) (lf 44899979)) (node (lf 14910508559) (lf 11979770059816) (lf 14910508559) (lf 14910508559)) (node (lf 106185) (lf 31703737904) (lf 106185) (lf 106185)) (node (lf 207147) (lf 8316593237949496) (lf 207147) (lf 207147))) (node (node (lf 55913093) (lf 7471888054907920) (lf 55913093) (lf 55913093)) (node (lf 16009749) (lf 7472853885685804) (lf 16009749) (lf 16009749)) (node (lf 52837) (lf 6486174799520776) (lf 52837) (lf 52837)) (lf 209251)) (node (node (lf 38671498256) (lf 11977619430424) (lf 38671498256) (lf 38671498256)) (node (lf 8809175004828826) (lf 13768352370742) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 62248619) (lf 6274108103346196) (lf 62248619) (lf 62248619)) (lf 26212335640))) (node (node (node (lf 43324037) (lf 26894700608) (lf 43324037) (lf 43324037)) (node (lf 8245123388097674) (lf 12803045880862) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 14116229641) (lf 14595942557772) (lf 14116229641) (lf 14116229641)) (node (lf 13378667731269692) (lf 8315766725174314) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 10615537167) (lf 7047751441333264) (lf 10615537167) (lf 10615537167)) (node (lf 16380782793870) (lf 7472853348814888) (lf 16380782793870) (lf 16380782793870)) (node (lf 6128983214008076308) (lf 16383605267518) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 210235) (lf 8390123615475772) (lf 210235) (lf 210235))) (node (node (lf 78361) (lf 14038133151760) (lf 78361) (lf 78361)) (node (lf 24878337687) (lf 23118012460) (lf 24878337687) (lf 24878337687)) (node (lf 124579) (lf 8316586795498504) (lf 124579) (lf 124579)) (lf 201607)) (node (node (lf 15691170269858) (lf 12802256303128) (lf 15691170269858) (lf 15691170269858)) (node (lf 8740697647) (lf 24460714038) (lf 8740697647) (lf 8740697647)) (node (lf 31871060140) (lf 8175850916707348) (lf 31871060140) (lf 31871060140)) (lf 26213908510))) (node (node (node (lf 43855495) (lf 26894721096) (lf 43855495) (lf 43855495)) (node (lf 14642600485) (lf 7261745772531742) (lf 14642600485) (lf 14642600485)) (node (lf 61709003) (lf 28355616776) (lf 61709003) (lf 61709003)) (node (lf 198925) (lf 16792278822960) (lf 198925) (lf 198925))) (node (node (lf 6132957785691270) (lf 6415394811697168) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 15179471377) (lf 7048854711065644) (lf 15179471377) (lf 15179471377)) (node (lf 108231) (lf 6624850704607240) (lf 108231) (lf 108231)) (lf 213321)) (node (node (lf 79387) (lf 6555171302161432) (lf 79387) (lf 79387)) (node (lf 14970393) (lf 14591905005614) (lf 14970393) (lf 14970393)) (node (lf 62245573) (lf 12666678561804) (lf 62245573) (lf 62245573)) (lf 10464705392656)) (node (node (lf 8104385361822854) (lf 14039203747864) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062194735) (lf 7473268081597498) (lf 17062194735) (lf 17062194735)) (node (lf 32138435758) (lf 12941289087012) (lf 32138435758) (lf 32138435758)) (lf 22591372328))) (node (node (node (lf 20573393541) (lf 27700034638) (lf 20573393541) (lf 20573393541)) (node (lf 31724755626) (lf 21238964254) (lf 31724755626) (lf 31724755626)) (node (lf 62233285) (lf 28363481126) (lf 62233285) (lf 62233285)) (node (lf 220447) (lf 8316180115779634) (lf 220447) (lf 220447))) (node (node (lf 12853769) (lf 11976545688592) (lf 12853769) (lf 12853769)) (node (lf 16655124874386) (lf 12804924929068) (lf 16655124874386) (lf 16655124874386)) (node (lf 63051) (lf 6696456399899656) (lf 63051) (lf 63051)) (lf 211285)) (node (node (lf 96404) (lf 6133920906631192) (lf 96404) (lf 96404)) (node (lf 5658706694147429402) (lf 23386972206) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 119401) (lf 16379960389644) (lf 119401) (lf 119401)) (lf 14594739316752)) (node (node (lf 14105727525) (lf 7470652983365662) (lf 14105727525) (lf 14105727525)) (node (lf 17070649) (lf 14183613110336) (lf 17070649) (lf 17070649)) (node (lf 32828005) (lf 8175715625236516) (lf 32828005) (lf 32828005)) (lf 23128243244)))) (node (node (node (node (lf 83595) (lf 26220230710) (lf 83595) (lf 83595)) (node (lf 15967659052168) (lf 11978424736798) (lf 15967659052168) (lf 15967659052168)) (node (lf 7473132551373956) (lf 14183088823368) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 128635) (lf 8175715893671974) (lf 128635) (lf 128635))) (node (node (lf 13904191757451) (lf 7188076613873680) (lf 13904191757451) (lf 13904191757451)) (node (lf 23533014671) (lf 12529522732072) (lf 23533014671) (lf 23533014671)) (node (lf 105105) (lf 14525357653042) (lf 105105) (lf 105105)) (node (lf 216367) (lf 8387374299514936) (lf 216367) (lf 216367))) (node (node (lf 14430743) (lf 13763241607184) (lf 14430743) (lf 14430743)) (node (lf 10844766130430996) (lf 7262022529488940) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 120549) (lf 6697693350490120) (lf 120549) (lf 120549)) (lf 199021)) (node (node (lf 22051) (lf 12527362665496) (lf 22051) (lf 22051)) (node (lf 17070651) (lf 7473130105772086) (lf 17070651) (lf 17070651)) (node (lf 65918635) (lf 6485351776406548) (lf 65918635) (lf 65918635)) (lf 21917392920))) (node (node (node (lf 51726981) (lf 27700010048) (lf 51726981) (lf 51726981)) (node (lf 6588487205) (lf 7471889933956126) (lf 6588487205) (lf 6588487205)) (node (lf 11547632701048840) (lf 14596207323214) (lf 11547632701048840) (lf 11547632701048840)) (node (lf 13449173914926142) (lf 8316591358901290) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 23526186635) (lf 10877034052624) (lf 23526186635) (lf 23526186635)) (node (lf 6589012497) (lf 14041354901544) (lf 6589012497) (lf 6589012497)) (node (lf 16796195850388) (lf 16386966215788) (lf 16796195850388) (lf 16796195850388)) (node (lf 211265) (lf 8319480261300286) (lf 211265) (lf 211265))) (node (node (lf 7656974857) (lf 14175572106256) (lf 7656974857) (lf 7656974857)) (node (lf 24608853655) (lf 12530315455534) (lf 24608853655) (lf 24608853655)) (node (lf 30724709) (lf 8390116636153864) (lf 30724709) (lf 30724709)) (lf 215421)) (node (node (lf 85543) (lf 14176633782296) (lf 85543) (lf 85543)) (node (lf 8740695583) (lf 14181197185082) (lf 8740695583) (lf 8740695583)) (node (lf 122479) (lf 6626091413294116) (lf 122479) (lf 122479)) (lf 14594742986782))) (node (node (node (lf 9804456457) (lf 14595960645708) (lf 9804456457) (lf 9804456457)) (node (lf 8199096845) (lf 7262020650440734) (lf 8199096845) (lf 8199096845)) (node (lf 8247326714725514) (lf 55336972) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 208141) (lf 13494536666160) (lf 208141) (lf 208141))) (node (node (lf 7259959083474566) (lf 7189451003418640) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 15183667729) (lf 11980303785004) (lf 15183667729) (lf 15183667729)) (node (lf 126615) (lf 6274106492733448) (lf 126615) (lf 126615)) (lf 211277)) (node (node (lf 79507) (lf 7258858749180952) (lf 79507) (lf 79507)) (node (lf 17068585) (lf 13767281774638) (lf 17068585) (lf 17068585)) (node (lf 60132005) (lf 13079533868044) (lf 60132005) (lf 60132005)) (lf 11841665259536)) (node (node (lf 6587436581) (lf 14176642702360) (lf 6587436581) (lf 6587436581)) (node (lf 25684700831) (lf 14593522968634) (lf 25684700831) (lf 25684700831)) (node (lf 15195230769) (lf 16377276031012) (lf 15195230769) (lf 15195230769)) (lf 26217578540))) (node (node (node (lf 22722978441) (lf 28496952404) (lf 22722978441) (lf 22722978441)) (node (lf 6589011495) (lf 11842315376680) (lf 6589011495) (lf 6589011495)) (node (lf 11758050531118094) (lf 14525087119402) (lf 11758050531118094) (lf 11758050531118094)) (node (lf 199973) (lf 8597929972496434) (lf 199973) (lf 199973))) (node (node (lf 39660179) (lf 12526288923664) (lf 39660179) (lf 39660179)) (node (lf 30700083) (lf 12804937511980) (lf 30700083) (lf 30700083)) (node (lf 108235) (lf 6485625043702792) (lf 108235) (lf 108235)) (lf 218453)) (node (node (lf 5155429569463331854) (lf 7189452077160472) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25685227187) (lf 7260786921075766) (lf 25685227187) (lf 25685227187)) (node (lf 12674084653025320) (lf 16380765699084) (lf 12674084653025320) (lf 12674084653025320)) (lf 21915301904)) (node (node (lf 14107828777) (lf 6415396690745374) (lf 14107828777) (lf 14107828777)) (node (lf 35395) (lf 27413485632) (lf 35395) (lf 35395)) (node (lf 32946899156) (lf 8316590553594916) (lf 32946899156) (lf 32946899156)) (lf 26218102830))))) (node (node (node (node (node (lf 4650039322884967428) (lf 13425310200886) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 22726658697) (lf 7259821627168798) (lf 22726658697) (lf 22726658697)) (node (lf 104131) (lf 28483561536) (lf 104131) (lf 104131)) (node (lf 126695) (lf 8390120394250276) (lf 126695) (lf 126695))) (node (node (lf 7048439726935172) (lf 51182704) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14911036967) (lf 11842327959592) (lf 14911036967) (lf 14911036967)) (node (lf 54367887) (lf 16383600024618) (lf 54367887) (lf 54367887)) (node (lf 202023) (lf 8390122273298482) (lf 202023) (lf 202023))) (node (node (lf 7400970914441363) (lf 12526301506576) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 30696981) (lf 14179318136876) (lf 30696981) (lf 30696981)) (node (lf 33609585818) (lf 12937530990600) (lf 33609585818) (lf 33609585818)) (lf 210267)) (node (node (lf 25543126158) (lf 6415533324393496) (lf 25543126158) (lf 25543126158)) (node (lf 33738290867) (lf 14043220836406) (lf 33738290867) (lf 33738290867)) (node (lf 16042568028328) (lf 13075775774734) (lf 16042568028328) (lf 16042568028328)) (lf 26210270224))) (node (node (node (lf 68101) (lf 13770116599866) (lf 68101) (lf 68101)) (node (lf 25144679083) (lf 7049402587835422) (lf 25144679083) (lf 25144679083)) (node (lf 20746823) (lf 26876633160) (lf 20746823) (lf 20746823)) (node (lf 33355323) (lf 8389845784776742) (lf 33355323) (lf 33355323))) (node (node (lf 9434640309031940) (lf 10464720859152) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 25681546895) (lf 13766462832680) (lf 25681546895) (lf 25681546895)) (node (lf 108227) (lf 16383603694648) (lf 108227) (lf 108227)) (node (lf 211253) (lf 8316593774820412) (lf 211253) (lf 211253))) (node (node (lf 48050839) (lf 19359891472) (lf 48050839) (lf 48050839)) (node (lf 5586648824694721558) (lf 7473266202549292) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 124647) (lf 8597649457442824) (lf 124647) (lf 124647)) (lf 215409)) (node (node (lf 91811) (lf 12527378394136) (lf 91811) (lf 91811)) (node (lf 32801341) (lf 14180669234230) (lf 32801341) (lf 32801341)) (node (lf 15195216429) (lf 8597238751192084) (lf 15195216429) (lf 15195216429)) (lf 20434159128))) (node (node (node (lf 37556871) (lf 51181632) (lf 37556871) (lf 37556871)) (node (lf 6051088909) (lf 14039999610910) (lf 6051088909) (lf 6051088909)) (node (lf 31325522569) (lf 27681945678) (lf 31325522569) (lf 31325522569)) (node (lf 203659) (lf 16379155080240) (lf 203659) (lf 203659))) (node (node (lf 23529856651) (lf 6555857423192080) (lf 23529856651) (lf 23529856651)) (node (lf 15183667759) (lf 14591110719528) (lf 15183667759) (lf 15183667759)) (node (lf 61011) (lf 12662652016648) (lf 61011) (lf 61011)) (node (lf 222127) (lf 8601367556971582) (lf 222127) (lf 222127))) (node (node (lf 24870465161) (lf 19359916048) (lf 24870465161) (lf 24870465161)) (node (lf 8668436978558102) (lf 12530331708462) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 30722629) (lf 11704333781004) (lf 30722629) (lf 30722629)) (lf 211867)) (node (node (lf 24607806119) (lf 7191376222523416) (lf 24607806119) (lf 24607806119)) (node (lf 8471211567) (lf 13768889241658) (lf 8471211567) (lf 8471211567)) (node (lf 15195741743) (lf 6274522567693348) (lf 15195741743) (lf 15195741743)) (lf 21918972958))) (node (node (node (lf 4758337233298133510) (lf 27431599180) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 5408123594653059084) (lf 7473264323501086) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 14649952781) (lf 14522665423892) (lf 14649952781) (lf 14649952781)) (node (lf 214297) (lf 16798721298480) (lf 214297) (lf 214297))) (node (node (lf 6581132813) (lf 11839110404112) (lf 6581132813) (lf 6581132813)) (node (lf 91699) (lf 7049404466883628) (lf 91699) (lf 91699)) (node (lf 47699) (lf 8314800089090056) (lf 47699) (lf 47699)) (lf 221517)) (node (node (lf 49102491) (lf 6063277284020248) (lf 49102491) (lf 49102491)) (node (lf 48590505) (lf 14042160207918) (lf 48590505) (lf 48590505)) (node (lf 29150759) (lf 31165800460) (lf 29150759) (lf 29150759)) (lf 21915271184)) (node (node (lf 6587436553) (lf 20433657880) (lf 6587436553) (lf 6587436553)) (node (lf 25684434078) (lf 24997591098) (lf 25684434078) (lf 25684434078)) (node (lf 65923827) (lf 8315765919867940) (lf 65923827) (lf 65923827)) (lf 14182429793324)))) (node (node (node (node (lf 83589) (lf 14044993460278) (lf 83589) (lf 83589)) (node (lf 24874666633) (lf 11840989452318) (lf 24874666633) (lf 24874666633)) (node (lf 5840189336398889988) (lf 33087552) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 126697) (lf 16789862899750) (lf 126697) (lf 126697))) (node (node (lf 11278859) (lf 5921439209238544) (lf 11278859) (lf 11278859)) (node (lf 6319525391) (lf 11979754331176) (lf 6319525391) (lf 6319525391)) (node (lf 27836386959) (lf 25254721584) (lf 27836386959) (lf 27836386959)) (node (lf 197931) (lf 8597930777802808) (lf 197931) (lf 197931))) (node (node (lf 55913107) (lf 7049675586696208) (lf 55913107) (lf 55913107)) (node (lf 14961173) (lf 23118512172) (lf 14961173) (lf 14961173)) (node (lf 48719) (lf 16236078456840) (lf 48719) (lf 48719)) (lf 220075)) (node (node (lf 17055249) (lf 7189589516114968) (lf 17055249) (lf 17055249)) (node (lf 6697975103968410) (lf 24460165174) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 62773995) (lf 8386956345506830) (lf 62773995) (lf 62773995)) (lf 13424765463576))) (node (node (node (lf 18094597) (lf 25007291450) (lf 18094597) (lf 18094597)) (node (lf 25144678027) (lf 12528180554782) (lf 25144678027) (lf 25144678027)) (node (lf 8106588688450694) (lf 14183625694284) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 13378667733375068) (lf 12942094393386) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 10611335695) (lf 6414432739015696) (lf 10611335695) (lf 10611335695)) (node (lf 13080233331854) (lf 22577971240) (lf 13080233331854) (lf 13080233331854)) (node (lf 6128983214411523140) (lf 16246165788732) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 213303) (lf 8387374836385852) (lf 213303) (lf 213303))) (node (node (lf 48053911) (lf 13763255767056) (lf 48053911) (lf 48053911)) (node (lf 24878343847) (lf 14591643920428) (lf 24878343847) (lf 24878343847)) (node (lf 120515) (lf 8386818101245960) (lf 120515) (lf 120515)) (lf 203659)) (node (node (lf 23264053893) (lf 7190414149841944) (lf 23264053893) (lf 23264053893)) (node (lf 49640620) (lf 14592989243446) (lf 49640620) (lf 49640620)) (node (lf 31871310509) (lf 8597651068055572) (lf 31871310509) (lf 31871310509)) (lf 13424767036446))) (node (node (node (lf 39657095) (lf 14183106911304) (lf 39657095) (lf 39657095)) (node (lf 14641550861) (lf 21238939678) (lf 14641550861) (lf 14641550861)) (node (lf 20748875) (lf 33093744) (lf 20748875) (lf 20748875)) (node (lf 200969) (lf 15967641956400) (lf 200969) (lf 200969))) (node (node (lf 27824823943) (lf 11564231970832) (lf 27824823943) (lf 27824823943)) (node (lf 15179471401) (lf 6415536008748076) (lf 15179471401) (lf 15179471401)) (node (lf 36375) (lf 9776431897608) (lf 36375) (lf 36375)) (lf 206149)) (node (node (lf 12664958429320) (lf 6062590089247768) (lf 12664958429320) (lf 12664958429320)) (node (lf 94777) (lf 12805209617454) (lf 94777) (lf 94777)) (node (lf 61196997) (lf 13078728558604) (lf 61196997) (lf 61196997)) (lf 219519)) (node (node (lf 24607805063) (lf 13764329508888) (lf 24607805063) (lf 24607805063)) (node (lf 17062196783) (lf 14043767150650) (lf 17062196783) (lf 17062196783)) (node (lf 32139496622) (lf 8315216164049956) (lf 32139496622) (lf 32139496622)) (lf 22591340584))) (node (node (node (lf 22722974343) (lf 27700027470) (lf 22722974343) (lf 22722974343)) (node (lf 31859235493) (lf 14589764872222) (lf 31859235493) (lf 31859235493)) (node (lf 11688645605230604) (lf 15971281588260) (lf 11688645605230604) (lf 11688645605230604)) (node (lf 215327) (lf 6697698987634738) (lf 215327) (lf 215327))) (node (node (lf 4463113) (lf 7189588442373136) (lf 4463113) (lf 4463113)) (node (lf 12806297306258) (lf 12530059602988) (lf 12806297306258) (lf 12806297306258)) (node (lf 42571) (lf 11425699351560) (lf 42571) (lf 42571)) (lf 216399)) (node (node (lf 49362068) (lf 7259545943953432) (lf 49362068) (lf 49362068)) (node (lf 95803) (lf 14591915501614) (lf 95803) (lf 95803)) (node (lf 62770887) (lf 12943973445644) (lf 62770887) (lf 62770887)) (lf 14175560042000)) (node (node (lf 14103629321) (lf 6415121812836382) (lf 14103629321) (lf 14103629321)) (node (lf 8740696625) (lf 26872942656) (lf 8740696625) (lf 8740696625)) (node (lf 8813030826419378) (lf 8175440747327524) (lf 8813030826419378) (lf 8813030826419378)) (lf 23128242220)))) (node (node (node (node (lf 83591) (lf 24470413366) (lf 83591) (lf 83591)) (node (lf 15967659052196) (lf 7048852832017438) (lf 15967659052196) (lf 15967659052196)) (node (lf 30791801541) (lf 14045649868872) (lf 30791801541) (lf 30791801541)) (node (lf 64344761) (lf 6697697377021990) (lf 64344761) (lf 64344761))) (node (node (lf 53288587) (lf 6554757911556112) (lf 53288587) (lf 53288587)) (node (lf 5444222897855681574) (lf 11979770584104) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 106129) (lf 31730751536) (lf 106129) (lf 106129)) (node (lf 208171) (lf 8386961982651448) (lf 208171) (lf 208171))) (node (node (lf 14588969297028) (lf 12801179415568) (lf 14588969297028) (lf 14588969297028)) (node (lf 30702117) (lf 13767010193452) (lf 30702117) (lf 30702117)) (node (lf 54887) (lf 6626912288924680) (lf 54887) (lf 54887)) (lf 199017)) (node (node (lf 38671495184) (lf 11977622576152) (lf 38671495184) (lf 38671495184)) (node (lf 8809037429298330) (lf 13768355516470) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 65920747) (lf 6485214337452052) (lf 65920747) (lf 65920747)) (lf 14040690628632))) (node (node (node (lf 51712645) (lf 27423184960) (lf 51712645) (lf 51712645)) (node (lf 8245948021818506) (lf 7049677465744414) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 11547632701049924) (lf 27412979788) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 13378666925963324) (lf 6697697913892906) (lf 13378666925963324) (lf 13378666925963324))) (node (node (lf 4865508142411944966) (lf 7188488930737168) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 16380782791822) (lf 13766476992552) (lf 16380782791822) (lf 16380782791822)) (node (lf 32805070020) (lf 16795922131006) (lf 32805070020) (lf 32805070020)) (node (lf 212283) (lf 8601229849581628) (lf 212283) (lf 212283))) (node (node (lf 6565385) (lf 14038133676048) (lf 6565385) (lf 6565385)) (node (lf 33200369319) (lf 23118536748) (lf 33200369319) (lf 33200369319)) (node (lf 8530729332999330) (lf 8386955540200456) (lf 8530729332999330) (lf 8530729332999330)) (lf 211325)) (node (node (lf 8033879178167428) (lf 12802256827416) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8740697631) (lf 24460720182) (lf 8740697631) (lf 8740697631)) (node (lf 16317982808236) (lf 8386957150813204) (lf 16317982808236) (lf 16317982808236)) (lf 14044987168798))) (node (node (node (lf 52252295) (lf 26886339656) (lf 52252295) (lf 52252295)) (node (lf 8200149517) (lf 13765131145246) (lf 8200149517) (lf 8200149517)) (node (lf 53843595) (lf 14524541333512) (lf 53843595) (lf 53843595)) (node (lf 199949) (lf 13081949796400) (lf 199949) (lf 199949))) (node (node (lf 7258857692533894) (lf 6556132301101072) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8737018385) (lf 7189592200469548) (lf 8737018385) (lf 8737018385)) (node (lf 126675) (lf 8313700577454088) (lf 126675) (lf 126675)) (lf 214345)) (node (node (lf 15482395) (lf 10878095211544) (lf 15482395) (lf 15482395)) (node (lf 8739122729) (lf 23383277614) (lf 8739122729) (lf 8739122729)) (node (lf 62245541) (lf 22829618188) (lf 62245541) (lf 62245541)) (lf 13420736819216)) (node (node (lf 8104935117636742) (lf 14039206893592) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17062194719) (lf 14181206105146) (lf 17062194719) (lf 17062194719)) (node (lf 15195757161) (lf 13078728564772) (lf 15195757161) (lf 15195757161)) (lf 12530072972332))) (node (node (node (lf 22720877189) (lf 28496945236) (lf 22720877189) (lf 22720877189)) (node (lf 16243074880676) (lf 21239488542) (lf 16243074880676) (lf 16243074880676)) (node (lf 31729226948) (lf 28364529706) (lf 31729226948) (lf 31729226948)) (node (lf 200993) (lf 8597655094587442) (lf 200993) (lf 200993))) (node (node (lf 38084233) (lf 11976548834320) (lf 38084233) (lf 38084233)) (node (lf 16020019) (lf 7049679344792620) (lf 16020019) (lf 16020019)) (node (lf 38427) (lf 8174200038640648) (lf 38427) (lf 38427)) (lf 212309)) (node (node (lf 81439) (lf 6415395885439000) (lf 81439) (lf 81439)) (node (lf 5660817894048293930) (lf 23386978350) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 15194181193) (lf 13081949796364) (lf 15194181193) (lf 15194181193)) (lf 21915295760)) (node (node (lf 14107824677) (lf 11566111019038) (lf 14107824677) (lf 14107824677)) (node (lf 17070641) (lf 14595931543616) (lf 17070641) (lf 17070641)) (node (lf 32827989) (lf 8316453114640420) (lf 32827989) (lf 32827989)) (lf 26217610284)))) (node (node (node (node (lf 99979) (lf 24470420534) (lf 99979) (lf 99979)) (node (lf 15967659051144) (lf 11978427882526) (lf 15967659051144) (lf 15967659051144)) (node (lf 8036082504795268) (lf 14595402016840) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 33356411) (lf 8316453383075878) (lf 33356411) (lf 33356411))) (node (node (lf 10346570253) (lf 7258445358575632) (lf 10346570253) (lf 10346570253)) (node (lf 32123999911) (lf 12529525877800) (lf 32123999911) (lf 32123999911)) (node (lf 103057) (lf 13081418431544) (lf 103057) (lf 103057)) (node (lf 198961) (lf 8319479455993912) (lf 198961) (lf 198961))) (node (node (lf 14433815) (lf 14038120562704) (lf 14433815) (lf 14433815)) (node (lf 10844766130423828) (lf 7473128763594796) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 124645) (lf 6908799584595976) (lf 124645) (lf 124645)) (lf 207213)) (node (node (lf 26147) (lf 7049401782529048) (lf 26147) (lf 26147)) (node (lf 16794286651) (lf 14043230279734) (lf 16794286651) (lf 16794286651)) (node (lf 61707947) (lf 12251944214548) (lf 61707947) (lf 61707947)) (lf 26212360216))) (node (node (node (lf 13491068014725) (lf 28505319488) (lf 13491068014725) (lf 13491068014725)) (node (lf 8200149547) (lf 12803058463774) (lf 8200149547) (lf 8200149547)) (node (lf 52793029) (lf 14596210468942) (lf 52793029) (lf 52793029)) (node (lf 13449173378055230) (lf 8386960103603242) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 21378702983) (lf 10877037198352) (lf 21378702983) (lf 21378702983)) (node (lf 8737021481) (lf 7473265665678376) (lf 8737021481) (lf 8737021481)) (node (lf 45651) (lf 9776422983688) (lf 45651) (lf 45651)) (node (lf 213313) (lf 8389849006002238) (lf 213313) (lf 213313))) (node (node (lf 14955017) (lf 14175572630544) (lf 14955017) (lf 14955017)) (node (lf 25683644055) (lf 7190142224722990) (lf 25683644055) (lf 25683644055)) (node (lf 27576901) (lf 19071507468) (lf 27576901) (lf 27576901)) (lf 217469)) (node (node (lf 7394316839) (lf 14588952215576) (lf 7394316839) (lf 7394316839)) (node (lf 17062723127) (lf 14593515618362) (lf 17062723127) (lf 17062723127)) (node (lf 17075330667) (lf 6696460157996068) (lf 17075330667) (lf 17075330667)) (lf 21918965790))) (node (node (node (lf 9808650761) (lf 27423203404) (lf 9808650761) (lf 9808650761)) (node (lf 14645746213) (lf 7473126884546590) (lf 14645746213) (lf 14645746213)) (node (lf 105037) (lf 31730751500) (lf 105037) (lf 105037)) (node (lf 200975) (lf 15968447265840) (lf 200975) (lf 200975))) (node (node (lf 7259959083209862) (lf 7259819748120592) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 5478632320136138768) (lf 11980306930732) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 33072712854) (lf 6485212726839304) (lf 33072712854) (lf 33072712854)) (lf 212301)) (node (node (lf 79499) (lf 7469964983286808) (lf 79499) (lf 79499)) (node (lf 17068569) (lf 13767282298926) (lf 17068569) (lf 17068569)) (node (lf 8601235784829092) (lf 16240641856524) (lf 8601235784829092) (lf 8601235784829092)) (lf 13423421184016)) (node (node (lf 7661178405) (lf 14176645848088) (lf 7661178405) (lf 7661178405)) (node (lf 25684696735) (lf 14593526114362) (lf 25684696735) (lf 25684696735)) (node (lf 25303962933352) (lf 16789594464292) (lf 25303962933352) (lf 25303962933352)) (lf 13767023562796))) (node (node (node (lf 27022144137) (lf 28505341012) (lf 27022144137) (lf 27022144137)) (node (lf 8468586027) (lf 7048716735240232) (lf 8468586027) (lf 8468586027)) (node (lf 11759152057324558) (lf 14525355555882) (lf 11759152057324558) (lf 11759152057324558)) (node (lf 202021) (lf 8175854943239218) (lf 202021) (lf 202021))) (node (node (lf 40708755) (lf 7049400708787216) (lf 40708755) (lf 40708755)) (node (lf 16016933) (lf 12804940657708) (lf 16016933) (lf 16016933)) (node (lf 128723) (lf 6626362533106696) (lf 128723) (lf 128723)) (lf 221525)) (node (node (lf 25677346447) (lf 7259820821862424) (lf 25677346447) (lf 25677346447)) (node (lf 25685227179) (lf 12806279689270) (lf 25685227179) (lf 25685227179)) (node (lf 6489131342348980264) (lf 16244131530764) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 19359893008)) (node (node (lf 14105727497) (lf 6556134180149278) (lf 14105727497) (lf 14105727497)) (node (lf 36419) (lf 14596199980096) (lf 36419) (lf 36419)) (node (lf 126583) (lf 8386959298296868) (lf 126583) (lf 126583)) (lf 23396671534))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d79ea61b65f3f00a822d7cec1867cdc2ce1ef83097ccc25e26f5f2f08a82d97cac9ba0a65f272bd88757c8c62618d9bd57bfc84e2278b8621d9efe23d4e4f2e1892a5834daf3938dad7c7ce82372ce1e3725f1b37e8e817acdeb236f5f172a88b0d7c4cdee21b417f05d817e0125f0f36287f57c2de921fd5f073988dad7c0cc4e28887963018c757bfcdd2369496325189617bece462f15ef72138875393ce6239359f336c8cd137ece1e37e59d369d99d20f199f1374ce8e3745dbb2b48b9976dc5b216b91c5712c20e0449a0a02d80be4bd5c277b48e45262c98a261865925bc94a25b4e533958e51545dc26712860a6df4403706840276e55130df8659542ce9a34ece5634e54fb7ad8d7d1a2c88226f46871a189ba1a254f70899e954f6ddce0b652cf03a80d601251870ad830277f817607b9eba0a54f970ab86561bc8d5e35bce7635b4e8b25188162574e7330f9ec5356ce8e3564d8b3638d89378ce9a377ce56377420f53e820e3e542d7304824e76d9e9626f8892088809a042420f0b594f653e820e09792ce3a29d9d0b5c2d64f68de253e42d754594fa1df82d6461820e0c892cd083d51253e820e091829a089950a1d38bee39c5eeb28887b27ba5e8701980d6543ddce0b85507063804933acd8e33a550307b82a1358ce623584ccf3988ccd53fcc0e3028a6d3e6c18e066821e012420f53e820e3e5d3da378d5161e2831e0b59185083d4fa545820e4b38e8a767825e53d877e3784e8b1d88de30b5832246142d75439516288892e24f893a54194fe5409e86213889e378420f54594fa5448c3e543869e3e58f9a09186d276794f608387621d39ece4618e8a16e8e8e0b55e937a48e890b5cd7a1fd420f0919dea76781861f182b609183027679dfe05d9eba0a580ea01282d625586fa0834977252897525bc82625b5ef32a58b69045c94a25b411304480120455eef310873e3195eeb2e28c797b9c6aa1955ee31d08c657b7c2b60b85dff0969dfd7b6c2ca05d8301359cd8e3595ed71d39e8d7b4ce8e3a25ecf2888c061df8c757b2c2260b75ec72888c061eb8c757b0cc061df9ea17aec222086804939cdeba544951639c87621df878a53d93da7afc25e7674e735459e8e3a08e1e37e8e7239d8e9228889467a89e862619506257892a24994fe20595017aeca165445eb739d8e7137ccdf23198e6239e463b174863921ec87a37bcdee7acce7636a5eaf17486f17aace6237c5ea71ee825e76a5ea32888c3e7a38c767a7ce7239d8e917a6c2460a65e970938299339ce1e3395e933a38d797a3cc3e3195e8b0919da97a1d50e54495162e18c3e31e4d070328c9b3418e663265e572cd8b9d2b9c3462b99e5579ac3467a1866e26f8ae679a5e870d183a6794cc0e7944cd73878cd57a0c4762da413304c8a0d79fca5a2da5e7b0939db538ac34e38a5e772c68526048844979cc09e26f5e6f08085df0d385dd79ac0ae0ea4d9f3868d9d799ca962d95e632148049207c7fa256881d797c34e00a85e5796c11a0738141795c0ae0eb5e532b989bd32bce6a32b5e4f14e80a211a8a4a0ec5e4b07385bd38ecad22e74c8b3418e6634f85bd003cc8a0034e232ab8b692a3cbb62be48231fe8a8e25688210d6c3420d643730d0837128cca3238e8e6638843732a88371791caae790c3420dc5e3f02989bd211c8062115e3b02b89bd78dcad22c34b772c5833a04788ce2dd5e3302883a978bcab60dac3420da4b772dd844938ac2027854d2f3998d05343c34201e8aba0dc4c873218d05323cc8e3434c9334b8a323248e292c9cb662c8cb222c98a0d78acd063998d3d789c2621a54c873218e2e2be444704784821114d233428e6a34847270b087250ddc3420dd5e23201807a2ae883d787c80601e8aba2105e1b0d08aa20da4d1f3998d1d2dbcb2a2db4e5f77382e532dce1a32d4d9b32c8e5e3665e172f485e90d9c3420d95e130d0807a2ae836d33fce5e33f5e0f2cf813611b4cab32a814d389cc8e3898a312ddcb563478e6638e4b732dc8a3a2dd4cdf0ce808a1478389336ce8e33641bb2698cde3988e0506dc1b600981b9782c34e0ae82c217a5a030218aca0e259db78299da67d85066805e0b78299ea13f99dd782c51a13e9a11781c1362835e0304a8b2a11c4db33958db177fc17e77a5dfb16e858a4ca457b164857a5855df725289bd672c3d20ee99c977cc02a0049def08b82d977ac2b60c05de714f9de32cd8ba1777cb2e2e65ddb1cb9dd73158c5229b5dd30b280492ccc3422ae83752cbcb322cb8a0d22cc8b22838b2e2485dcf0ae82be0125dcb39d8ded771c2ca04e5dc322d8921265c9f227b89a2267899631d8de32e18e9e23d8c973258de176fd7961ef96bd76ed9de68283da6864bab2cd84712e9cbaa2928ba576dc6d20a85db3118846a0b08b3a1c8cb3e283471f1c88a0a1c75daf15583b176ac2ce0c15da71a887661748655768c5d21ce8639767c2b60c15d9b2988a3a0d6c0720dd43330cc8359) (ReplayFast.packedGroup 6 0x7e088dd390c89e24f91b2585815e2d188fa39088d980acc4238352f324c960658489c25868a167f482124bc94022fb896637a8dd27b486b609189325818926583884e5859efe77a95ea0559f5a56952f37f496125868926583893a46c815e2858932581961627092f237a95ca587602708f8e7230189a63a54d731bc8d723a1602322b88ed807c24a042601b09382a1805c24a0a55fbf2d19fbe23460131529de17f7c0de0929fdd803c89e3834bdf3028bdd802c84e7c8600701d8841800c18e0668049363c0a23635fff1b58b5b03e82a528cca322d65ffb0919eda77f9eb9176c5da2f75ff73019f697fac1562405fe32c18a6d7f7c6d60a748472ae88457f2c24677a5fc726e82a17dfc2460a85f530928ad5572ded23748c3e2e18c722668901461c24646152f30849f51393c812273cbe2045499f3778e9a31f487b2058a1221e89611add2f21ad89ca39396051adce4e5819f7e46c92f2585831650082b6586961e30f86b627389d2286960a249960e2138b8623d8e0a37795ca3a6825e7f18c791addf7e46c92f27f896121ad8c1a2f8961a5878c3e393960602e96160c59402267960a2508b463178e823359fd20848b0a572825e77d891677a4b0b08e86aa0a0499f30f82b6249960e2678c667f78e6d267c2b67d146b75869f7e46c92f27f896125878c3e393960602e96160c594020ad86b625d8116084822a2049fea58389265828b0a2d1899e2869ff5267cdaa3328e9221c899e266828231d869e7f25ff77ad9ff57fac84e21c8da67f7cdd27b49fe9393d6167df91b24bc8932582892a583889e5868b46286831650082b65878c3e3939fde7fddf4631a5fe37f896065868a1658592f27df91b20c594020ad8bee7ee8dea7aa8dd27b48e7a5878c3e7fa8c5e5838b4624996097fcc95e7fbdf1a3175feb2138b862408c7a05587620c25fe77729f4a2584e0b288823a3018e0a3a78c717f8d6167df91b224c960a24a960e227961a2d18a165878c3e3939fde2fb8c5d7f7ce6e39f8dd239488fe0768bc17f6c8f63788c717f5ce8e10f5fd30b682ea0b0875d7f3c19e77a5fcb30d876226e83057f1c7620c15fc30979de97efc9ea3175fbb28582167d44b0b2c28b0620f5fb702381057eccdde3385faf2e28c79789c7c27895fab27a8c717e9c0660414c973258e817e8c84e23e5f9f01b883957ac7c21ef961e5729f0257a5f9b2a98c357e5caa62da5f9322a8a0d399c2623995f8f0b095e97dfc93a582892e583893e58196167df96197e2cde223d5f8720589622349f833718df57dfcb46286889e213961e30f8b8623d8dd636f9eb62348c5e20488162f881165845f7b2409f773788c797c4ca122059f122584bbf23d8bbe7dccc963965eb321b9eb22345f6f09480497dacc3e31d5f672d18bc17d8cab220f5f5f21389017d6cb8e2405f570ad82d97d4cbee2595f432a7883d789c38e1a543970e59e252ccc07a2cc5f2322788f5793cc362048aea21b5db727a8c6976cc07620f5daf2e287aa31f5da30e38685680cb8623d59cb30f9ee93a3c06601b897139dc26239ac09a26f482f20b8115399c2560124e632d18e5723488f6390cdd236e42d71b482d538dc34a76c4b771278b75387c6a2768463318c9f21165c59676d4e1b0d29e4d385c3ce672457b1628579111c3de680433b0ce84450e0c3360e04d8f0d19dad0e2c3360e243870cd8385112c33a112481b1fe881923eca1e23e49672518965257c946257496b251896931dca2231d42fb28982f931eca2231e4c732888c71320ca223204903287890123dca1e23d48ff28788fd35ccd8e35c49f738789f5382ce1e3824db73878db5003ce6a0034d9739a8d9533ece6a33e4dc73958dc534cce5634c49a739889a5346ce623464d573988d55381ce763814dbf39d8dbd354ce763544e0f3a38e0d35ace8e35a4d373a38d3535dcd7638d4da335d8da1330ce1a3304ca33868ca1384ce6639049f738589f5383ce0e27d4e0738489f5269ce062694e0b38289a5380ce022695eff0ad9e97091830531fca2231f5e771b49e95208c0622085e330ce9e75785c34678c5e030d29e01783c34e7855de72b89de52eac34a2ea48372018835210c8062104bdf2548bdd0dbc3420db43af0d183ad0ecc3460ec44630d284610eac3460ea43a70d183a50e8c3460e84973252897125ec94a25e48bb20388b920ec80620e483f201883d217c80a21744730d28471119c34a119446f0d2846d11ac34a11a45eb0d385e9179c34e17945e30d385e1712c34a7834ad70129eba09082951add2f20838fba5859f427bf91b202d85b60c594027d496060449c4a2bd98aa1ad9a1a5728c1e0979dea26f80a62458ad62175f53586961e5858932393892a5828b722d19ca273486b62e995ca7d3c7c27af5eff7bf961d7d0d6164bc820e5879efe46c83167d094017bfca2224e893e24b960a581960e27280c22bd9efd7d2c2120b65f471cd82e10c4c2b609787c20c45f430ad82e2)) (q (ReplayFast.packedGroup 6 0x45261c72e18bc14a7d1220c7929d80eca1280e61c329583460d28a622e6856186fc7661dc94652d5c3d22d56077286a07521ec9c221e5f132709f1183fc77e83f61231eca12176bcc0676b4617189861586ecc3e7b35bcf22d9bcd7eec9c67ee60b32e1a0b231e61b73948bc986cc84e23d4e572278e55398c89e2868e6186bc2ce0c061ab09182a27b692cd869c73e81d607f0ada07d3f5cfd63f990c62d3910537ccbee37c89653f5e1a62d18b523f561a74308b4a3f25b873f38fee2e18fd5674c13e6ea59b366c99d20f783f26e161a33168a0d867cbee7fb618b201880e23b5c4f18d9b5e17c9b356c8cb860579b21702cb924005a772e38b8640259b369d9c4e0f09c09385d9b28628e166e083e667b619b0d49b4e12f8489865e19271c84aa716619311e8492728618f6b09ae61219ab1862d9b26869bb20f09c19861c94e2028c1209389bd860c6fa17a4daf7bd8dae2f25fef2859fee25946ef0e387b61a546eb1bb89f21ba5fe32c09fe131bc5aa85f4c6331889d631b617f2d28bc185ee17a56c815a46f617b05a815e4695e2b04a8b3678a6177153842928bc7ce0e38691111c08a28b43370cd844585cc096040616f0c6947585ac662859cada0e961632a8842601a836d84ec41a84e4e133848e2d857c77251c615b2339621855c55e2b88b99854c892042614f025808e159560b1149609852d4962059489851d182850c76e48d60fb83e94a184fc7a25bc4b772a18b7584ecada84dc0960eb61332e196d584bc0a20e8612b1ec9789849d6a605791d9848c78a1eb9679847c066042611b02583a9845c0960e861132b683a9843c78a1df87725114cb332c8141842c45204e61071e89565840c7724fc60ff1eb879651a60eb021a0e983ec7925e2464b192838583dcb1a11260f32ed8ac62bf452b022852a83a60ef1e2954983acace0e260e72d78a6d838c12a2ea60df3749ed223e899a31d60db7b48c79835c08e06b60d32b89e15194c0a206f4617185861e6fc464f19489a219360cf6869a762ec9a71051c05e2068d9a05160cb0158331831c88a7884b570228b5578ac54a11a4b572b28a2f14285c678a838928aca2a28b8b55329cda2329602f2e48c79722d0ba42d804971ac61e17d9ba1715cb1e2d95bcf0649dc5223c88e2a7806e2105bab270a02d07fc1fe0498049581cc4e581499f2e19a02301899d6d2c2260b659df6b19baa1309cb52c1cb0630d59b7089897166cd9b60fa83d20ff99b166dd9b60fc83c667759b76d299b56e5c0660435b4f6e59b4e6ad84926a65b4f1279b4d6e5daf26fb848e71d448b122849612e9b9d122dabe1229aa16e3c3c60f49bad6d3c4c26e55b4b0f79b716cadb2a6d29c8a11e9bcd6d2c4861249ba16cadc6a71584aa6e3463718d9b4a6f486266ca5b4b188861e6d3463773b9b4a18d9bc1830caae0da4d8f2b88d8d82fc3460d0843182ec07201e897182dc2c20b860b327a88f582bce9a3779a01541e0927d59d9e0ad830a08a825a5415f8b1ea9f8982ac22a0ba5f8b2e4884e2279f8a320417f824817e774e0920c3830a0969dd1829c17a060804903bc0ee0368049828cc42319609f28f85e1826c3b210c60970b38309824c2c60948305823c602195608b0ad82dd821cafe0328ca238c608322788fd7dbc25a7db5a03227884e680607f061830981ed8822e396e181dcc422d18c6981cc2ba22e8a0d81bc5d21e4874273c561b58682f981ac2ba0b7602f284881680b606727d8e81818c1be24b81a932cccfe32c605f2d48c69816e05a818a05e71784ba6ab606311e84a61289ab5817c48a1239ac5816e05a6ea9a921259b89816e05a6a384ae6e5605b120847e6a6426707e82657cfc0127cf605701ca0532ad8375813c01600d822d812c1f205582f9811cb9a159604353983164f2603f080822d80ec81625860377c69e8d80ccb522059d717f4c01611a4d673598ea118ec74218e5fbf03f86ca806482b20a822a25c5fb300581057e1c9c27e14e0f7ad8c65231c8c63835f8f2e28c7d7b8c5922e28bc5587c12a0124e1b04a8e19388cb2a388561b7ec8901585cc4e1e78c75584c80e283560f2fb92f1582c39e01256071e79fad57ac38e10b55a72c78a6d500c38e10e52f33109ee1397c01639746b72aa883d15ec6b615e82267f451b30b281920c04fbb2e18c3e7b495ca31e81561d8830d3edcc2a0a94e4321789bd15ec6b63909402091961a58492f25828a120ad9dea05582da0848bee15e896a205960624a9616583961e2d1a03115ed61258686b64bc8e425008fb63ee91862fb91b27bf960a2848dea37d9eaa7b48dc63948e7a57a95a615e96062059fbe585457b24a961615e960e2d18b8e2f04e4358692f258296127f482122848bee390960e24a960658589c22d189667e19eaa27a8e7a3174e432fb8a127e3896a25988162609606390893e23391b2585961e057a03330f95ca39b8c5d7e3df8e2d196157e3deaa39e8c6e1cd87427e382e180bc95e) (ReplayFast.packedGroup 6 0xc791a624ea45656b55b791493f61d38a1a56d9ea6567a4427b055b791493f60919daa286874e30f9efe1f186d279d821291094f67a895b62618df1915cb722d19d4d76ac7621dc9daa56864432f88bee910645330f857a1d3831e469893a24f95ae56a892e56e8a1a2d1a44f56c8c6a3259a01912ca16911cbee2cfcdf22619ea111acb3e11a644387595b590fd01290ec24e30486d287e57b75ed87a21db98095edd77a1e297b586fd78a2e19781843c09e099482f2fd882d305e1be84345db30585d980ec9c280e62a72cfa2a57f9ca127f94cab0178ca97e2cc067e2550f82a950d809ca2280961a7286a1a5320c99a32064371de878a5d8488f223806e2108ab230d64331ed86ee1a5839e042642f84897221e996b590ac6be1aa971d909cab62fe63f71d5a3f5908c8120455a9b12d9a99907cbee8d9641b011802208b64172a88359904c6fa1a5640f2a98bf9902cc5e1868c69901cc3e31a640331e8c7e27c89a226696198ffcc7e266a0b18fecc3e31e63f72d28c691e6c79a5bc63f32d488d9584c94e58463ef7738a0d1b2c24e1b28a2d8fac6ca1bb63e70e396b18ccc2c28cc63e316885ae083483320c8971898c19689863df16aa2058f6cb4a8f5c5aa2f263d382981f18f3c2260a963cb6808b86227884e3769fda27889a58f1c38e10a63c37f7897220c80498efc9d223d623f88f932a15d930159dc77a59d60ef1dba0ed8eec0720d963b707c815623e61bf1e2a1bd8eccbe225d63af0f3a0e98eac07289b63a721388718e8c0a20eb551308f87a6544639f2aa8aa6045639b2e3a34d67cc28267c9ef58e0c84e05aa3818e5c79a5ad63932928b698e3ca1637c638b28182e18e1cdfa7ee63831e68b8e586637f2d0a18e12784b67165f5b2139f598d9c7568d96303285a301264c9920be5e730299e71383ce0e3a4637b173837a1a463774a1925a20592698dce372162858e4a3637347b85ba5b9636f16385b254a4a2f28b868d8a4ca4201256771e09675889cb468a44597165a22688891998dacb522d195dd8d9cb4a318636302881a98d7c8d23938c5d77eddfa449858e45160176d2822666d82be0ae883201292ce805635b2d285a688e63572859eed8d4c58e1fd629720aa296887634f2f19f72240628f24ea28d8d2c5a685f63472868c6a27a88d18d0ce5239f633f66da202089806e0a9613f1eba13d8cec31e48563370c792918ccc75a0b9632f2aa88358c2e30a1fd54fb53e87f5817ca1a1d4a05d8caca1a7bb6327169a2058c8ce16083631f0e384318c6cb3e22e6317204886d8c4cb462d391c9798c80a798630f1d886858c2cbb623d630704f8b4e23663030858df1781cc3e310978938dde0638d62ff22780cd897ca1a8974d070cd808634162fb0e484318bdc91a07c62f328282e58bbc98e80a8e6d8a5ce668a8462b747862a6f94d7335c92f1868ca368a54a570d18a55203ca66297880e86862eb20388b67ae62e70af8a02093a1fa81c8e767ae62e371585618b7c08e06a62db1a5868630585e9211c07a21162d72ca84718b4c0ce3a462cf01c9e41780c54278062cb01ca2758b1ca3a28f8c598b0c20217a62bf21589418aee05678881158adc3a20e980aa7945f6325d9f6225c5b1774982f66c562b32228e8e20f62af2d3a2ab16a813e6b462a704d84718a8c85277d5b5b2ca846d237c3420d284e1235c8d627488dd66bd9ae6d661b786d8e7d7d0c8867d0629f2438a0d4c6d31a24a93218a6cb2a2d962972928b658a4cb5259b628f24b88b98a2c15e23e410302381018a1d3ca205939d552cc4230f954966bc27609f99ad095c6861a5825617a62837289d3e2ed9d4189fcc4230f97c989eca3e2968b656d6db5a09c9a4580aca2680a62772ab837589ccb521d58c6189bcab6790626b05581f1899c85624862630688049897cc42897560b15b960a15a625f1d1a05d896cb5204f88d9895d02e40c8049894c096042624f2ba8439892c2268808e8e0a5624716c85ba46762430b0875a0b8623f16385a64ba61bf1de876e5c1610f843a1be521623b1fd94fa31862372e3a22e7dc8bc188ccb8e88b9f727d9622f2e3a08188ac5b216e911d889c596168820d888c5b2169820d887c21e08a8049396cdca396597b0d293d965cd92e65c8bb665e621b5279386811c3164934a57295834a298a045885c2be0b862133b583163da620f4de83165246073202894e26f403700d895681c620b0c59249881cb4e2f05d830c592516dadcfe6da860e760620366d9f6287561ff0af88b604e61fb0d383461a461f726b895217a869172be1f61fa87e21fc9cad87de1f672687ee74461f71f987da72561bf1dba1bd87cd9b6089888a0a540d33a48d6e1bc40cf2518a123814003033800203461ef410903e7ae61eb2e1a1e731f8de2820602b0aba0293d7c24e03e86ca0a84f5b3d68f5e01261e33e18f8a01261df03a80d64f661db4a0831e53761d70898975874c7be76a61cf2d18b5250561cb4b1831e))) (q (q (ReplayFast.packedGroup 6 0x930c0a214e83a17f3c24a7f364bf2709fe192ec02e00e81b1929c73a1d39481914c8ae06c63f325485e937fcdea37f8dd236288fa8e6c2f61fd639389c813e7c7a3f18d4c79235c4df728689c2205895e37d9eaa0ba8dc639e87368d162b709386960a8829a8a7c09684761d322b9eb986bc2460c05feb058a3997f8c2128e35fbf27e81397ebc2ae35c5f8f51f85d25175eaf0ab9e6b2fb8d716f5c2220b65bd3165857a166c59a55785aa464459b166859e4925ad76b481de6875a236b581de6885bc704b81b16f0ca1a89655c35709bc2511876a5085bc31d987765094d9b72f9cc62eb9cc1053cd9a0535b8b07481ca6625b5f6b381de68656770ad8f6a3d99dcd586c24a39a55c31db9675049c1260ad81ad56dc3ae0a39e51051c8ce05155b31279b8956bca368e455ab0d1834a15955a366781de69f559f5a4942a1e49679242cb2e24288b9544cb8a2e496510bfc2fe8a752eb2bd820d469d51246992ea24e9bd215e51a7469893a54451a7568959e56f91a6544893256a95ba24995c22e995b215e877e2e1884e16ea1ba7318e9a1f187d23779fea48a55135448579568c57a544893a469831e4fd87ba1d795a1544d5b656b528b30489bd4a1c9c27fb463308982e918adb5e18c86294a0c62e6f0527318085ed499d26617e86226f152676f5860a7365257213815e5864e370b0871238d52478ad866a79a522b091a1ad482cb8630f9f6639191e73749ed27c891c32668c71465c24e1a3517728d8ada450cbfa30d4eeb1a99511195c65649140d317480d27c04ee730f9fad315ce923a58ea235b8d6236286ea8d4864d1cbc38e15946574a1928a195873e87491761db86de7ab8c120c691424a086d279e9e768b9821a1a2919616c86ba1fd8d7a35f9bde7ad92728698926499468b09386ca7ef80de17a8a4e2548bda26f8a0e241885d195d2864a28c3e874917619591e61a28e9a3778e524a0858e2e28bc22d1926624c8926495927205a9f5d1a2deea4a0465748a82c24a1928a87491761e28eea3b9868a4828e7208f8c063a58ea23588d8a0c691424a0874e1a887f6196865616985b20de85ce4709196113875a1b5872e0b7a2163148c567ae9fe203784391a2d22a87491761a29f8e093a4a51a2d22a1ed8c1287491764a2878a465831a450824e1b49e7679e869608886ba0e7810a65086898d4c4fa1fd62b392ea451874e2b248aa1d27a99209874d2824a1874e4a2877e4a19ff63a88d8a3a58d62301a2b248aa1d2450823a1ac86561fd85ce16385a647991c21ef844e1d6871d874d28a1df92867fd8ea2362a2b248a824687491e61a8a3518acd2864a29eae09787724a0a2b23a48e9a7ad8dde869926677a9f4e24c815624991e649592722e29f5d8accc4e31e96062e191e68ac92717abd20a1d9928a7fd8e9a3778e927ad8d6e1cf8c424a0a1a64998932249925649c8b8621388f627b9ead92ec1fe0c14d7331085d21d08d7192dc74e92cc6a21fd47bb1ee9efd92bc24a03882a17a4de927c064ab8139f3e06c64a70c69141928deb6901649f3a39f61926cc3e31c64970258892044a11e0a6824e84e64931568ba5923c53a2b69e15922ca9e210648719aa4832b983ae02a89bd91fc02600581096d3c2920ba448b6d3848a131849a6a3647b0489e3205c8cc234a6477378a02d91cc7ae26764033a6a4016f7ded23748b866f782f68ff646f2d1858e88d61ab7729ced0b1c2460a8a1aa07b82c60c0646b29385e98acc1a60c4601f0a6a01e0a94ab387599b62ac82268ac82a54a7d29e0c8831a455646791985ae16d96ad919d1ea16c91d9918c5de79b82060a5645f3438e15916cb866f7645704a8471329c43e10b80960ec400329f88660008ca620663ef79184ea0d941ff0a8829a023806607f62930d0a2927905d1f01a837173ec12a11845e32f485e173bdf4a80e5bf30ab823e1e482f9071c08201481c60324d9729f83362068d963424e4339084f278084e1390c0727919e4213a8a3a04a854211c44a31288e416f4c322469464b0f2864917bc5ee6f49cfa1849ced17bc5ee6fc85f274745ef17b85fe6f962870a982a208889b2092a3ed7eac2b65845f8f30486ce1bb5bdf3749ed22695b2f0df85316a6c9722fe59df022850a0e24e9f025840e04344bf6e99bde0f49b7512edb2e1839be50c2c2b60c244a312f84ba12884a66bc44bb12f9ad212e99dd12fc4be13084aa6b14e433908e9e6a484c66774e9f12c9a99390dbb66a884ae6fb4ce77948e41196cc0619644672ce84652f3cbce8b18bf927ce2864ec49e725289522fe49e31e19f8d269c90223f899a7ea41bb06e8c763a58e9e2698ce627982f906ec9f227881ba0be6453091830d913c05229d88ce2198819910c5de178802a29383b16d7db526d7862e6cb5dab0c8857956dd5be56d91a676a95b956dd5c20c895b64ba5dab56f8b4628695c230f95a224f873656a892e91355a315e95ba56f95c20b882b60b093f656887ce1e2873e) (ReplayFast.packedGroup 6 0xc787ba16e95de4839632578a50a57455df0c795de5025633301857a1df82c246989e23a88d8a1a89f461fd47bb505966e59096527bf87ba48a920e40b876205591a63019512879562f15e893224f892a8c491c557cca1a1d395cf2d18c3e9018b86501d1e639b53ff30f8a1a2d1889e2e1920a47981e636e88d946de06681d51af3ef92f6501893e15e95ce46b831e46d93fd573d5ce24f857a24a91b657c962747396230c7941d57cd5de46f91ca4559bde39ba1a5577c5ba0c7941a482940d573c93e15e893257c964659291ba0c7892a502963a091a1f23ee963e39b8bee8d554073ef893e15e91c60c7941646dc2b61d782e13f0c1861f14fbf15e962246d976658c92f658d857a58b962246d8fbe24996263f08d7a16e82467bf9dea1d881561d387f61a786a27a695ce0869ea67d395de4694fc37b495ca86e815e05895ce94394053efc57a4bd962246d8fbe3f089425bf97670c79405588d2f658b963258d8c3e15e8fbe3f0893a461892e58894065898b461e28b8631e91e63a68e463778bc2820a22257bc1565d952f776a962e76a92f615ea51276a95ee24e962157bddaa15e96322d1a51624b962657b91a62e3858e2f08e463749ed27c8899a926963557bddaa8d69406945963215e9f3a0c495ee573a1a639b9ed286e96358d6ddaa8d692f5945ddaa4bd857a944c32246d65070699f3576ae50676a89324be857a24f892a44892fe16e9306482930976ae50624a893e24c857a76aa31347291ba8c491be28691ce30f8b864798e4639ba1c61fba405943df4e469650b575920a579650715e930224f83224715e270978c12789650382ea05178ec3460d0842d339de3a33947231c88731708db761819c21938ca1693864ff09282a193eda0a67883ba66f64cb08482e970bc11a93244fb72684fa70b64f32d19d29939dc320fa9c11938c9c225964db019822d20ec07620e635b0c685798c2cc0608f877a1ce8c4e3e5c5d23e54cdf0c69301321c51e0228cde05b8cc2344481f2b283da022851e3214063018881d8aec75e0b08b2137cc8620414d7335c9ea637c4d7377f82b643390ca24f892e60b985e21382da37c8c120979f4e77a9eda5b38ba605581ee887858e2e399328d3986a3398aea2bd8d7210e95796cac0fa5c64df343290ce0ad97468d6986a7cb817e1d89dfe0b8873637c93b21ac893e24b982e7d8987261d985e084a21e8c29f3a89086fa1bf96ce2e9964a2dca2ba2e385762d29b2a88e9c0f1829c0d8c2c17621389ca1d8873608e86b21d787c611481f277180b22268b0a67c8cc63338dd2360a309928cbb61fd635b37c93b20ad89c661d82e21cda35a5e98c428c0635b0ad82e21cd987661c8df24ec86b27cea2425b3964a1dd85762fba4d937cc2b6928987261d893e60b9b4a61a8a16270a35a5e9873e31082da0848df18d6d876890964a1d386a22fba359936cb4a88e64a31d8877a7bf94c98fac31e49b4d7361d97a628590ce4328bee5838e8237e9fba4ec86d25d1876635c82ae93a94c98dac24e8fa625b0c8926d7dee20220e5c07213973d6f5dfa60b6503340ca0390c4c1860c459777db89bd5dac13e2d488d55d9c0fa07c575b31a974f7a78c795cfcb927de572b227a2595c6c6d60a856ff0919dea0ad9fce064a4e55a1c88e23b55df3048ee62e28e9a34e8e5214c8bc60de8aea1a49e0e30d553b0ad894e7ea8702203534b2ec8bba65d520f1ef9e8940ccdea374a00940bd76640c902e4839bd654e971a0c8934a091976a1b58c3e1d39e9a0a8821208980fe5d6972a517ca162708df140cd02e483971a0c7945d40bd71a701934a40b831a517502f93896fe0b0893a5cf9f4a5c69c064d2903240ba4e25bf86be89095de7ce968615d892e5d3875224f972a0b08a1a8da889e7e1975a7cb817e1d887f65daa4a235f60332f88c61701d03293896fe0b0902e6d2975a6f5953a03e971a7ff9ffa088821a517a3d25a1878224fa24224e972a20e95de2dc87d280c973d6f5e4da483a4e25bf82c293c934a6d2975a0ed893e890893a6f5972a20e95de2dc973e0d988162d4835670164f3936920e5daa4f224b974d93cd71a93896fe936920e93c945e7ce968615f86c630f878680b8ea236287f61d4a24257764f30c69719936d71a16ba4e25bf83220c7934a5179e8a5da87621ef8c3e1d386ba93696861fd8d7a35f9ed27ada02e7b5974e28689265cf64db2f88bee93664e35c6a4f24d286be93864f35da8a221b7971a40b903293a945e0ab831e483893a24b973e5d38a1a227a4f25d6a4f78758c2a2ac64f3310a4ef251a06658364eb0ad824677a9efe1f1818e066a4e77ae82d9938d71a1cf8c4240b90320c68322517920e0ad9dfe24f893a24b972a5cf974e0b689ca286821237c975a8879eda05d823207c80b20a08cca3349eb636ca32a393a3a5937df520a864db8759759935c91a2e964d38e288ed8acc2468ac64cf0d383461a164cb0778141321cc860e264c72e38531)) (q (ReplayFast.packedGroup 6 0x30f8ee2890893a3c48fd63f28b866e1a05e6ac4fcb29080220dd9d0e7039d953c7e1ba3a68e523b8831a3cfa2422e196451c6ca161d39b290b3c71a0b380ce3f28f1e418922a43d4f1f59c8fca59a8ee248a8ffa3c783223d04f1f2e183223c7877e89092f63c58e468d24ffb0c88f3d3f2d66a0338ee23b28ec63c08f0e3bda1ba3a68e522e1a2428d28ebd1c6c2ce59a80ce3b88ed64129016421908e3dd8c3a42595ce2e18e9a394851f31ba24215e42cf0b3909624e8ee241c966a59c8f7624f90167ce8c3a41a9f8a3fe42cf0338ee20b3851e22f966a59c8f76890893e7ce8c3a3f5871a4798e463f2902e4009f8a42a4fcb871a32616391a51c6cb86702451f24e966a41490c243196623a68e522e1893a8d2a2423f242cf0b3893a43342cf22f80ce3b88a5e2948a4200c906240886424438b9a7ce83b24458b664029a762d1858e1dda2367149d8614782ce1c69c815d9cdaa8e95663433a1ba40756478d28f15573cb863018c7156fc77e82c52f32bd9ef548ac03e00c922a48381b14a0c4228b351b73108a1e22791b543dc3223d44f132978a4224e8b653abceae0c78f1143cc18686b50df25ca05604550d70aba381427c5d273a46372fe84bb5d9863617e860a12e4fc37678fc277a448b86684893d6d6466eb9b9a1209a9d3ccc5ee3cc92824994f3317b861a49940cf3cc86de3b88a5e2948a42033a1863d68ed624e90724218b664238b4659c90962e68f6a1f287a22e19d853d6c6de3d6908e310a186405815e6fc90863209095033cf3203386de3d6d6723da40cf3cc8ee20338f5940acb8614640cf22782ae2878f2a42383163b580ce375908624f906a6809095033ca1a31088067ad80ce41f81162f892f13d6cf323d683163ca4f5b41c893a3b54c8333a8ea23388dde2e187a232089013ccd0de3cc8f423d68f3286190393d6cf324358f5a0ab876e4378ee21908f4240a889e287880666d90f666a91168b4909d40ad0c624e831e3c04f334358f5a4378ee240a90f23cc831e24e8ead43cc73e2868f3e5738f5140ad0d63d68ee243c873e861880666d902a40b9042285831e5738ec624e901d43cd0d63d68ee243c82ae1db831e20199b656f966219555bf24e95be43350f331082ae287889e28690f225180ce80a8e9239ba1ba869910d43cc73e20199b628690fe57390f16cacbee7b05ab33bd893a43059ab3138c42445567325382b62034f7b1ab85b21fd4f5b4378f12011802200c803e8618f5a1d986de878873e59c8f7a00c803e00880468788a163e08f5a3b88806297894e2948f922e687ca2038b867b09d76754895a0b49b6d598ca1679a50e71dc9055437cee2437873e43590e60c8831a3ad8f8224e8f6e43aca1a57350e70c68f91435ca661b78a5e43550df1b78a5e299831a3e290d73169fa9427df02415902d41ec6ce78950573138b8631e502359a90413f3c5d21d99cdd3b8cee243a4f770b096113b8cee24394f37304a0713b8cee23cd907a3dd907a40887521cf8fce8909055408d0224358a1690190de2d08b4642750b3271874e8c0502330f907a20181162f8874e4088c663188a1a2d0909f86290b1408cee23cd907a3ddce6e7b4a1ba4088c12598831a3dd4ee343a907a66a8f761e288062978a42861902266d90d60c78ee224f893a42790b243789c220590e62d98e722d18e9275c9fe66a5c2c21f259ab091a07266a8c1240859ab091a07220199aa4358c1a04559ab43a907a1df8246439a0722ff9f6a3a49eb62fb8a1643a9ed641e42cf0b396115d9c63671385f61819be55bfc426747567320199b559acc12598c25e81c56570849e75591d646129848e71856476b2847a6ae56376028b8e5ad4e631db97c9370cb227bc406329e886601848db2718b46286889e21388167e188d23709f0609c8871146c84e2058e6113fcb46286889e13f88fe3758dd236f8e4623681e62f044ff2d18a1a07281da7d98e5a23644fb13e851a13f9c1158cdac26a5847a6ac562f92a82d957fc83a0b655e38279e4109dc2766d4827e66a427709d827268d55df0919b2956fcc4e1ce80d1311c7963018c45506ce9a377a0094c1df3606991bd472cb867be51af1de878a5794fe747383224c24fe30c791cd3f7c8621ee4fdb0ef9c9d312c9122e94c477c08e96358823b08e85d27b94aef805a33d28ccaee28c85792bbc7ba24e966a591857a24b967259591ae2e19a022678dd637795e27728e9a31e8c4e57f9ea60b0941a73b96620c69b4a4c14a334728fe23f98fda3f783220c787ba4c1941a218967259a96fe09191ae16e96562509dea577884e2e192f622f815656f9fea391973e2bb8af22f08c463128a3146bd1ae1dc95fd577d1ca3f98fde7d383224c1920e93a52f77b48dd22e1a3fd46bd67215e878a1df941a7a995e13efc0fe5c647bb3ef89324bd91ae15e962e0c7892a1ee85ba577964a596941e48a920e05591a688c9671577c93215e962e0c7892a1ee96327a995dd58cc57a) (ReplayFast.packedGroup 6 0x63d829e09a841664180620ff84de62d990a078800264086d634340032338001105c00a6358fd609e98f6629841663b429f00298d63f5827a63d98a663b829e105caa230b84220dc99127868d0e8b3804e62d8476137990263381e264288ce2088da232e81510a7c00a6358fd662998ee64183fe62d81e20188476137990a29d8bba0a79902219a44e2338d9e38f8e3228a8afd0a7c00a635894a2558846787807a08b893663391460858655018d90600298d662989aa2cc990222588660a78f6e8b2991201898cd0a7d90262d98ee27e990a23b84b68564063629800a635827a63d8b32640886663b83fe252895a018956a58a8d921028d2e5f698e615d833509ed8b61319906629800a6358fd61a78416633827a26c829e63b894a07885f62119e1e2cc84de24d990a2ee914517dd8ee62981e2131990600298d61a78416633827a0fd990200088ce64286263db9911131d8a600298d61a78416633827a26c829e63b83f6131841262d8fd600298d627e9e1a34384de64088ee64288ce4b644c71a78fd613185f663c44c7254895626b89b217aa41217943731088371105c94a25589b201c82a208b43af2ad8c35075caca677400b13198f6002900e3fe400b62981d6641800a402835240784e5002d8a601598ee0f98a923408ca232d900a11d98b607880ca0028141075d8ee01583e62a48d023288cf634b84c663d8a0227f861207598c6350990e40898e61058ada02883ae198865e63f873233e893e62d81e246491a21dc918d33ed8ee07a8cf9350c3e60158a923408ca207598c613198f635098e602181ea0324d4310583ed184c86263b81ea63b84c663d8cfa6438ad218490020d38c2e63c860a6444613184900933ec0560f98a9233e8d4233d8d2e402847613198f640898e61058ada40e990a2ec85c613d851678598c540eca962c35023143a3ad407c94a218886664088ea8cb4a93402847613198f60cc8a922a0991230b9905403c94a25582929364d972198d95402c4c663d900a30a9911402d8ee40284a662d500b63b84c663d89522558c3264183ea08386ce179860a63c5003254894e2a595a53feca020b641d702081d60324fdb26b8c35184c35213944c72548612187862217c98fa633991263c84c68b098fe3db990a62d84c21d687e215e4fd728082e1131c952255a18105ccd12330817111fc47e6bc449b3f584c66ab849a6b144c7131849e7174fd76b49c661259cb53f2e37e863848271c44ab8df9ca111ec47a12984b61209b9d11ec4aa6a8847a6af44ab12184aa6a34fb312984b66384f8b788a3aa0454f832719fed3dbcaa62794f6328d8a3a2e74f33270874e8e34e8b2528a0d247c9c23a2462b1a8902d186c9aa2478a0d185c62a18686166cc86226d945ef3cc926617b4f3349c8f31186c62a18586121869b35348cb1a1488d213d5cc121f44d2383a8d221124f5358c8f526e984826e44f53129848e7164f4328c91c62d191b93cfc9ba9214527149a4793c8d5c25674d970168d95000c05a0004e5f1648e5d3c7ca1a5ca4c531a8a3091c2c956314403f00f8709388c4d63884e9f01a8e9d3c5c41685a4ee724b802104dc1368c6446b04d84693b8d5aa5824ecb288a3c93b1c9ca67c4e5f058a231314c9b287d4a8b2849f851c2c03a39745db285960d155c78a84f44bf31c8de27d7440331485d90fbc556834420b1c2820a78343db0f383ca93e43d70f583da10083fa0fd99ed0f6c3d66789c120ff9c310f5c3d60f683ce0f49a410f6c3d668283de72743d70f283da0f59a190f8c3e22a284be0f283da6ec43e33b1a4e60f883ee7064ec76dd9b720fe9b812a2c3ba0f18fd9297ca0e26c8305294c36a0d98a3a005846d267ca8a83248db152a0e1203c7863b9451f1149dc50b3c94e20340cf03387e21fc9cc1033dca21f99d29011cb921e18c7d008c2ce03380223d88ee23da8f823e48b863dd8c3a3e2804624ea2423db8f564798e6e817404700882ce0338f623b88f923e28f823da8eb616e920a3dba2422978a422daa189008c02242580460088ee242390862e188da3b5815e5728e4614748db236a18624f893a405906a91c9071236cb8630f8806236907e0458be224ea24241c857a4798e6e89c48db3ca893e24e906a2369071011c0220339049008c046008a1863d440470118022861831a3cf4047008a1863c78ee20338022861878a2e18c3e31e8e9a394a34a0c68f228908f15008c0ce3b88022011803e00c899e403a256410878a2e1903a30f8c7a3a49eb60c78ec6890893a3eca05e407499f0338ee229490621de831e3b2893e416893a413899e4144f032e18c7d294ca524458ee23dd8c3a7b191063a68b86394831e3c0a24224e8a328c990c53c7c31a3d04a531de8a523c78f530c68f513c7cf7630e880666d910e43f8a162fb874e1a88c663a18d8a1fd85a68908fed294ca660118f1e179831e20199b686e8e927ad8a523c4c71a1954a532978a522e68a42299880666d8bfa)))) (q (q (q (ReplayFast.packedGroup 6 0xd5859e6e942030939da20e3a2da1a582027ca4b1326d8cf511ec47a2c44ebb01a840e0d94e3f89d84ab3f284a938cdd0274a85fa7624e132c78e392c4cb1238484c256c4e136a484926ab4da38659b921219be1187cda21879b421819c85187c61e17c9b3d368dba671a9b25367c4b66f84d9301a8365350e1927164d072278a8933ede528464cf70649dc132eca4629a8bf9326ce462f04b9701ca2c228f9e412ddc1625cf4b5b0ad9f2d2c6c2460a54b1311e9bb6719848e6b447a71a88fcd13edd227269c6e74a9d266b884fa2ee8b751e6d5c23c8879a1e387a651a479b1e694492becafa2c49b9a1279a9d2c4c4c21249ab92bedaf66fe848e71e46232be862272485f26ef462318885fa6e84afb72a9ba61829c852bbc9ae2cb94fd2a6c11676c89752a4cb463184a8f152808e24681ee04a81b12a0ca821e1878a50b4a835af878252d4a7b2468941031c0c6326a0e90ccca820fc8331148cb1a148844929dc0523414a2b19989bd0fbc4120fb49ff2ab84de0d6461714e81f117bc6168b085ed0f2c3ca679482733986991ccc6aa1cc463b1aa8639208ca9e2a681151abe43a40d468b29d8b122be8e122e543cb0f29c39178cd6a35e43cb0fc9b790c1c9568fc42d720883ca0b583061ee893a0708a323098c2a93d85e22a49ffe8158689178ca3227f8a8d0f2c3061ee88621ab83060f296027ce941e28c893a592a2260b58be257991ae178874e1f0c6a288e45e30c1966e0b5a2221b580fa7ffa056309843d0f2c2d60c18ee60f28a3224e8b722f886de1cfa0a23a08dfa17887c2592966e889a2221b595de3d787ca03347c30c187ba24e82d62f88a327b087c2208902e576a22294086d63098689208c3061ee88621abccf679d45e30b58be228c873e0c18ee60f2a0a23a18d8a39f8e523a08dfa1ee893a17887727b087f61ab87c2576965e58f8b462f28f5e4ba47c3938891e0849e7657446af1a783060b5a502309868a1ae820d1a2c0fa10f45e31cf86de2dc964a59b8b461d79cb50f2c7ba218893a28c8a162868fc658f8c2a2bb43070c183ca093a43a1b48f361f096250f2c2d630a830647383ca588430728c830608386d61788eba3af868a46a8a7a7f78cf91a2c64241e8a2a79d45e30c1820e178907a1a29e75178c30608386d60f286ae178831e32e46af0c793f9178ca321df9ff63a88d8a92d43cb1ee82d628c82464839d9e7a69fca17889fe15681a620843070ed82d60c1822666da4f630a829a0a9806e209809204243070c183b66f4965e0ed82d60f287ba3098c2a5768af61ab9c9d0c1c3b66f482d60c183ca46a831e35043cb1ee886230a8c2679d9e7a78ba11e0e783c90c1ca3228583b66f482d62f886421ab877e7fd9ec23a4873677287ba93882127d582de30a82c236442d728c82d62d6a1d60c18f124734307875830608387ba28c893a24b8d9e592966e59696662d18a1a2bd884e22789c22059eb1367e1d60b5830628c8a931df9ff63a88d8a08386ae367a2222a44d9f1d387f530bcb4658e4b5b0c1820e1ee80be0c7a3e20b586ae28ca1d62d6874e1d79a0e72582928228c2d364c7ca7264b5b483941e1c694110b5cb5a0c783062d6a3e2070820e350824e90e8c121b48f3630d87c20b586d23049e7679e8932858a11e925961a63a991a0ef98d90b5d416070a3e228c8b725028b4664b82d51f0c7c28ac4d434fe824648395c6579902e1ee8a322bd8d0257489265758fba4724d032d1a1b68694b5b0c18a322d682221ee886227f824e30486d279e8c3633da4320b5a4961c24cf730486d279ea2e60938f3690e821a5409e8624b92ce1d7845e04e87b627e8ce61a54b5b25d8a8f28c9e761ee95e640b95da46a893a24b95d240a95d50c1c6d60c18a8e2d68cf6340831e79d91a9340de764fe4cf71b58a8e2d69fde33d8eba3af8cfb0a980f24f64cf72a383060c7897628c8c2f30b941d32ed41616e91552a3c30628c8a2a2a38a7a28c82265888c2f1c6831e5044a931c6965d2a3c6d63b980fa7f18b0603e82a209082220dd842a0d1a3d129ed1ce0898f1128ac7ba28c868a27fc2125798c3e0898f32576468b1b5824e304838e8da86920809e7a30486d68b986890c1c6d628c824641e971a03782460a6920e0ad83020c1855a06381a60089e6e2088fae7ae48231d3875e1a8882257d9d1a57e8b8658048231a8873e1ccc5d2736464b597964e2e19665191c54273e46271dd877e5ba46132229f9d17dc1ce14585c5018c50e018450314083ea0f998b1140d8a20ff98dd131c94a2219e1d075c3d2075441714186490f2c42e0f8820d0e1c91a924429f2b18a7a0fe8a8d09ec40e84640630f286462b38385002c50283d400300298d600096fe00298d6000806a63b89fa254894a2559906018990262d827a644829e403841e6339e46256990a23b88ce55c83d218398e663c865e179429f00298d63f6827b254894a9094063252800a6359e1e22280033f598ee00298d6629827a) (ReplayFast.packedGroup 6 0x66aca1a901598b5ce9131644d48e2d1949d642c5ae565590785794c9398d90a6418e62607590f640982163fd8fe5fe876e5e9590b52694ee1dc947d641c78a1e89781640c7a21e2978563fc78a1e8977563ecb4a2d4987163dc8ea04558f323a897163bca3e79f58eb2ce8c59639e14a52351c32278b8647058e3313849a3a48fd5637d6021a451c32888e063758e9247088f5635d8c619558cf8e78b69631cc3e2714d9f1298d9d62dc3ae0d64b6f11d8b6d62cde9e7fd58a762993ce2d493a9629cb4a2d393ad628daa21829ad961ad86a2d28b4e5fd586b6068b525fc58674dd90024de4b6f128a05a8e78b6d618cb4e3414eeb3019dae3598ee9378da023788fd5615d7a25e4a4725ec58277778561208ca9a2088c355fbcbee12c579b2e1a0815ced72a46480c248e572b02e80b655357075c18b8a2e196a55c1d8022e496ad5b4e1be5de56c31ea96915afc7aa74b500b2728c06402568f1e79569402cb86213900959cc5866cb566b2fb980d598e47688b56472d193754fdd3f61e1941d58fd15a16391791adc6b613c563b21088ed58cc7861dc942558ac38e893458b1629525589c5a21699291588d5da4a4858a5ba49e316389e21e19f092a7c1162a69e222a78431583c0ba02f92e5034cc4e034490b27e89093e5c2928b94f3f26c8f3d0ccc0560cc403f009803d1e4c7923e551772939175315c78e3154e37286a39106eca2206e4c833138c81106c41a9254c871d68e35034c79603441230488c85271c9c68c0560b35f87f5580c9322498ce557ed75224a972d43dc5ba43d55f74db876e4b2541b0c694f146ed1ba5bb876a5f350df2cc90dd011cb925068045393ce4e4f750732e4907157bc91626f55e782e84e5577c89e7e84e4f2638c75346ce4e2a4440716c8c4e1dc87f635e8d8235a8d1a1bca37a10155db16e858e47c55cb775872229b55c70e38435570c8ae84252731be9e6d499d26649c944156cc01221755ab1a89461569c78650f52cf4b3a3d1567c5ba16296d955ccc0e53f9dd67e44adf2bb9dde2b789bd52fc77282b90551a3cc1225294be1a351bb1e191b955acb92506a02d540c94a8e78b2552fc69a1b392452dacb222da542f2e19031508c02282953df287a00d499c78649953a74e997061da968d4e9c7761d9969d4bcd2161dd91f14bacb8e6c752db1e1858e76b92d31a89f0949cc7821dd9465499c77e8489421465cc12465522b1ae9ca5474d28e53a96e6056989e6218ba606d8b926c74c9b2e192f632651cb86e880e47451bb1dc969946bde923de471f17384421c7518f53a94c64fb887a52c51573c093bd21ecaf621e51172d8a0e5441c84e7c450ff1ae86a24f750f71629439433cbe282850c764590c317c98d942eda260f79c1d42dd7b25e490325e850ab2bd8bc541fd1b2067804941cc1627d74e5b8f78e5a8c1506b2f08e463928dd27ad9db623f505b7a796053efd05a3ef987a2e296d1416e07a6254fbf2e48b865b64f5f8d08c6d12fcb8612f45e31d9873a17487f617886f1324d0fe43e80492fac16a7d643af2a883ad277cbea32442c71e882ae3139059064d7ee619986a0b1973a86e8ea2362877e06489de4e941936188f5e52f9866091874e0648f7a3ef9571418cbe27bb505b1d080d13d7d7ee618986a1e28f5e5ce831a0c793a619598661d3893e86e892e6098e9a3a898563778d8a2e1884e3de890257b95713d7c2c661943130c786550b1c3120b196c10c4d05a4e98312195831e7d394bd0c4c31252f8f5e24f986224b9572609985616c8af62e19bde7be505b0c8831a195831252f49df61889de382c32219549df24b98562e189de0c694bd0b1ce0a0b193a5382c3220c6865638294bd0b1cc3e618858e2e282c652f831e195893e24b9826615884e40742c71d382c5382c9de2e29861277d0ba42d89de46193a5277c92e615893e609884e3828e9a3778c3e27289dd382cc3e86e8c7a5ce87627af49df23d890227781563829dea09797390b1cc3e4188c7a3a89f0e1a790ba42d82c60648656416892a61550631d887727a29799064d0ba42d91867f289427d58192067821a0889c89416c9320c898624e985ba0c794be0918fba35e874e7678fbe1d895721ae87f5414c54e785504f13c84e28e7a2991a0c67e1a08ce5410e0ba7f5503719a8ce5317cc3e301823e1eb9ec63a48e967ad8d623178c6a902a08d407c7b205a973d402dfda2778e09400cb8630f8a1a2d1889e4798dba39ba35d3f5c7a24154fcf27280c24bc4fcb3f1988e2e396ed3f1cb8a84c4f8b04d8a0d26ae0ba3e2a26e25d461b02989aa283861a6f14faf249a4522834f370f883d601a9e453cccf321af86a24b44f3354c86aa4b54f237089b39181c77e1a89b566f686067374da3007802e1b3a43a043491f0218aca82144b3284891d126ca1e8bf44876629aa60f79acd11fc49a12184b2120847d12cc48671d84ae6af448712c84b61219ab5350cda23504f138009dd1350cd426e94ebf)) (q (ReplayFast.packedGroup 6 0x868222091971a7f29f7e0ad9e7a15f925a7fe90f224b83460d08fa63f299b1496c1561d8869e1cda2461fd8d7a91690e21f1a12e1d691ba8ee9a223858b8a54a50e380081a6438457f2c6821a08882465c69fca440959241f9186800857e621928e5b98b92688507b4019e7a1cd823e41e94f25db877a1a8925a0b0875a28c85a61fd8d7e0c7929624e893e6d29876614a1aa626525b79e976e53c877a1f2a4625f387a617486d630c9cfe0c7959a4a58af624f985141ede7a1cd92c60b0875a28c8f021a782a6084822656a923224e893e24b86a25d797425cb98625d44f0347b85a63c087f624e893e24b9b4a41e51ef1df878a518507b35f91ee2e1985a60da1aa61f4f031698f0245f94621df87f635e8d7e7b492f636f9ece53589d627a89268c194c53c0c5a61e287f635e8d7e7b4907a3018f020c7927a249892a49a925a6d2a1aa19552c779e8c161f2a4623808de228952331a8907b0c79211378c93a24f892e3788c526154de35c097525d08de25cb4e03520946246b87a61b593ed289c31e48c8c52484423f53a989e40b8a2608f8c0631497c60b0831e4a3893a24f9b4a24b986e6129892621884e25189c2380500741e92c640180467a986be1d68a3216987360c891ba24f892e7ce893a3f294be5db98525bb98761dd979a1fd54bf16991ee1fd877e1e1968947bcd7a3618dd27b48e528c9985a60a974221395bd46edea64a592124b6877e47b87f67cd8d7a05581a69169279011d89e7139ea640b8c0624f892e7ce893a61298865b9804661b50074b1907a52f82b61cd82ce71c893e24b893a46e90065b2985261d96ba5e6d88e5b7c89e2138d7a5b5cdd28ed56cb0ad82ce71c893e24b893a40191ba1cd979a35e96bb1af87f5401ddfe0ad858e0b681f2084818605d96ba5b590063f296ca88790325b7579b7b49c6a5ec96067c0979971cc3224a59bf348c9bf23a88d8a1af9c716fcd6067c09bf171cc7721cd87f68dc9f4e311921146ec76281f91b971acdd27b490e65e49a025e8579b5b59f4e5d454bf4b1907a5f1989e1dc8c4e0c8928e24f892e24e984a621986e55a96e6506c18607c52c741e915652f941a1d68a32169831a0c8917e24f893a24b94b253194d62d3cb4e4b154bf41e941a41e91560c89bb224f893a24b92e30c6948252c94c652f94d5455c31a53a507b1cd93ce4f585321d68a32169907a7a9934e30186a21df92da1fd932e35e9f367b481a6455507b4f38a32169907a4eb98a6872893e24b939a4ef92c76809f72871507b24ea1c914cd3d64f387364da92c671a93ae71c8e9a3778532452893e24b939a68093bd14cd3ce4da87364b19c723a88d8a3a68d3a3779c6a4eb877216e87f61a7936a1dc86ba1a892e24d3907a304825e4cb9dea2e281565e685324ef837a245870a26f5c737c096064d39f4e4cb5c6b4b18c4e1dc893a24c8926452939a4ef85ba4bd884e35e8b761fd932e7d39c671a8934d4b1d2c6872893e24e939a4eb892e37893bd717c31a51c5c530c6832245e4e0386a8e016e7c3226e75c4f0c8928d70ec31e4aa5c333358281708c7a24865c1f30fa445706deb61764c9732595dd703c89e38d5c0b0c89bfb195923631089c56fcd2127d391ed6fac1927ada05d6f9c3224605be30c892bd6f1ca1a0645bb30c6917d6e9d2960c893d56e8c3228725b9f45f831a4525b9b4e299870c594a1660c3220c79299124d9826668492661518b52494a22e49429322d60e55b4057047805519bd18a4668b8a468438b322838919ac66a19b55b702595b56e4c40e07c420708185dd6e1c06a7905a970ad9a956e0c0267ec401b00685dd6dec09a77d5b77026892102ac0aa8595b732b8853e7955b6f104889201aa25102ae11202b80a96d9d1ea49d8b924a45b532b4891a7784e6b0248e696a1c06a89b5a572d29561162c58a6a181d266443670da836628e9fd102ac0aa4a24bab82da2162ea59a707e828a08b458b07281de66943cb0f2858a0f183de670458b6fa9a560f09c39160c58a15fa4661609249162d19a162955d6d0c3164e0403f00fa33211c5b3f2cca4d16cedf6e77a5b372999a996ccc06a85c41533998691052ccae001c14a00181516cbc12a6b6c1ae6b69e3d1e4c23e1e44cb304a8cb1078c1e26bc5b2b0ae822d6c9c10a58681116b6c09e06b5ad340b86aa4e04f1714d8f156aec862250483f218883d32cc53a8d843330239ab9015c05632c8331051ca860515acf2219e2119bc66e26f481b11d8b31053c05e05388196afc0720ba417304681d602281716aec1ee0425ab711d8b7158fcada7c5457f15fa4654fdd1a61e093f543dd0f658f5ab3246a0112cecb3a9155aaf44c937202f92d5056daae849815a05a92416abd166524816250a5aa36a8832269d5aa70ab80d16a8da26195881645a5a9f53294e620594b56a4cb2a8a9813211c5a8f0ab91b569dd2b64af88164ac5a2745b83224ad59f34dd831648f59ef42c8191679c77245859e31e2a141) (ReplayFast.packedGroup 6 0x265c9260ad82ce1cd89961dc8b1216e8bfe4b4a1b92ffc5ba1dc8c3e42fa1a63408e6e3a18aea7b48d8a5819f6a31e87f60c8930e2ff8b7a1a786ba3cc8f1a0699dea10f89b226d835e33d99752c4cb1286e8c463a491de44e4b131dc892a0ad8c3e1cd8ec248090068698e6e0b69ed208a8c7a4728b7a0699dea2c49b39265c9963ff8b4666a8e6e7b4a1ba0c893353ffc3224d7499747d922286e88ff2d18ffe3a4444b0ad844a304825e7d39ebe0c08762055899641c8942218907a16e88fe0c891d5477deb686951d74c691d64e8507b41e926247891d7416a1a541ed0ea23f858e477507324c82da2929df692a4a4b029861a2178a4a2938c59265cc3e2658af20c88fbb48990ea488499724c89963ee83224d84fbb2e18c7a3a68322377935a41c9311265d2264879c06475444b0ad82ce3ee8772112a1ba3018c461a880d23a58ea23588d8a76987f626585ba44f444b112890241e90cf43a90bf0c89341240d20643a9201112c7720ad8c3e24c82da084926a240844a41ec3224d1444b16e8b864398e9a0c88dde112933d240c77219592063b091fe08a8b86439884e3a48e9a35b8dde23d890227b889a05586f66ce84427714fbb30f8fba86e877e1a88ea236287f616e912e489900a43a921e24c92213eed3360c891f523fc7722e190e63ee8e9a35e8e4639b8dde1fd8bc623f869e2ba89d24338c35175cde60d187361759e7a3eda46230587ca41e893a24f892e436927a0b190bd49ed27a86990ea4cace825d297264b1cdfa5fb527b5cd81924399e9e17650db429871a5ea90ea06450a75bd90ea5be507b175834679e87ca305a4623ed8de61cd886e41e90be51690a61768bee24a89263a0944e5148dfa12c50bf46b871a1e986d64fa50a7515945a4bd8e6e176507b511871a51e486f1cd8d2624a892621b82c60c7900719591fe4808a167078bee3aacb46389c21237d4d2721b82c6349831e4814d27439831e3a49c1a195486f0c786561c691f5175cde60d1875e30f87361758ee624f893a24b8c021dc8e263a990b21af8d2686990ea39b8e823a18f7252a94ce7b48db636289ca5819f6a31e87f650c899a2ed81f221b817a06088128878971349d4ba34994a53a9d2ba43a92b5389c7720c682ae389a1a639b8cda7b49f6a268a049389d3a24e38d272e190e62138e9a377a26a2404c032bc831a2dfd47643a94712bcd362228d0ea4d745d711d834630f873622888f224a892641e87721499a268698e6e3a19ed2362a1ba5819f6a2ff85d642c86be0c887f6457915a19585b245486ce229c38e4018821175e1a63a18d8a44692a64a885ba1fd8d021a786ba2ba940266045271dc8c3e0c682ae0c78ea63aa913644ea1a639b8e823368d6a7b48db61bc86f67da8c7a17589a2261899a3008b7e0be9e321498d260208e262bc8875228c73641e877205988a21af8c460c8915e45c90ea2e190e66898e963a68ea224c9f063778d8a45a87f62728fce21390f645488f61b3838e226842a10e84de2baa31623b48a344692ba16e90ea2e190e66898e9a24c8dde4ac844b6e29f5d059c77211d8c3e0c682c60ab831e44f912a43a8b864399bde44e8e923a68d7a39b893235b8dde44d86f21bd8bea213912623d890227488a22298166828844a17e8d2634a87f63238cb616ca22a0e080061b3838e6aa507b41e831a0c8916141edc3a44b4fff7ad99a9379c3463799e7a40b8fb63ce82462c69f7e7bf9fca5c682220868c321f1854e066818e1c695868a48e153cec71a3ce4fb787582263ed4f3b5ee82c65374de70d187363ce8ee624f893a24b8de60ad82da5068ffe1d8877e7af902d3ffc21277f8c3e49a907a49d8c4640b825e7b690be3ff90a655a90da8879879429d83e429a21d3ffd6da3ffa21d42fd0be887819149dd3964ea93ba55a932941ed78e5e797ae55a9695379c93e3b98c3e3988f9a37990b20c694de3df94ae53094d2213956a227943a8ed81f2375817a0609eb6887a3b28ca4de730f8a224b093964ea93ba0ab884e286889e264e3b607c8dd637981563818cea2644f9b4d9831a51f4f3b0d1875e3e982b60b3922e1dc82b61cd907a49683223ce9dfa7d3902e86e871a30185d20348e923a593c62768d6e7ad8d627a8a4061ba9da62f88b42110823225d95e63e68301496c2b630f914642c8c46195902e2528c120979f4e26f830247a884a24581565cf927541ec2b630f873641e832249687f61a8902e304825e7d383024ca82da084926a4f19df621289162dd93b949aca16707525b0ad8c3e35e8d7e7b49eb686e9f6a31e85da40b8bfe4f1825e7d3830277d932a2458b924ee507b0ad8c3e45190b21af8c461fd902e35e8c120979f4e7b4830241e8c7948bd3660c8922d41edb66195891677d500730984393e9cfa671492c13e9c31a0c7914515fc34211e4347401907a0918b1a7df9efe7f2971a088821a30c953a0e183466279112566907e461a00216c8fca68892950d1defe54e8b1a))) (q (q (ReplayFast.packedGroup 6 0x3dca07536ecbee6ea4437132844a1d6930a16983462dc82c24ec93c22278b46286939e1cd82da0848a8a4f2894a4378ef636e869e1a886ba1f893524b98afa30486822088c2610d4dbb2278d4230a811620488d236e8dce3748d8a8e695dd3bdc7123e24c9b0d1892e24e893e132844a1cd8ef6326831a52194b6536a076213889e3dcd6d639b4ef71af834624b893a0b0875a2dc831a50794da2d2893a532889e24f94b60b682122a294e634c88120458c2630a8eef74f88666914d33227884e28688d25b58db9326c31a5324b93112862715d92ca0c7914d15dc31a6f944cb11283461329e7a3ed910e44298962fb857653b82462c69f7e7f291865c682220868c2a30c9292565a00216b9cce84b90b915dc57661c893a8cd45772fb831e4a4893e24b984e622884e12c889e5b58de9132cb9215d844a0d184ca24b802277f82b644293d259b875a50682da89f90b26258b5a887817e7b6825e1f1457711283461cd84761d784ca2e49f3a7a9892e40b893a1a898fa61c96ea6228626286857622787f688e8d7e2f88bee36f989690888d12e4c44a4f485d70c694ed132c44a124d2920c893d1112c346112875a124893a24b893e0b087361329e7a3ed85d62e48d323d74b9330f85a62e4899643c8c9a43a932a8174de74b18e81326d4524169735175cc3e40ba1ba1c68e926fa965d132c346124892e24e844a1d682c21cd8c9a17584ca7ce8b924698d334b695d243a95d52e4cc3e16989962e490ea817968239b9ed22034b93169973659f8b862039c2685f44cb0d1893a24b8736379834624b893a3b9873616984ca26592a64169345175cc9a0d1849224b893a112875a30f873640ba1ba1df89963a49eb61759f3a2e487ba594964255a95b92e4c57681796c5175c346326902e86e8e927ad849224e844a1d68c3e1758b9281793a9326c346112875a124893a2dc892e3b987367a98c9a34c8de7337831a4bf90ea4be4d337a982c230f87361698b4a1328ea61e2905a4e8a05e39b8e7e7b48e522038c7a2f293222de8aea1ed8d99132c5a624f8c3e1cd90b20c684ca43aa05e3dc94ce39b9f2e7b49f62203821e8f49431132cc3e52e94a62e1884e85f8e461328e49337d40a43a940d326c4921129ea60d1875a24e8b7224b893e30f8a221cd85d62e492c262993ba4ea93961e299aa286889e49d8e6e3a087b6374996257782f227d4b930d1844a1d6849224e85d624b893e3b982c230f90b20c68f7e53494c2537a05e7cb8e6e7d891e60878b928f49439175ccde5054493112875a0d187361249ea613382462c69f7e7bf9fca3ed920e5c6821230c87628ee9bd284b926a2658e1654d44cf7a98c3e1758c9a133912246a87ba4b6900a4c191a5133dea630f85a62d2899634c92062408b8624ca17e47f8e461338e49132cdd27ad84c934cdea6249920266a8e6e7b4a5064724c9b7a985ba0c889964bb8b4a37993463268ffe1d88e4634ca095379dea6249934266a8e6e7b4880e941930d34cc15691645d77a9902e1c689961758ef63bb91c6195857647a87be54145d70c885a24c04493112875a0d18c3e1cd85d679e8fa64a785a62d29006124911a42c86564378d3245c90ea2e19a2685f89323918e4a133916934cc92624a916e45a99aa39b8e7e7b48e522038bca4568aea2bda31e45444934a78c3e1cd832212492ba3a98b863ff89323918e4a4ac84cf3749eb621384cb8efa3f5124c3224a78b4a1698736249892a3798b724ad92b23a08e7e04f8dca34c8e5213384ca235a3da0d484422198491401cb4a169831e0c6900644f905b2e19bde391a17d401c78a30f892624a913a44d8bfe66a90de39b8e7e3a19ed23948d8a7ba8bca1fd91262ba8af61a795c64474fff2e18c6d3fccb4666a4de781789264ad45d7112875a0d187361758de63ed8f1a4b689961698f5d3c6cf1a24a89263cc831e4fe945a51394522d28fa32fb99d13d7c2d64694f33457878a4014f1b3c6831e51593fa5168b863d7a41d3c6cc3e46a920645786562e1878a5d3a41d379c7360d1875a1758b134a785a626588ff23f831e0c892a5265e1ba1df92d123fd12a0c6915d175d02e86e877e1c686a23a88d8a1fd85d63eda1d9175dc524a785a2451444b0d18c3e1cd875e37985d60ad82ce265844a24f893a24b9dfe50682da0848b120979ebe7b687623b0926a3ef819223f8c792c4c2b60b682122e99dfe0b387c679b830a05d8b121dc926a3b08fbe49e85d27414ec3540a21e0d0834a1394b1342990da4b68ff288749970ad82ce0918b1a7df9efe7f29e7a3ed971a08482220868c321d887c6066818e153a29249a804a3858fa1112c34617582b6379875e1cd844a23c892a2498996304825e7d39ebe0c087622459df62c48bfe33da1a639b8e827b48dfa58183224c697ee4c94cf730f819242c85da416931d2ffcc3e19590b22859c1e2fb91363aa91392c4cc3e2c48bfe2d199aa39b9ed220383224c44bff67b935d2c4d12e42c8655) (ReplayFast.packedGroup 5 0x7d39ebe304830226fa2a2576a4ba1d8815621f93da0458be230a8e2a1a4837a22d86be4ec93c2243e46e4cc48b788e87f62d18d7a61796ce34da4c51dec2b60d195020b3873625082da084822a08788b62a69db22f88c2630a8c1a235877a2d18a9239e8d56243939e5e5863a5cc490f2e486a23bb9d35235c25e87e907e0c048b70ad8a468b18e8a22d890e6ce45e710d8346132844a179893234c88d62fb8fe68d98f1e3a0a3864e74f1f2fb82b68d98e8237e9f4a9384d3310d834611284ca1798926008875e1cd8f1e3f985a62d29ea62e486a288e87621dd8f4a0c88f0634c4f4b3d295064cc4f1f25282b620b8b6a437875e2f881162388e8a1c4847a3f945e71cd85e61de8de6218892a1ee8e0b235a41e3a08dca37e9fba4538f1e4f04de72358dbf2fb8cd67c68a91335cbee7ee84b24e748d738293c9179cb721d782b625290de179886224a8ef611e87b9179c75e7a982b61cd82da084877a1798a923a08e7e3a18cd63728e523628fe62d185a62f28de64538f0e3c1921649789ca36f8b0a21988d5379c13e5da999a0c888664e745e70ad82da1de8b4608790de2f881162a688062048a3e29185e66288c9a35f8fe636fc5a604f914e1af87f61d88d3354192f1326cdbe7ada3452e4d2160c893511dee25a4ec4437132844a0d1873610d9e7a3ed8b9224f893a24b877a1d6a46230587ca32694ca53694b66a78b4634c4c9b32689462858bee3798a923a08dfa12c983a6a39795379d7467eb97a5326d7c2064976262082ae28685d264d91b51dec93a1de941e53294e652d8de6907477b24e9e7a326877a3d7964a3dfd65a05aa46d1decbee9078e6e3a08dd237e877a1a8974612c97311decb4a169a23a1de82f65d197325779755326c192611976290d966662086a216996de1fd4b9310d83463ed9e7a132844a1cd8c9a24c8b921d6a46230587ca373948651994e61e985d22fb8c2a7424dcf0c48a163df4b932e4941e46094e652d8b4a9078bee3a08e7e37e8e52938a3d60848af60a986d64fc4b9379e83122fb8dce3f885a62d28b91326de7a1cd8c9a1d68c163e29182532946653985ba41ecb461a890072fba2393e2e3ea28683123dfcbee0c792167eb9235326cc9a507918253294e62d2813e2fb8e366ea889e52d892a5364c9b79e87368fa8c9a373c6a28ce4c9b3f88b4616983122fb8b9388e831e1de921510dcb9224f84ca11283461cd893a24b8c9a4b293b24e793c2213889e10d936e)) (q (ReplayFast.packedGroup 4 0x7ad8e16083a41e5634523800854e0d08e163ea451f7f29efe1d6920e1bfa3ba2dca12e11ea3210acc4360d182b6132844a1cd85e611d875a18e892624c82da084877a79b82b20c8851e6fe42b33d18f4e45393524e793c24db85ba1a8884e31085d21d985e21fd89da27b82b235e8d7e3568d6a3748d527ad864e1ba88f63878c6a2b385222c58be6277451f0ad82da087822a24c89260b386be0c88f06485927e497923631085d214781163098c2a7389ce62199a29147c47620488e21f095da800851e6ce47c31d985d2272884e1af85e21fd89ee0ac8d7a3608d5a35a8dd27c1864e1ba88f63f38d2221c477b24982b60979f4e30490720c0463b179875a10d84ca11283461cd863a1de892a702914e4ec93c24f2936e2d1890e4d485ba2fb87661f0490f0ad825e7d38302055890d1dec63a0d185e61d684ca11287367028de64ec463b179875a10d83460ad84ca1128736540877a24a88b62e48be230a863a45393524ec936e16e86a22d1876688e463b1afa25a2d18a926918e7a0c88272355921618e92352e4c1162048b9245393524ec936e16e86a22d18c9a1d996092e4e25a2868b460c8927e48d889e81d9f1e23448b720a892a25282b60b3825e) (ReplayFast.packedGroup 3 0x2d69502178825e08187c64e9817e740905e174903d178c2b60b69dfe7b68ec10ecc4ca0d1844a10d82b224e8d7224b802224f87361d69f3a7d583b21788bee2a48e8237e84b233590ae7fe45e361196666208fbe169a2067dca0090ecc44a13284360ac892e0d1893a7ce875a2dc9f562e99ea60ad894a0898ef60ec86be1a893510ecd0de24e8d722d1892e77f893e1788c2a1b68a9a28d83b22a745e33509d425968b8e469452369181de6b942b310d84ca11283461cd82b279e8fb60918b1a7df9efe7f2971a088821a1a78c321d8953a14895da1f1a12e1fd875a35fa3ba))))) (q (ReplayFast.packedGroup 1 0x8893e132844a0d1873624e8d722d183b21d7941a05f863a3f087c609185e60c2463b0ad9e7a0978302179c15636f988291b96e105fc2b6) (ReplayFast.packedGroup 0 0xacc31e4b28ea63fc892a3a09aa2372976905fc4360ac892e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,18427031855117),(2,10492577332614666),(3,7081983121665035268),(6,25012299397),(8,105667),(13,17211330238611),(15,8246085729736340),(17,6590420649804313),(21,1893062915775273481),(24,10351840919839271),(42,16039869501607),(49,524607676662008246438916),(51,16243346167873),(52,8735442103834),(59,3500750621911618697),(64,5921439236297348),(68,13766483845257),(69,64072388),(72,1838984329988415503),(73,14177053777542),(76,17208107947659),(77,27702433451),(81,3840053625231882),(82,27016966447117),(83,1804118820301838858),(84,1163494810061402775557252),(86,7259959083433999),(89,255434655556538202248084223519),(92,969860914154058030605),(95,49614913),(100,28507678796),(109,14179607584911),(110,1173497048748112227342),(113,9293627406424585),(117,20217631886863),(120,4258020139959853577),(127,3501278388703014031),(128,3429292679001625241),(129,25012299415),(130,32932980379),(131,23129511976),(142,10915272582786585),(143,6414433965367361),(149,4440069733091471014),(153,6414433838246534),(157,6627326236325913),(158,15828877396617),(167,12674429056479793),(172,68927429699530577463290982072332305),(177,8744166256159),(179,51213466),(181,12049034019372),(190,10066995192540174),(191,8810551945543311),(193,55407795),(194,49888910),(196,14587878474271),(204,13766481482372),(205,20217631100425),(206,10488935200871949),(214,30646815381),(217,11980319314085),(218,30646816933),(219,15691170269828),(220,31321311876),(221,30646815364),(224,10347922430381574),(225,62750351),(226,482272561390099634069510),(229,8668436978553479),(232,12530342776454),(233,15829952975015),(234,15828877659782),(235,33077686437),(242,4185966545633048617),(245,15967658250281),(246,3320501219772092967),(248,15967658264617),(251,16455271533199),(256,32812922551),(257,40933588460287842131315868935217493000),(261,10351223251427879),(262,16036377993353),(273,1034856863838970322959),(280,12805221734026),(281,17273598859435),(282,27291900075),(283,16105367230090),(284,16105367754378),(286,31720032301),(287,31724753965),(289,8174200023962124),(290,16243074091053),(292,10464720904257),(294,14680278366460442),(296,31724750893),(298,16242537164845),(300,23380213668425),(302,16792295131284),(303,2292129228184654350),(305,31328144037),(307,884671821934262924640828),(318,1116621849789592378047544),(319,4405826596674065),(320,8177296181584425),(326,2255783218302982729),(327,561906689656115953486080648),(328,8316174478635025),(329,66328738521999378133933424718403615),(330,20218434833935),(332,6662648581095960),(341,12806283623967),(349,10877037740569),(350,45121580),(351,31720031789),(352,11979775336497),(354,12938356226065),(357,11842336358961),(358,11564216246829),(373,10874618151449),(374,51035548219),(375,25012299410),(376,3844257849265695889),(378,32529540754),(379,8601642184831140),(381,2805926620675386121741),(385,1755761610436275634743),(388,28507736713),(389,12048903512712),(390,8809791592407183),(391,12668317542448),(392,16792295131184),(393,10878116232257),(394,24457019961),(396,55933081),(397,4367521069402769556),(401,13150429730447),(402,7473266209630252),(403,10911423485731878),(404,7259960295104138),(405,28491950096),(406,5588936221332884502),(410,14457713815207),(411,6133644972019728),(416,7402901244571303),(417,13081444705446),(418,1164166402246608182312),(419,7507352564096150),(427,21917661238),(429,3681987733367376004),(434,4438098926140472473),(443,4438134179904705174),(450,14524822417062),(454,8744173077047),(455,13081982559787),(456,4511882411451966618),(457,17205419931314),(459,8386479754138254),(460,3393193084382375449),(478,7225602704486544),(484,2201912505165442591),(486,12806295993407),(489,6697698988422711),(494,45125676),(515,13449174318350895),(518,51726893),(519,2021313871740685839),(520,8672151728132280),(521,2272739806503361143958),(522,55939717),(523,60140237),(524,28642191493),(525,15696548434117),(526,14595962014357),(527,15695472822345),(528,15696547383940),(529,28507736741),(535,15833181032070),(539,262901142329733022973971168287),(542,2038623004407375880),(547,8669950958203017),(552,494121498813366492350936088),(553,1163670415016622133432968),(556,8282786366043278),(557,69252001567002135787625007290810940),(558,16108059989642),(561,1951464305409727229342733),(565,1163614894077394010317956),(566,32126883471),(567,49371811),(573,22967089927238),(574,22962927864846),(575,6414433836368438),(576,499042481695993740909374480),(578,16451388650634),(579,443219110476500188087484952),(583,529875304121149771747844),(599,11970670340647492),(600,11969020535539732),(601,11970670340647444),(602,11970670339852308),(603,32805067465),(604,55937172),(605,64072340),(606,32805062804),(610,10913279717174822),(612,179830710516683309879878237722),(613,4477013929782832),(615,10281332988987913),(617,13463399517691406),(618,14664681476261),(625,8606331467801),(627,55937141),(632,2291988140651474991),(633,64342227),(636,3826243860245809688),(637,7732475925962986522),(639,31859231381),(649,3357091591166657055),(650,8669813249241783),(651,2272306685713102224534),(652,45152300),(658,1903624533789242892431),(660,12804953034917),(661,27694810766),(663,17207031053978),(669,969752721797568010761),(670,16451387859087),(672,7048852832027199),(674,3805763695317524),(675,32122936969),(678,16798209906888),(679,4403021553229712520),(684,28641947801),(693,3500503711755603076),(695,2208500602568884958358),(697,26757124263),(699,8706994513462426),(700,499042518733597076404335640),(702,8316591373581357),(705,16937800528041),(706,9857678887364616),(708,440862705410824288826851900),(712,31871313050),(713,16317172783258),(715,32139748506),(716,51730597),(718,17273598858895),(719,600895666673390724872212),(723,2291809883942838317),(725,2021310365301481487),(730,16317172766874),(731,14664678328365),(732,62232748),(733,2292126542349229585),(735,499042518841683467461227550),(741,12805891771029),(745,62758062),(746,32127409323),(751,2039504748184114246),(755,33752983738),(759,33618519730),(762,11759356200902175),(767,134623987681664543190324260403216),(768,255509769647392366503378843706),(773,12806291751487),(779,1903695637205147229228),(785,17061146137),(786,62754478),(788,8736113192479),(789,3533724541142800557103),(791,4477019709533727),(792,26130208839740),(795,12956454058744337),(796,26267917806702),(797,26267917806654),(798,26267917802558),(799,26267916753982),(800,5174608563396165134),(801,14456506375339),(802,3608801138689712649),(803,203559),(804,3824198903642782804),(805,26192744059406),(806,14680487611369532),(808,207625),(809,4187445528637297316),(810,13656768323262986),(811,201485),(812,11773486375055),(813,207629),(814,64333987),(816,207631),(819,215833),(821,6131942829946350157),(822,211743),(823,499042389714474951494359070),(825,8669814325333654),(826,221983),(829,513549517888508184247697979),(830,7400697920040073),(831,203557),(832,2255782804908701232),(833,3805763964539412),(835,51728549),(838,6852974309979490876),(839,199467),(841,513559073842968594464670239),(843,199463),(846,217903),(848,8316179056717869),(852,213813),(853,215861),(854,211767),(856,215863),(857,196407),(858,211771),(859,213819),(860,3680541592361670721),(861,208745),(866,222017),(867,32125832847),(868,23129574025),(869,3699591022661129),(870,4295746325519301680),(871,4257883250225338893),(872,13768773682825),(875,1044190260436247273480),(876,217929),(877,219977),(878,4405479643320844),(880,16317843855514),(881,217933),(882,219981),(883,1002860525262973528472607),(884,211791),(887,217935),(888,1718830929861713101343),(891,174921),(892,5357938585176137),(893,2670537011891575369),(894,219989),(895,1611056952582331126800415),(896,61776642437134592517571144752592926),(897,7516303143849202714),(898,513558759563138740285375021),(899,13484220849633340),(900,32140284590),(901,15965241806889),(902,12530075127439),(904,62215845),(905,2255888633979769365),(906,32932193941),(908,4403829829569927230),(909,4406028324592145),(910,32139498158),(911,3320712742235566125),(912,3447377582350215823),(915,1953862977670678911941658),(916,217969),(917,1985390081043893316),(918,2039503645047282193),(919,4405822435384849),(920,25005973567),(921,6838365632402564),(922,33072681607),(924,26267918560799),(925,16933225042567),(930,33610372250),(931,55906949),(935,13766353039497),(937,499042260479180044470598680),(938,2255888977577153045),(939,6871830673523224),(942,23129311881),(943,6485209639836201),(944,1968260018823364940934),(945,960656401625960163336),(946,1173497929596658815510),(952,1125715986284631447641220),(953,99985),(954,4476187950469663),(957,3790285711831029402),(960,225687836366843915661875376173),(964,3501490389229839492),(965,16037322249895),(966,262884151033766729105977669686),(968,3320923573460168742),(972,68927481765614065254862881794583568),(973,8354663843843113),(974,1958711117810946310711),(975,15830354054807),(976,7189451012069392),(978,1968079733138434579480),(980,12667243753517),(981,33201937566),(982,13079560617005),(983,11840302373932),(984,62769838),(987,64346835),(988,13415228364330054),(989,65636027),(990,5768587832183516713),(991,498890849116938390524942367),(992,2256100293057196564),(994,513549629110002786442181663),(997,8667952042027657),(998,6555171316335162),(1000,2255605577380289041),(1001,10878116225089),(1003,2309633257674859683462),(1004,8318033647131149),(1005,55915144),(1006,499042518589481888328479760),(1007,14596223589972),(1009,7259954917466735),(1010,14179598656111),(1011,11548249968366105),(1013,13449172698822175),(1014,32810051256),(1015,52779052),(1016,6061624532424735),(1020,13378805574179388),(1022,108180),(1023,6633775671866579473),(1024,7503015435345485),(1025,1154870054792601825328),(1026,2292128880022285849),(1027,28368513673),(1031,4476809653018143),(1032,20218437193225),(1034,2292234433945442889),(1035,47767606),(1036,3876132708717076),(1037,4438944934575566503),(1038,16317849112744),(1040,15971555299973),(1043,14664678333092),(1044,15831159361167),(1045,13449172698823739),(1046,2292234433131993631),(1048,13386914466923067),(1050,591340036788951280803854),(1054,591339585336415301430832),(1055,1912738515754624294532),(1063,4257884219279962167),(1066,12955629012672553),(1068,8606331470361),(1069,974692672799196394583060),(1072,14521836267056),(1073,14523743367728),(1075,252980535985886727050953255953),(1077,2038411621419466262),(1078,262942330847774647310304442426),(1079,55924901),(1080,1792492299256419383374),(1081,13449172698825275),(1082,4477020377225788),(1085,6132957765198366),(1087,6415121815728670),(1089,3665026476184084),(1093,4367838968524921506),(1104,8672016845613240),(1109,10874349715993),(1117,16936051241127),(1121,13353363518097),(1122,7259959074783262),(1123,965210468899391593261064),(1125,13081444705433),(1129,23398997036),(1131,1173406166964989881897),(1132,27824827531),(1133,591339711614090814191130),(1134,452890443209986616072364048),(1136,1173569987465977829914),(1140,1903443508266666090558),(1141,130820973016680401247076809471512),(1145,14539889449672269),(1147,6414430475682367),(1154,4477020377225776),(1155,25144671897),(1162,8386539721875497),(1163,6554757925732922),(1164,6413467984884255),(1169,14455966093479),(1173,1015996634260212034577),(1174,385157540800655933253907984),(1177,6415534132592158),(1178,4477016614664212),(1180,13150835009173),(1184,16042288302741),(1185,2256100293057221140),(1186,28237721238),(1191,6062590115480108),(1203,1792492405290978055300),(1206,4476189296061999),(1208,499042648474385996157583897),(1210,2198590284444995182094),(1213,28398219206206),(1234,8389851825363505),(1270,13353360624772),(1271,7444245411029359130),(1277,6133921716928044),(1279,4477020377225745),(1281,13413989542829645),(1286,23529857672),(1288,3717134510257938052),(1291,2291810296529195540),(1303,4406441714939924),(1341,28636704409),(1342,13409720869089328),(1343,17005177570466),(1344,31865542810),(1345,7507628380734623),(1346,196399),(1347,14663336150150),(1348,7259817475071532),(1349,4402210521400507430),(1358,26222623391),(1362,12804404082216),(1370,2292126543291644975),(1372,2282287578795010245786),(1383,7471055363138065),(1384,9776431899150),(1385,3140073215473516062),(1386,6414430057558558),(1387,62246572),(1388,15833181032069),(1389,3789545325364851337),(1392,7224845446749323),(1393,4185826977860896904),(1394,586208347703227478868313242),(1395,13449173915704887),(1400,6556824222386820),(1402,8175443316134564),(1403,16933231340687),(1404,4477020377225793),(1405,3356247715842653720),(1406,12523608248374),(1407,14595962014362),(1408,16933230825110),(1409,26267915417135),(1411,5921436801966601),(1412,65635994),(1413,26267916727855),(1414,16933217178247),(1415,3500820990655270020),(1416,11976549368369),(1417,9912533148205),(1418,6486523661062249),(1419,3826312442558881935),(1420,3356811078247153182),(1421,7259954780364352),(1422,4259434681170759812),(1423,16038525750949),(1425,3680293925621628952),(1429,48050709),(1432,1173569986571949071886),(1434,14585337012288),(1436,2787497856710645404174),(1437,10669538705438),(1441,2273208392316052664457),(1443,2292126543291643439),(1455,2198591763154854768175),(1456,3356808939487130679),(1460,14181205835834),(1471,61164169),(1473,14179599441472),(1482,7048427886354953),(1486,7048438634000905),(1491,26199198325822),(1494,1173624348561298717756),(1497,14642756725278728),(1517,14181197184543),(1545,2125165853224473283738),(1557,499042648473295072973581855),(1561,1007767755784891186577432),(1562,27409023021),(1580,26199199087671),(1581,16929732512405),(1585,8744173074457),(1587,16315159500954),(1589,3824127777757475344),(1591,4438944863708079254),(1592,1173406871822944452122),(1593,3826243861036171294),(1594,33752183979),(1595,63822508),(1596,31865543316),(1597,32811363021),(1599,14043757706783),(1600,12798900862495),(1601,3681492457037790750),(1602,5919648214442513),(1603,12798482480671),(1604,7188484778655774),(1628,8390129547534956),(1630,13354568584324),(1633,10874605548049),(1634,3608801141111922697),(1641,14593399007876),(1642,13378805572868668),(1643,8316176096614425),(1644,4295601049061874729),(1645,55937177),(1650,13449174318341663),(1652,2093475990794951185),(1654,6696735323741704),(1655,10351221367918095),(1656,6554197553856016),(1657,1718398549105181473808),(1660,7188076613894175),(1664,11760322838567497),(1672,16373517934609),(1673,3680506891432133150),(1685,5918754458327592),(1693,1959036856861661084696),(1697,32927468169),(1699,591339711614090814191135),(1700,8812407772765355),(1701,50162843),(1702,16868812359828),(1705,8735442103839),(1707,3608801141111926793),(1708,32138417807),(1709,62232621),(1710,27702403145),(1711,49367685),(1715,31326309029),(1716,12527375253561),(1717,16236078456849),(1718,4438944928927653514),(1733,4186038148366626847),(1736,1126065607756308750810641),(1737,4438944517952967300),(1738,14589372738180),(1739,4438944930676154511),(1740,5922472849383561),(1741,16866924922516),(1742,6836922118378628),(1743,16245360515237),(1744,10460409642513),(1746,55915673),(1747,25281507977),(1748,16455273371279),(1750,16311525660298),(1751,15961199501329),(1754,4403689091268399166),(1755,16034095767689),(1756,62740135),(1757,8388132638102151),(1758,16933619044999),(1760,13764334261897),(1761,30645766793),(1762,18266202639),(1763,6696314800198183),(1764,11636049257102),(1765,7048439730082438),(1766,10878111481873),(1767,5569595510391321),(1768,5569595510391313),(1769,10464720910401),(1772,5569043054735888),(1776,11689811822270993),(1777,14595942300244),(1779,27827715723),(1780,23129563185),(1781,7047477656097414),(1783,28398219206175),(1784,3824622071452023825),(1788,457853789094847778977493520),(1794,1958710625161005266969),(1795,4406028593814033),(1800,3355753408324451856),(1803,9432437393461764),(1804,7731277036963506184),(1810,27295045803),(1813,32140282060),(1815,3681492457037788185),(1817,6414017740698136),(1835,25550745665),(1888,9912532876825),(1894,31586339477),(1895,49888918),(1896,6697699689193129),(1899,26267915415087),(1902,32139498190),(1903,3609610860292502574),(1905,13904193068171),(1906,213845),(1907,13353362459780),(1909,8847113526539938),(1910,1088250721305268557792410),(1911,16454880173210),(1913,32132126375),(1914,41757838),(1915,14589238518916),(1916,28494606471),(1917,33073499286),(1919,41755271),(1920,16312200418959),(1921,24997328448),(1922,63530651),(1923,32932193938),(1924,26486067365),(1928,27432946341),(1930,32123213455),(1933,16455287541928),(1934,31186834083),(1936,30645766788),(1937,31853726340),(1938,2805059747909703048717),(1939,3029706168670944793158),(1942,9432784883685892),(1943,32528492167),(1944,7085755747341444),(1945,31871062732),(1947,25012299413),(1948,33072684679),(1949,48050836),(1950,48050824),(1952,31871060013),(1953,3501419125921882761),(1955,13378805574973500),(1957,25543128217),(1958,24737821332),(1959,196477),(1960,2292234781706976316),(1961,49114783),(1962,215893),(1963,2255042625409936927),(1965,213885),(1966,6836921314907270),(1967,49901215),(1968,2292234641039718455),(1969,26267917774367),(1970,28637738137),(1972,211839),(1975,96415),(1976,12956591496125969),(1981,11547632702624264),(1983,49888921),(1984,51304494647),(1985,215881),(1986,13480089613266992),(1992,22967089928774),(1993,5912704602286346760),(1994,33200091796),(1996,16933228998303),(1998,25144671889),(1999,28494080647),(2000,31326308996),(2002,78869),(2003,48062111),(2004,3500503713500958852),(2005,81556),(2008,14664681465988),(2009,12956454058760752),(2010,26267918593086),(2011,6836922120737924),(2013,23038102395966),(2014,14045668520580),(2015,24737821320),(2016,174925),(2018,2292126543291641391),(2019,6556821389075998),(2021,32945591468),(2022,16936861813432),(2024,22962927866382),(2025,7047339814490758),(2029,7047339143139972),(2030,45666839065),(2031,14522667048075),(2032,48053902),(2034,41759374),(2035,27824829063),(2038,2292129227782001734),(2040,5251077773503036),(2044,1155123350046240713284),(2045,26267918564407),(2048,3500961729889246852),(2049,15696547383957),(2050,22967089928777),(2054,24744112776),(2055,3609365191807017092),(2056,31729223819),(2057,2292232715553500703),(2058,7444350964144305695),(2060,26146317326396),(2061,12006615063509052),(2062,23376050819604),(2063,14592593963652),(2064,7469964994324497),(2065,9912264441369),(2066,5157229061843203094),(2067,28494080651),(2068,32928516740),(2070,25277581357),(2071,13378667723129389),(2072,11978432910470),(2073,6867784797507851290),(2074,49358995),(2075,3429362627613847071),(2076,64587414),(2077,13378666515167291),(2082,49364628),(2084,49888915),(2086,2143972039743123820678),(2089,3500961728144154244),(2090,55933061),(2092,6893260553460681790),(2093,96443),(2095,31182898824),(2096,31854776485),(2097,27432143497),(2099,4295746318271565832),(2101,7258857692533897),(2102,28398221581374),(2103,7444423394070133774),(2107,6555846821302303),(2108,6489096157701104168),(2110,6555167814090295),(2111,12803062398519),(2112,3031982555620200478),(2113,5915381028638751),(2114,7119292330482827),(2115,6414433838246543),(2117,12530342776457),(2119,7048439326118534),(2120,12530331975199),(2122,6548699725979167),(2123,12530342776463),(2125,15829951401609),(2126,31320526473),(2129,3356247166086839824),(2131,16378768200327),(2132,8209522932124804),(2133,4313688568594519182),(2136,31317904009),(2139,3717521254325187609),(2141,3447236088409693832),(2142,3717100012785647119),(2143,12956454058745901),(2145,51211929),(2151,4406444805892628),(2152,62246604),(2153,13378666515169851),(2156,22967089927241),(2158,26267918565943),(2160,27698749091),(2162,5569595510391320),(2163,6062586482432542),(2164,3700107475339782790),(2165,64072345),(2167,6836921314648713),(2170,2291988142534982670),(2171,3284013995414584374),(2172,28641145494),(2174,16929735394966),(2175,27827707019),(2176,14664681468548),(2178,9910653828633),(2179,7258858749198353),(2180,13421542146073),(2181,96395),(2182,10878116231232),(2183,7507624615810182),(2184,11842328232497),(2186,3031776884938793496),(2190,1155014979221235724336),(2191,6133920911614488),(2192,95917),(2193,5920886788227633),(2194,14664681468566),(2196,7048441742037636),(2199,26130198591021),(2200,3735818307338051204),(2201,16383071558791),(2202,38080527),(2203,32927468164),(2205,31854774916),(2206,63822540),(2207,24997328496),(2208,4295746324714018872),(2209,4510720226849534600),(2210,11757019066809873),(2211,31460237962),(2213,2272793673363767241354),(2214,31869474987),(2215,7048441743351945),(2216,16933632420999),(2217,27295046827),(2218,8311291629558289),(2219,16232983321105),(2221,2272559098467857805968),(2222,16318112299692),(2223,14045669040263),(2224,32529540757),(2225,65915578),(2226,31854774933),(2227,30645766805),(2229,16311526184586),(2230,3429292678999256210),(2231,6132957785691273),(2232,4277448527904068774),(2234,7297136859622022),(2235,6867892068608931359),(2236,65894548),(2237,32132375176),(2238,8174822958895239),(2241,5984762471740103185),(2243,12668992310335),(2250,13378666917823035),(2256,195441),(2258,12956454058754605),(2259,2039504469948391438),(2260,2255887530972691994),(2265,26130208842285),(2267,6133642288202289),(2268,11976548844081),(2269,3826243859171543568),(2274,104124),(2275,4406442120738836),(2277,6130748004005407),(2280,15829951401615),(2281,11546531981461512),(2282,32927468181),(2286,23129574037),(2287,22967093599814),(2288,1007758352869412511491210),(2289,6486523661076616),(2291,28636689032),(2295,12955629013719569),(2297,6450376130723886),(2298,7187524442161695),(2299,12942122764932),(2302,26267918588990),(2304,7642580953037553166),(2305,13378805572876348),(2307,32946903764),(2309,31317904021),(2310,28505354389),(2311,26130208041517),(2314,24460161561),(2315,12530315460127),(2316,595737704638642486757102212),(2317,7471605118959135),(2318,48055961),(2319,21917630518),(2320,12806297312423),(2322,2292235052416268308),(2326,28398219206158),(2327,8176334653689897),(2329,11976529173545),(2330,31053145746),(2335,13766481745545),(2336,8671189247021223),(2338,16040144767620),(2339,16034633436815),(2343,14664681465993),(2344,2953518591514687076408),(2345,12803046144542),(2347,27026076295),(2348,11263474171670064),(2351,5251077772710460),(2352,12529940123279),(2354,96277),(2355,25549696675),(2356,31729223868),(2357,62741647),(2358,14588969297033),(2359,3501278388430639236),(2360,11971292036370964),(2363,1155122574889599923738),(2364,2180145018944114424888),(2365,55941273),(2367,24736239751)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28449,get4 s28449 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28449 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca03e05446773048c9648f90022d19242691892a229998917ac2da1d88932249893a48e924232591664868ece44c884e2e18fd6252822a0ab82363a48e9a1a08c8235b8dde05586f21bd88f61738442226813a054452307085222d1842a67c991110ac76224c892626783db4ab93724de83da05789a212f43db4d592ae0ab878d081c1361f29e7a1d8817e081820b5e1949e4e182360c5924e24b81f26018156320420705f81361f2875e0b48c1279e87ce1cd9e0608184da137820a17aa27a86883da782a07287e869228b854e0e781f27738c9644c919220a973a48e903a2bd9a410f6c76208c867619f842a0f6893e24b81f240e81560f595424f98c8255543db10a919218783da3c845eb63c893a325420b2d09e060ae8a020aa87ca3049e7a1f38762082a07226fa1fa21285ea89e9e0a1a48a2e0e79dce01f88122aa887e20d8a9a2f88c6239b8e827b48db67da89862da83165ca88725224b6b4b585b618745eb3048932637960278385ea10a8c362939039082c1c279e876208c867e2da842a082897630983d62f9d3e60c592d5082cbe63fc8e6e3a08cda7b48dfa31e8b7a15981560be92ae7ee9495081c17e1d782ba0af82d22808c1279e873633f820626f820a24f892e07c8ce6060869291a885d082ca021cd8c9644c897666b820a2d198de48f42071d8823234c893e24b893a07c815615084e678889720818b4664497ea320977534ccc963b58ece44c8e6666b88322d1923d33fc2ba0b48a0628082aa3049e7a1d8817e07085222d18cfe25d820a34c98de2f94d3307087622da8be533fc1c23049e7a2f9893224988ee2da98de26f9e0e17a8c3629395b29224be767c948d2dac23224c8926267878d26ed98e07299a1267c3162f9478f4ab93724de8b8649543e724ea04509bde9e901420766b9946148913224b893a2df413705f826e0ad9e9676789b226e82061d6857a2da878e6088b4a0f9852230e9252297892e24e813612a478f0c29d9e7af82b67a5878e5c7899e5aca4d62e296bd267c75a15e9f3a34c478f1d6857a30f8b4a0f9c75a15e85226b983e64378d9e72843e70ad82da1d6857a26c8736906a04e32583e67ce8c850f9c2b60b68d420d080727db420709b9d9e7af82b67a5817e1cd82ce0f990925e297220818b5a54185d25ad878e73743e70ad82ce7af9e960bb87361d7879668e9ae211d81de0ca805233c8cee33f8cae050811e71b84d21369bda7269d2a0f9899d1e5c7963c48a923bb8f1e41196f254196c13c7c79e311967a40495053c4d786311971d3bbd77e31197151e5d3561e593393afd37a5ff98c66014557155a0fa5c84b172c59821387cc9a4944dc3886873630f8c9637087360c5937e4de8a162e1815e41a4dc352589c64ab4b6b3709f9a2da4dbf52787ae5c74d372858c5d0cbe342901426f09b817e0b0875a15e832e43789da36f924e2d28de64948d3674a4de725298cd36fc75a437894a0b0893a24b8ef63d44d374598ebe1eb87b246491fa1bae3c6476432f1d6857a1cd86ea0cb9096424982260594a29078bee3a08e7a37e8d567ee938a0a99e7a084822290b863e93783521178f511bac57a1ba8d3624e8b7261a9d2934dd94215e86564938bee2d29d3274aa2ba7e5432f1d6857a0b0832e24e892e2dc986a6528ef612a432f1d6857a0cb8d33276924d0cbc75a15e873630f8b4a0cb89da325c65627191310cbc75a15e832e27691650cbc2a209282a60889e7a15e87ae848a43e40591fa2b58522117a2ca3d4426f0cba3ce05f873609b98225e294a24e28b9376085bf24f893a24b97e65fe81f2602a0760558c9509bc75e11da3ce2e49c9a68e86ea16f893a24b81f20558d325e19386601826e5278c830ab8c820be4d3324b8ee661982726d582d2087822a5409d2a2d18bb241b9d2e829a4d516fd1324939166486826e09c9b560b49ae216f923e540a4f116fc8be24c8926001923a4908cb603090d635185bd2e4cb9224e892e2c58d1b346948e348d0025244d1b63f90025ed4b938f389de32683162e4949d326dc224594b938f389de0c58be65239002524892a2e44be724c8b9352280ba68288cb079998d0cbc17e1cd875e0cb8b5a1e4993e68e86ea2c6893e24e892e6b88b7e09c9b5620e9d2263988ca60497e220597f5232ca925df81925ff82ae23291b52dfd3864d592ae4df93764de8a166a34b5b60898162a493891bac6ea7264b1b49391322a486551e4c9de1e48a922c5d9025274a9378189c51e4d4961e8977d0cbc4761cd826a79e82a608482221e485562a49a3a6b881c224f893a0cb80527de8cee7488cae0018142233811e74a84da71b479360897225e298165289e061e489868e34a931559c9a68e81ea493916618ed21a0b191f9155c55618e49df4d587a24ab49db16a88e368281de6b047c38248f111bac1ea68e463b83f9449179cb467ad8d1a32644cb064831a53990ea533444b0c68b7e5214437097902d0ecdf4e4d143471e299e5) (ReplayFast.packedGroup 6 0x60284fe5fe46536198c7a3a49eb63fc863b5dd8c465c345eb17a9ad66888bae6d745eb07a81e68338bba66645030ad84e610c85021f1a2a60c28b3a297450314d853a0c244ab7bf9fca79e86d6088821a1f1a00215383423858f9d117c7a21e7942909bdc4a11b88ee28ea005081c5aa6b541bf2fb8df505ed166494924e47e865639c8a1609b414b5c19635015c13601586ce1b482061d6814a30c8c2a308817e1cd817a24f8ee624b81f205581be11784de2338e162d6866240d87921409925117c6d21b3892e07c815606f893a24f8c3230a8c2218e89aa2d6879212a991217a823619487ce1c882da0aa82fa1998bb22eb8b861179a191c8c34201ca2ce829869b28ea2c600d4653055892e24f86520b682aa0be86662de8bb2366466733a8ea23388dde31e89a630f8c4e5ec46530d0892e8139f3e01c8b968188e66829869a2558ce512ac92e05581be24f885e1f386660e1818265c89be1968a368b384aa1948bb62e1872269c465369e83fe764463b1398e1604a80a214ea06106fd3e6550956626e92d65558236320417b1cd8ed619d9192252897608a821e04588ce34384e6385866232c9b723b89245015c2061d68476052813630c8c2a05f87360de892e24e817a8688b4213684de23381f201588a68e88e15015c5561f286d610c8b5a363832a69b9afa75f9bfe0159c7d05ec17e05282061d6837a24e892e3b9893e1f2813630c8c2a30881be1b68fb622985561f281f2055863a0d0865205e81827ae82da0a582aa08c885e64482fa33a8ea226798222d197f9267c99e7c08e72615499f5c4970e5bc98e25c5485f69a9d7a0ff9cc1194c5561f2a4d6366858659e96b650a96b20b1969118ec4e69308e1506fc93a3b9893e1b5a0be07c863a134840a0d783622a781be0b693da2809e7106fc2d2843822e8139f3e25581be158cade158463b139843204a853a194437b459925218e924d081c14a04d8c2a308817e1cd875e08186d21b3837a2dc88ce24e86750dec2c20b6857a0f983791c8d37a117c0c25f5437b8ee82c215e873611e834a1bf87121c18f760998c862838722117a28e19d91326f4a2965ce9a1d099d92e3ec98bd081c17e052857a0f9813630a82062dc88ce24e865645992524938d3647e420705f814a04d8c321d782c230882061b6837a0b6873643780720d69df208b8a36099895626f865a19dd25219d924d196c93e24b885d0dec57a10c847a0de8e1a07c9166494924e44c91fa08d87ae39c8d66196420705f814a15e83e604d8c321d782c20b68fb61b5a3ba081432b2e197ea52497120ca9805238cafa6598ef50f9d86a2d2893a49342070f9859e081414f19886ce238414b052875a04d8c3230a817e1cd814e13785e21b486ce2338b5a1e4848619888e3385820b0829561233c97663d82d254045e31f28556121c8e207981ea665414f052875a04d8c3230a8c2205f85e21b486ce2f9899e11d87366e29ad627688e21988e1612184d234381de67d9a16686811e2338a862bd814d276db9a0708b1626e87922778b46252811602d8316343999e52384e62499b2d26ed3e68419541267c5b62f945e31f2855617888e22ee81ea69948e36b281de68448a74f9956254c95420b19565178da6a0779af5130d8c652544ab6d19cd668782724e18bee4df43e70819cca68783f26ed414b05f813630c8c2a308857a16a81c20528b422dc95ae63d89261d782c20b6a2ca0f98dc26e643e779e86d66e28206385a3a2632a481081d3e655895325568d36559414b15e85aa070814a6b5986a2d2820624c8926608949e60197e21b581b62e99b222bd9561052c57a16a875e05282066b5432b2868c5d081d86a2d2949e0f99385052c2c20b6857a16a9e7a08886d60a2a3ba81c9b8a11e834a1178ad60529b1269f84c26c1414b8ee857a3869e723859a5664b4137148820604d817e1cd953a12a875a7df887e1f1825e3049dea0e1814a0ca893e77f892e24e85e28688b5a217970665389bd0cac2b61de95022c6414b09784760ad82ee229893e24b893a17895fe2d697067509aea74e832a233814a33b48a7494924e476877a2e2923e2d19d4121fdf4e506882b49491324868c4647e44ab0ad87621cd84aa19fcb422dc8de624e8926494924e195924230f8a162e1975912ac57a1d786fe12a45eb591938510ac42a26e452323881e607a998d081c20605f875a04d87020b08736148867e17a478f0b698b635045eb1d686fe17a467f5848b72379893a23992524938ece8a1867730f8c9517ac4aa15e452305f82061d689da15e442b07781d26a0420704d87ca05f82065e294a205f9e7a4e298221cd8b91082d2d62a49559081c1361f29e7a1d8817e082817e04d87ca1f382060b39e0605f875e3049e7a1cd8522137842a17a950289ea1a2325a40e24f81f230da17640e442b10a950289ea40e30d9e662c898ae07a9919148c2da05f875e3049e7a1cd852217a867607c8182150854e05e84e63b08342)) (q (ReplayFast.packedGroup 6 0x1d687c120ac75a1cd882a4939252490923e0de9e064009e7a325482b20a88e226999861d689a61cd88ce0c5a20e400948d269d38a4de93fe4dd46eb2d197fa05dd7760b1970d049c17e15e80d21cd986a049981a49297f2526981e30f99aa39b9ed27b18175049c0d2015869e05f873604982064939166494913248f86763fc90de1aa86c239b91fa4649ed267286e9081c17e0348b7215e986a08148e31409385217cc3e1de8a16517948a1e5cc5e5c2477b06497162868c5e52541bb2e194063fc41272dc857a61a87368f3a01a0818179034c0561a7817e06e875a034924a0499f7e1de9ad1049d49a20a9b41034c75a249802224c869e1cd81260ad9f7e1de82da199869a78180d21b68a921aa8eee5c2822a087884e09591fa4048b7659ea0021e842571d88795034d3564dc937a4ce884e2e18c0603489ee7f641271d68736049924e459921a494923a387924278182ae3f5884e2e18e923a68d6e7ad8dde1bc88f617e89d27a341271d6873620a83da2178c126e685020f6885e233894a8839e061a7831651a948a1b0884e02e89ca4f981264bd8b76369942a58a8875049c76211783960e387a20959b2e0498a4e60948cf2a48316525485f0c586aa512482b1d6869e1f0e01a17841bb015869e05f87361d781ba49287c25269f7e7a99ad11f0d81e60683e70828fb66d041bb05f80561d789261a781ba7df9ea61a6879e0f991321aa91f91e7e42a4e1469b1a693890f9c57a2d2875e0b087361e7835906ec17e015875e0b0857a24989321a7873606e85221f0867649391660f9925248e924225290de37986aa1b08c3e2138b8647e919240784aa4769dde2c095c51f0c17e249857a1cd80561a781ba148850205f8056249857a1cd869e06e8b4a1f0835a6e647c305f875e0b0857a1e7cde6081435b30f8b4a0d68c6e3918e4a3749ed27ad8c72901899a2748a1623d97fd1b6c6aa5c4469b1aa9721148d1324e293864ab937a16a905906ec92624ca3ce80685220a88232806a3ce1a698225f8981252798065c78dbe270884e0578c0606e469b0a98222084a01a0a8a3ce008869a42497e66059f5227088ae8e38c3a8a1469b30f861a5ff945e5f5461b30f8ffe3919ed291695ce05794490f6d38a27783d9148c3e605e43db44c938a4d58c4e0f6451f49385030c5949d13fd8c6400865512ac27e69e442b09f9999053d3567c0933904dc9264de405710a817e0158136053892e600893e5f7981e7a99f3a606902e5ab893a30f9f8a5fc442b05f80565e08136053892e600893e5f7981e24e97f2061941a5ab4187313968d053c73605f8056607813610a875a606814e0ad82da15e924a42090861e881864e098c6603894a437822a0878de611ea002321442b04d82b60b6817e015978260790861cd981a10a8c2a30c84aa4e08c46631902e6039f4e1b3894a0459246917955d10ac2b60b68c4e492908242187367df842a4e08c46631902e6039f4e7af825e304822a08796ae1d8825b77d907e2128b76600420b603966a28598c67a3938239b9e7a7b48e7240b413705f8056607949a6068c3e1cd813624f893a5f797f224b8a1a600884e227901e5ab820a0b0875a0b6857a2dc821261a8a8a66a8c5e6038e6e40b90de37487b67e882f6238420b227981a286981e30f949a288978239882ae264417740b9e7a6d04137015817e492949a04d805605f981a1d681760b0924a0b69b42061cc2a15e8fb61b5966a5579bd28ee83566ef4177015817e053c5224924137015817e148949a17886d26d04057015814e04d8c3205f893a24b81c20ad81f2061814a2e981761d6857a2dc83e665c9cd26c08ef61209c8105dc92e07c81862e981760ad82da24e9dfe3b987361d78ec213f820a1b3825a1408072868a099082c6da0829ebe19899b201ca2ce1a6822d140c6ce140835e09644ff7bf9e7a1f1425b1b3a0be1f19f6e767414f04d80560ad82da0539ea613f86da05f875a15e8c3230a87360968b7223389fe24988e619da04e7cf843216a87a206c8d8e1ef9a222978c3a0d698224e289c6605435b2e18ebd096c75a15e82b60b6873609686fe1ef847a437835a19d8f6217a425b1d6857a0ad82da1cd9d9e0c289b2096a4d632185ea11e90de19d425b096a0be069818e008a21e7db867601c85ea11e9de610c44ff015814e7a9875a04d82b60b68c32308817e7bf9fca48382461b587020e19bd2186851e26f89260529931053c13601582b60b68c3230a817e1cd875e0b384aa13f84de23386762d6879e0539ebd1e7c7a21b684321e7854e1f147a31e89b8a56847a307a81da079997d1e7c79612147232a4819113fc17e04d805630c82b60b682ce12a8c2a1cd84fe7af825e1b3866277a838617a8676464a45e04544ff05f81360158c320ad82da0b384aa1d787361b6a0be14084d20d7866613f87c60c2a4d617a882913fc2b60b6887e1f085ea1d88b7a0e19b3a8139dc66f388ae13f46676088f124e144ff7818652) (ReplayFast.packedGroup 6 0x30484ce4ad8ea6869892a39b8e824ac9ed236d8c76261899a21c881269d897212a9fa5133cc1244685ba1dc892624c92ba04492b24158b864bd86ce2138e9a3918e6e3778bc623d8aea274906230d443701182b20ec8fa601587360c6832245885ea311894a3a388fe3048e76041893224a9a2643a91710ecdb9e14c42b301180561cd82a624c892a22288820ac84ce10d8af20ec913a43a913d0ecc92a24c886216e89960ec90ce43a8c120979f4e77d8cf510dc88222289324d993aa1dc8a1a1b093c60458be23069ec210d9df51b0c2b67d29269133c3221338fba17a8c4625281162408c1a7cc44cf48b877249643b30ec91d50acc04614c83226fc928d011c75a011929e0ac84ce011875a0b080561cd86c23e9831e0c68b121698c1241684aa44f892a6f546c30ac84ce011875a0b080561cd8fa62c48c1212a9bd624c892a6898ea643a832245c42b3011875a4a784ce01187360ac878a3e9831e0c685a6416913e249892a2ff42b313380461cd8fa617a911a4afa41e39f8e523ff92ba24982b24ad45eb0c898d5133c0466e7a1ca011c75a1cd84ce01582a67a9875a1cd804617a86be71945eb21887ba169892a17a87f646e8d7a4bd83224ef404701193cd17ac77e48483224d345e31e2963116fc78a56944ab0249b790f9c2da094a4d90c2ce3e3d442a70ad82a600c9bd50a9c2b66f59b82004802e0239b39096cb765ac420b2ed9ef5080cc3e81785e105fc1ee0c24127080a2b5034c2ae6384057034893e05f81265f780561a78736607981a24e892e5fc9802286889e213820a3ed93821aa902e30488222f88f727a3420b603820a631949a7df9381049c0d224f80561a7817e1cd825a24b82a606782560f998221e797e260197f61b08c12558882230984aa15e986a04944ab1d6978610e81868f943e709680d224f817e24b80561a782a61cd819e09581c217a8b4628681261d69e0631a8e6e08183e60ad887e5408ba605284a90f9ca1a2d19e0631a8e6e33685be4008d1a52482360aba049049c94a15e875e2dc83e643782c23bd812517ac25a034893e05f892e015869e0a98736067825625297fa5f487925fa86c230495522088be230985ea2d2857a1d6977610e8682339838e7af82325a890d652345eb3188e6e89aa459095c5ea604821609545eb10a81ba2d1821617a41bb6058c3e06e45eb1ba98c65f9442b5fe98c606442a724b893e1cd9e7a8f39f7e0a9842a084875a095857a61a85ea28687221ba865252247231de98151baca1a80e8a8a7aa89ea39e8c69194c7965f945eb21797f9067d38a4e193764de9002067442b24b8ee624f873679ea3ce0a982a215582120b482220959e0606e842a52394925229912341442b78181ba285894608c86ea31a8e6e3368d6a7b482060aba02a0be86f6267889a0558442424813a7d4425b24e80d1095d82260497e2601942e5fd42075e297765b491e65de41bb605819206e97fd067d38a4e193764dc937e40a9379049c27e681848e67340d3015869e0499f7e0ad817e1cd82061d682ce03490824929382607981a89f86aa2a4902e60382da7af9f4e304825e087822a1d896ae0969de9034c20604982b61d682ce015869e7df80d205f873610a819e494923e49386762d184fe54086aa49099ae47e821e08a8c12235419f05f80d204980561a782061d682b60b382567af9f4e304825e1d8a1fa77a81560e185ea60897865fd96b231396065988e9260182da772892a46c819e08497e2887a03a60445eb095825e77a9ebe1d88c127d387361a79f7e1d6842a78185ea2d197fa5a8872277d884a2458b765fa45eb1d69e06095825e77a9ebe1d88c127d387361a79f7e10a82b60b385ea24a891677d89be2d695fe255870a2359176414835e01f821210f8aea1c88ff239b8e7e7b48e527da9ee2261a38e5aa45eb05284aa540962d095c7361a79f7e1d6842a0ad82ce199869a0959e061e48ff239b8e827b48db67fd9f6a31e89862668b7a2a4971654085ea2d1892a19445eb5c280ba21d8aea17a47931aa970d194c6da2e192f61948e6e3fc85e39018a16064442b4d5938a4e1937681d8e6e7b496060539f4e4c54207015869e0499f7e05f820644c86aa47e9ea61d7420705f857a015869e0499f7e03482065fc938204f83e715e986a2dc8429049c17e1cd8126606924a52683e66074127049875a034805605f873620a892a178924e459925248f921a0de8e1e781a0760ab9e7a39b91323368d6a7b482361b082fa1bd99ca31e919205584424768b7a1cb45e3015869e05f87c2238817e015869e1f09b9a05f80561a787c217888ce1e4831664447931d680561a7817e1cd89a6137a1a21e8879212187ce153a3c640e8f362f94793304869e1e487b220886c27d88c2641089b9269c27e66681e66b547b3304869e1d8879220886c238a89ba768845e5a487b251a48cf1d687364d592ae27793760aba07639b8cda7b49f6a26882fa05587a1178c75a17847c3))) (q (q (ReplayFast.packedGroup 6 0x3c643bf1cd8046059875a00089260b09b4a042805618a82860848b72106852628c8f5e0b583be2e2858e73199263128b2e26f8c0e2e745270ec85ea168441b14991ed042c736015804605980021d6862a0a1829208489262dc892a0b09b4a304a43a861810a1d886fa1bf87021a480963ae9eba8ba847a87f8a0e28c8f5e29e83be2e2858e64c43bf49a965d042c05624a84ce90e8c120a182921d682c2465a2b61a587061c380de3ae847a8ba93f61b0400305980460158736008800225080fe038888a224888266d810a0ef82120a482860b4875e0ea8c161f29e6e106866e49a90da21b87a651643ab304a43a30d89be7ae89e638a89fa1c28a3646583aa414a1090efc10a0118056000894222299b6220889203880f6008816679d8c161f283be7ca8c3632e93d90efc28e3088c2a26f996e0c198d21839939042c0460158002250888a66d80fe21881661cd82c21d68b721ee8596364862a0a4847a1bf87063bd919664985260ec40030598046015873624c800204b87ce04282920a1822608684ba79b841a19b875e08982d20a4806606d85e21f380220ef80de1c4856a22388ee22ba2a67ae8342139456b0898c1e78e9eba22b85691c4c0de0b4829200888e61368b5e04e9eba29a8c5a1b0c6ae28343bf1788ba61f3a29e0ef84d21378d0e5bf8d9a1fc84f919bcf3a40b44bb30491968b68306580410b011893200880560b682be0ae810a8758e8e3098c2a8079e3a8f0410b1cd80460598002008812e1f3875e79d82da0ae85de1068a062808932015810a0a69f2a024888e23b84de0ef80f24f68a6a90384b90efc1b61788ba61f3a1161b081cb6b29b0e7319c9a6eb9c1607283be19b410b06d85e22e987ce3088c321b595b6586810a01a85621b0d0f63498581158daca6c39cc66eb9cbe70581ca0f1866d04bc932015875e01b80660a482860b48226086812630587ca04b95c20898292008a1c27ae8096157856e1158b9a28d8a4e3038ad2450412f24c8022835803a114812e15a888e23b8b6215886af65087f264945630089602158456b26b8c0e3028a0e445a2c658e41270a182920198022304a43a049856a16f95c201245bf025870a586456b019a0d60cc854e04b8a2e1c2849f2838bda8b0406f24c80220159e760b687ca28082be0aea0d6870806e8758e8e8f08c1a6c9406f0b68a0624c8022015a1c212788ee01b88424f68a3628e80962e6856d127c4da2d7a15615a441b305823e2898e01000c04624c802205987360b0875a1279b4a0008ba606d86c218a83961f487121cd86ae168439701582860a482c26d2875a24c8c1222383961be87021a498de10689fa16f88ed0e5e43a30482c224c91968ad86960e587065809fbe7ae47133d795126c79cc685e90f51b0cc3e1e287861498a8250da4be79d400301182c26d2849e1d6893200880561cd82d613385a2169862a1b086fe1c0848e00045bf63b88e69038fda28340030008479123c0660d08d9216f80de874400323989fe283800262e848e63646c3011849e1d682d60158932133873605982c26d28526168862a1abc5a617a992623989fe28387123d6462b0b082d9168d02e1c68996168865517ac5a62d29cc116fcb3289d88ed149c77e3c6902d133cc120939e761b4806690c449f1d682c2011893205980561cd8a320ec8c120939e761b4806690c85be8dc849e1be86fe1a498de0c28eba431449f2e991d23f19cc50ecc23e3c0923256a416701180561cd9efe0919fca54e808e0e181660ec849e1339efe7f28386023824625080fe03d8892220a1f216b85261f18c121b489be1c291760ea45271d882b67d3818e8008a462988a6a2d988ba3168a0e14999722d1934a2659019149c6c243b449f30f9fca7bf876209182b624989320b682120198226086926a19584361f18a4a3ef959e12744370559f4e80090ee43490a24098c0612f43b305980460159fca0239efe54e876209187361d686fe0ec8b720ac91b224a9f5689282127ae926a0d0847a3f442b325082b23f743b3011920e7bf87020599fca0e1805602387620ad87362498fae7d5894a084926a1958fbe5679931059c0467bf9fca0e18056023953a091873605983b210d84cf06991b21f19f5690e9eb910ddefe7f283860558762091894203f80f6220852689185ae10d84ce1f145af091895608689be3089e99149d7c64a3986e6219592313889e16b86ba1fda0de35e43b37f29efe1d882460ad892624c82da019821a0ec84361f1a37229284cf3f1849f304993226f443705590e2800a45a1ab8efa35e86a216e87f50ecd7c6440928e621984a313a0022138b765b941677f29efe015875a48386fe1c08a328dc81662dc82b20bf800264b849e62e42b325080fe3648479059d20e8dc9efe1c09ea67f28386015808e0ad89263eb9f5664c82923f2862a6464047015873601182b23e983b210d875e11d84ce0c7912e05988f2249892a14944cf30f80b24aa911a1dc85ba26588fe) (ReplayFast.packedGroup 6 0xd80fa1d680428888d9224e8b720b0892e042893e28c849e11e878a1bf99263bd4043015803600082c20b68292084875a24f893a03aa20203e810a1cd80421e2825249a965e0489585094c736000893e042803624e805603aa2020b082da08480421e282921d680fa28c9592048c6ba048404353a94ae5378c3e517403700d841a04280021cd892e09480420c283620c68c02314934243a93450d8d02e0b18f990c2c30a3a98c02311945243a94550c2d02e4b08c4651f40430948c3e1cd810a00d841a000892e06a805607b875e3b9893e304830a0108e8e92784aa04382d23b086ce54088222f88c2638a8bf22fd83620c6803a1a1842e1f384d2159813a2de889a31e8e923a685e637793a286c938d00ec03a3a7839a139845a29b43633e6831a4ea93ba286889e8caa2ee7a840430c28c120948c3e1cd810a00d841a000892e06a805607b875e3b9893e01082da0aa8a020af82ba39d83620c68af213286f61bc844217383be13e87ce2959dce03b806a13644fb30486869338e9e03b84db0ec84e50efc7360428036106800224b81aa0948c3e015893e3b980420b682aa0c283620c68af213286f61108c122808e7607b875e3688c2a30c86ce40d9dce01a84e686883be1968a29132cd6e35a8e9239b90e617693b50efc73689e84da782855e6da951633d9b8e43a92dd0d8cc3e2888f9a0c693aa4f193ba286889e93b430b304825230f87360428036106800224b81aa01581ee1d78ee624f80b20c2894a3a3a49e12a810e08482d23b086ce54088222f88c2638a8a2e08c83623a986be0ef87ce1a095ea1148352159863e2dea0da35343bf7269d2a2ee9d250d8d4c24b094ae51fa32a27286be70c8e810c2c30a3a998c6132430b4b098c65374253000892e00d841a0944037106800204287361d6892e13e80360ef831a0d8403701582c200082da01981ee24b841a1d68b7224f81fa7cf822e04389563bd847a3ae8376905841e7668a3629c830a00d9dde1f887f21c09cbe6c39c627058d9a207452701580661d682c2304804225290de12a810e1b388223098bf22fd9e3a10b86820e68ce619e95c913ec0560b080020b6806624b841a1d68b723b9810a24f8a3212781fa7cf822e010810e2558ef611e831a107934e1a8830907ec94a43781533bd8479010cc120199f3e80fa04e08b810e010895607e86ce3398151127d4b253594c653a85a62d3441b24e80010a3cb4a0a343bf4be92fe43a93010d8ccde505428f2d494c1094c10a24f85324b8915506ac78a1dc8e62641947643a9481048c75a0b082da019830a1bf9c9a6b884b61299d2a27f9bd9042c00224f80561cd82b605f9dfe24b8762008809224e81ee0b69dea08480660978252042875a08b87c63b0950211484e60d49e223a781161598be22de81220598e9235487f218f416731e8c7e30f8c4e3019701048c2b6000805602481ee77a89b224b825e05f810a1d687c677f82da24e8022094806608b8ec2114893e54084e63a785667778ac22de9e220458be26e5841e0ed87620bb81c21cd81220598c3e31e8e927ad9e8e28686be2659341059c6be14c41236c29c5a0489c11042c75e0008056024893a2dc82b60b6817e07b9dea09792720948066084876224b80b21cd9f3a1bf822e2e990de11e8a321ee91a630f951231e8e963a88cce362810a88f858e2728b0a40b410b1fd9bba17c9c8d024c1ee7f2404731386f5000c04601581aa0378166042800224a8202024822608f82d20b3892620e82921d787ca30583620d084d213796fe1039eba13ea1fe29e828d0d8c0460428166015800224a820230587ca02482921ab81aa0378736089823e0b482ce79b892620e82861d783620ef89be2418a0e2f3841a188886e43d441b305a3723809cba0c7a3750efc0de089829210684e60d284527ae43633078c0e78e8ca67ae8196072c45287f41ab0158046000892a024a11e02680660cca29e91f81660428202089823e249883a0b482921d787ca30581ca26b8c1e30281aa22c8c5a13484de28384fa242828f1fc8d99072c6ae58641ab0158046000892a024a11e026802e01983328a7a47e059810a080822608f82d20b3892620e82921d787ca30589ae3078c1a3038c0a22c8c5a29b8a0e2af890a136a14e07290f621ba371024c73601181660428056000892a0808926927823e0a3829a02489b67ca87ca1d782da0ae85de0af8a0618483be03c8362127a1a210681aa3298e1224843630d096fe0d893da6cd8c35127c5de139997a2908a6618d441b89e84da9038c362c1a13a8b843bf807806a0ef861e18185ba3cc43bf891861d08fc66e08f43b389ea1a2903903a30d428f0158046059800224a810a08087ca249a49e0b68a0230886d66c9806a0a389be244891656d8c32305856e15890f68dc886e1604203304824e90e9e761b485be8ba82d28478a2e0c1849d042c046000892605987360b0875a6d2810a0ef87d20b583b21688b4a0808e6e7b4a1ba)) (q (ReplayFast.packedGroup 6 0x92785e60b48daa375950223d81b21d6936e310a1a60ab8e8227d897e082c20a64a41b3010893a000893e033805604b93d24ec8b4624b93c222781aa92782d2540875e07e930906ad3b228689f24f288d27e08cd5048c89e24f939e21381c202c82ee0ad817e77f812224382da1d89b9617993520ed8d7e36a8dd635786a223d88fa1fd8b820c98bb633c9ef632399de262412f3b9893e02c989e61491124f5987687780fa0848226566887a62640cf010893e000805602c87360c680ce24e892e07b812e92782120b4950206a94ee52d94ca53686be2728b46179884e2278daa3328dd621d8fce2c288f62ba93f25198b7a1b3a28106ac21209a893e02c817e77f9dea1d89b9608c825e0ed81aa35c85e635f8cca35786be1d882821fd8986272858e5cc823a76f41ab613988a61c902e272884e22786be2c28ec63318cca3348cce3749eb636c8d8223d88fa8e987f62b1881214581161a2a03104bc26a04894ee52d94ca5398b4608586e9048c2b60f99de9033c31a010893e000805602c8736627985253c893a272892e07b82b605f98760b6988e77a8762084884e08c825e5db86b20a08ec63318cce3748d829289f21010c1aa06c81220338002015804216e85b246099e24a591a203f80f204b894288082023e2404306a81b204880ce000873604b80424609236678926e4a582ae310a1a639b8e8635a8d8a1bc87f617385d21ae92164688c121b2404304b81221d781aa06c80ce00080561cd823e24a82023058042093831e521946686986a253e424f8fa94c908fc736008894203f80f6038888a224888266d80420588c1637394ca53990fe2d19005058c24e90e9e761b49dce0ea412f04881aa06c80ce000892604b87ce2e981b60589182678927e47c816a4ba416324981b62e987ce0c7948653694421da81624ba41ab06c800206a41b308f81b201580ce7f2808e0ad812200087361d782ce06980fe03d8892220830616b828e16e8f0680041a77f29efe2508252069a43a1f143070ad82ce7f2808e7bf876209180fe03d8892220a1f216b828e7d3818e8008c92432911241e903d0a3dfca02382467bf82b61f19e761b483a908fc1b201580ce7f2808e7bf876209181220008736442929244397ca627825203f990a08f425309189427d591b27ae423f03fa1f256598961ae94fa17641b301580ce7f2808e7bf82b604889326d28926008823e09485ba7d580660a4821a84782fe0a387c606c8c1222b96850a3e0020d0828d0bfc05624c9fca0239f568478292019875e24980220919efe0ad84de15a828e29289be0c18f6e188428f7d3854e79b842e3098621094c0ce0ad9b4a24c81220008736613989662782da89fa4bd08fc0ce0ad9b4a24c8122000873648d925e19592960b68c4292f4123033800201587361d6812208f8b7206a828e4a591ce49b96262d282521b580fe2ac925e19582b32fb8e261ba42534738d9209491a10a3c1aa2dc831e16e94f250794ca2d2813e0a386d603f8ab252d8dba539428f5078d924fc82530d59bb508fc1221d682c2033800201580b224989326d2802206a823e4a58f06473927e49786565898b4a9078bee2708e8236b8dfa2bda4e208391a108fc02224c80b20c785ba53c94e65078f8e53694b69078bee2708b4a3a08dae37e8af693893f2083c21203c80de4f641ab4a4831e53b41231d680ce00080567bf82467f29ea6483953a1bf870202396220428b720ac91b20bf9f56403a1ee1a89919042c75a4839efe7f2805602387021be82c23eb9f56645900e12390c264640cf0008626033800201587360a9893224a888a042812206a914e4db93b24f085ba869890e3a19352362876692c41ab24c82b60c89c0a48d926e540897204588b61af8b4679b8c2a4279215048c002124410b01582a624a802224c886203380021d687ba124810a45393b24f08e0a3978f4a1ef9331042c00203380560a98932218875a1ee84922dc888a24a82b60c8926e1af8e0a25281163bd8c2a306878d033c0026e940430c794f100dcbee7034003000893e00d893a01580ea880892e03580fa3b9810a02c873601081aa1d780ce048820e43a8ff239b8e827b48db637e9f6a261899a08f98327c9957d08fc92e24f926a2fb821212c909a877420f24f893a03aa202064926a1c682128779e76406412330f893e24ea20224b8ee608f8c1290e9e761b49eba08483b249a819261e983e55a96da11484e60eb9e41033c93e24e80ea880892e03e8ee602c80ce0488de2304824e79d86d208482520a382ae0c2984208395890c2c0d260d887a560428f5ec97be2e190b5094d82a5e895760ab820f1ae8af6101412324f893a03aa20203e80b25388f86463821287740cf5f194ea61b9886612989231382ae27088161269765010c00200d892e015893a03e810a0b0875a0b68b723648292010a22204880ce1e282523d782d608395122e99229094c47a1bf85e9033c736337847a0a386fe03341230158002) (ReplayFast.packedGroup 6 0x249810a0bb9e7601b85561f2815a2e981b60529b1d048d24e5e197e2601990e31382ae0578b8612f89a249540f31cd800200d804624c8926042802201580b21d6857a04d80f2608909249497e6605980a2d285aa2708a162fba41e36b8e822bd8dfa559820e25940f3249812203c4137249802224c80360bb805679d84ce06d8395048cb4a0bb817a18697fe34d971103cc926008893202c924e42298125f8980616a89c20578b86213a34e9168af63698e4655888722f080f203788122d093da8089eb9042d81a60797de603980230f89c2517894621382128099e7640b404700d803200087364e093864e2937e2858bee7a38e6e7b480424d58fd604d404300c80024e080360bb875a249852215e403700c80020158036010894a8758e8e6d28c1a5869675010c056000803200d892624c873600e80421d7804652794a251a9492522949678185da5178e6e084a45a01b8159011c93200087367d5821201180cf60897e66059e06517404724c9f56086805601982127bf87627f2892600087360119e0603386565179239033c00224c89267f29efe1d880567d5806608680467818212008873603387c680084365179065033c9327d5821a01582920199efe7f2838602382460ad89260088002304a43a7d3888e012814a29288ae26f88ee63081e60bf4047008924e42297865f898068008c4e2138259010c736000805600c803624c803a249875a15e8042033949d010c0021d6857a0b0892600880561cd9efe7d5810a1d886fe12385aa19f847900ed81a60797de603949a30f945e0849f5500dc0424ab403300c893e00e826a000805602c873600d892e048a49e0b4950206a875e781816604e8a1a05f8b4631a8e6e3a08dd20818db60ab80465f9980a27293de082a009011c2ae2869e062d18c6a39b9ed235a82ee07b892e4008d1a6728c7a01196a62de84421598e9e139417f2869e0624fa49e3a381ee24b8ee660797de600978206182c65ab902e30484aa0438ec21b3838e11488221598be22de9406319413b08d893e92781ee24b8ee65fc97fa5f497ea08e97762138b863f590d63048e9a5a884aa3778ec223d84522268139059c1ee24b826a06c8a1a059949a34894a1059de06540893e927821207b8ee605f9dfe77a87623b0825e1f1845213983527888e9e04585662f88b7a3198e6e39e9ed235581661a6863d06cd48e7f0823906ac0021d681fa15e412300c803a24b803624f80021cd825606a403724e803300d803200e826a00080560488e8e06c823e48f92522868b46317900247e8106490423f0c5803506cc036000a209048c03609a80021cd831619d403700c803a09a8002015873600d924a48f91660a9892a49084fe494403700d80563a3803200e826a000812206c948e5289002524823e51a8c46512810730484aa24a810508fc736000803604881b2528803a00c948e64499aa39f8e523a08dca40094920158e8e09a875a15e85aa6f0a17e06fc92a2268b7a0419fb66dd41b300e805600c826a00082b60a9892a540888a220811630a8c1a77d825e06c81be08e8b466b981e6728423b18e97f906fc94a000875a3bd857a4378d4106cc26a1a6879240086d9048c03a00d803209a80020158736607949a5fc8c3e0a98a1a24a888a2209802045889e2f88c1a38d9e8e77d857a39b825e1d69ed20819f0240b403700e803209a80020158736048842a0a9892a06a81ba00d857a1d68a9100dc26a0d6803660241ab60798c6603412f2859bc500cc26a0008056010812e2528e8e20b89320419fb600b803202584aa53f89263068c1230288aa25d82d23a28aee55c98ea0de85561f285720569b1e0c5918904bc05609a804200e80021cd86760c5812313094a1033d49a528916652594922d28a160cb8ffd00ec0ce1cd8002048812e0158e8e24f9f620b495025f8892e601884e08782125fd981a272908a423826a02c98226808dda3779f063338e9a21c8fce2c28812558971e04580ee1b385262fc8bf65e1875e38a905600ea30d04bd81a24f892e095412300080ce5fd981a09a924e04b98121408002608924e01582a6048892a222888227598060458b8630691e677d8e46097a3de199875a15e412f000826a033924e5fd981a2848502048c002608924e01582a624a9806048857a1d697861998c4e0979f4e7af9dea5ac87620559661048c89e2e18e59033c93a015826a0108002147404324c82a5000c0561cd8002010893e0338ee624e892e07b812e04880fa03a809288081aa06c82120a482d206f8b4608e86ea56385b21ae8af66469ca27278b22799423b52d956e61185b21ae8bee6c282f688e41bf532819260b985e55e8bee517884e16c86ba93889ea37f41b324f80ea880a1de43290ae43e8b4606f41ab24f80ea8808ee602c984e442989661c988a8778a1620589c2084896237ba3a5048c0560008042033893a04b81ee24b893e02c87364f4939e4ec93c22868b46287884e22781224b281aa)))) (q (q (q (ReplayFast.packedGroup 6 0x53a80021c69eca537436740b86a2301947e7e396161ce8c550d6c4760d642d70d982d50a0c282898442b0a092cd106c28244544070a094fd03bc28203b43e70a0a4dd07fc28207f43db0a0a2950efc28288743b30a08e650ebc28254343ab0a09e850e9c2827ae43a30a09dcd0e6c28277543970a09dd90dec28229b404b0a080490d8c2ea8b29b3d07eddca07e435b29482d50a3c4f20a3435740b971e2d1970d0d4c8622c340cf033a396528434b2969a990d1e24208e432f16387867c2880d0cac00282d432700083130d28342237a05a08e430b0928c1a30a961a0a843070a0834a58742ff0f89a8630d42d783082850b4c28200082a60ba822277342cf0b387ee1fc9d150b3dcb61fa9ca10a0cee608c82ce0a08eae3ca42cf00082d20ada0b60b342d388483220c68eb50a0c2320a090963e4831e3c3428308ca18600082a60baa0b66a5828272b8f6a405908e0b190490a9c0020b8429b73c9d5617e9d110a3c4a208e428711f84ea08e4283253880a0a28c2226f426713b848a08e425f09794265a7878a5a4425f097878284a425f521878651a42571db876a510424f1b3a3c508ec57a095823a28c825e24e87ba24b826646982d60c693024bf824e4be42671e28c3e5448c7a3a68dde3948266590a00a59442671638bea30b8bc1097c266095823a28c87ba0a0912247182d6469858e2e2880e3a68dde3948bea09742830c78239099c31a08e425f46f8bc22498f4108ec25608e82321ee94164a7893a24b940a093940d096cc1239d423b096823a3d7425b1d38a3108ec2561ee823e08e89c228c8a1630f800209694162fb8e0e203425b7f8a089095c0020958fe2096930a59b82d64698fea3fb8a3224e918624b964a3df941d096c0020c682577b7941d062c18a07c42530aba351093ca324008b86146823908fc00218c423b15e8232504831215e8a3208c94121ee96661e28c3e24e892e064964e1929f7680242330009edd089c0ae19a420f32291a1082c58642a418b0629421081c2c21ca420379d9e7a3e582e107ee4ca80e41bf2fb82163e041bb037a4fd06cc96e45b40f71ea8b8a03d41ab539819f310819d069de6e81a85dd067c742271401b00695e1061c076059417f0e983a22939e5d05ecb1e2e6417716d859254740f703d9dad05cce4207c416778886b5058c1c26e8415f0d18c9902ac41202a41530738171053c54a6d4413f0149c2d04ec40e6cc413700082e9049c77246b410b0f7891d041c3b63cd40ff0f78a7503ee05a6d684a103dd50a59c40f31ea98b1033c7721174093793811501bc31648e40570c89169011c3224ac40372058a1200d40431c6902d00cca1a00c403b0c792b500dc84e395403320589c22fba03625740233058555000c736015800200c8036008893e01080fa03a809224ba202011803a01b80f204b81ba25180ce5fe980a6a39789033c0f206e9e0601b80ce79d821203d8b463fc86ea39b9bde5f540f751797d103cd82203c97f501bd48e528948a524949640a949d00ec10a00e40470b0875a15e8b72364986a0998151010c93e4e0892e067402300d804293d804200d800201587360118022250806e080855604980cf03380f604b9e0603f81222d187220ac865103fd48a525949a2fb8eaa51740f75e1971e6a9949d01bc9420ad9fce0b381a5008c046010803600080561cd80fe03d80e224a8892220802201b875e058837a2298556041812760898165c894a25e2812e7ab4107033855603c9e0604181222d18ff20ca974d048d7820b1902d041d49252685b648240f35e1981a6049806034949d033d7f65fe8176523406f0089fca16b875e0a3a0024248ece420908a41d93fe41b4047015804200d861200087361d6857a61a804624a80ce03c8106048806e195923a05e96561ba406f1cd875a15e986a03380f2048806e2dca2a9048c12e5fe97d20648c3e317945e595970d041c57a61a8b7249398125f897f6205813e6bf40f3523916652294963e8949d033c75a2dc9efe7f3953a1bf857e094406f61a981a49297f25f7980e59a99d1011c0021d6857a00d986a2dc82c2010805625080fe1668d9264b8151010c03600c800201587364dd938a4e093863fc8e6e3a08e7e7b48dca39480426198a1a3a380461d68106053404700d8032000937644c805615ea30606fa3dd010c73600080324e280364dd93864e08ff23a08dfa39b9ed244c937e2518bee12c9372010875a4d5814e58193167d3892a2df404300c800200d93764df87363fc8e8237e8bee12c937215e892a0d6403724e800201580360bb80463a38932010a1d666d82266d2892630a88060af82c20aea01e0a6875e8f0823201b9082411906641d90d63fd404324c80360bb8032000938201089260f6404700d82ee00080561cd804624c892604280f21d7813608482d20868126033812230f813a517977e0b1971504ed70a0b19771049c2860a4892624c84ba04987cd04dc0f21d7873600080360118932) (ReplayFast.packedGroup 6 0x98091087d24e087832a486421f08791650a0c2828998049087d24a494802648f821e034892a490421f48e924a48f8b464948c3e02486560879e7606f82b5087c9c24948c3e084a19d024d2520008ece08f82b602491fa311a0b648640930b283ad009c93248e924a49480023b38926493924230f884e6f7901e36991da0c0865611d823e04d82b6087847e272900a3f3802647e91920ec8c120e786ce1bb869278380910c0c9264909252493893248e884e4929bde37a8946270a02647e82027ee82b50b2cc12098a2a28af9df5083ca3a0ea40b708382ca49780b64e7415f057a14638742cb083960e03082b5063c2ca0638301125e2f21c943f30c793ed0b9da960b943c7663849667e43c30f19c420f09a650f1c3f20f1449b6fd9b7e0f799c50bec74e1ce9369094e4a651a41b30ad82326ec849a0ad82320008c421cf82fa4608772048825245486c616c9d121fd8c2a30c8d7e7529eb642c8af63fc865606c9169094c6ce094449b0ad823223f831a31191810bec31a0add14e44c82af45280020ad83620ab82fa44a8232446878a1d384da137912e0b087b66559d4e249913e2e19d52777849a0d144df0ab89260ab914a0d884da24c91361d3913e2e190e62138e923a69eb6377a3be90144db452836208c911a1e2874e0ab8c3e0008b422d2892644f8b8631e8e923a68d6e377893244d884e23d89ee0d1912e1bd84420a142fb0be912e314823244642fb452a1ba3a68e520ab8362249913e2e1a34a0d142af452836244e8b4600082b61d38ff243a8e6e44f9ed224aa1ba44d912a00c8232195911a1e282ae0b087b65409d4d0abd14a0d8913a3fc8e6e7b48c3e86e912a08c911a1e28c7a2de9f6a26389a230490ea44f892a44d8e863628e7e3948d6a3368b4628682b644b82ae1bd86f280a82fa11085ce226815624889b61368bca1fd8af61a78a2e44744db1cba2290add13245282b61cf832a44b42b7452914e00091320d891262038e9a3778e927ad8ff244e82e224c89260ad913644f8bea44644d72808e6a0e844d313482323ac44d33bf8ef23b48f0a30f878a13584d23b744d73c28ef23b487fa20089263b68a1a2d188d23718e7e1d3a405134c7fe2008b867dd88f5131ca020a9446b25284c6343807a2ae8a02254895626b8bfa30d86d677b44672ca9e8110bdabe0db40732ab80720db4133000a0b609982e2280846a119813210b435b0b8a0b60af8359133c3260a8c2a2132c24a0b4435b0d680f90d2c7ce72b41cb28e8349042e3ee03a405b0168109054c50a054419706581c903ae05a09640d703a80d611fc3a20b8434f0d38bd20de426f11f826d0f1c3c667a446f0a1846e81643675ce9aad0cdc35e0d940cb0cd8d1635d8d123288aca0218a7e2198d962bfa2ae032413f3278cae04f44c365a924512fc672910410f218810d0f9c3b638598aa491417f197817d0e9c2220e9961a0f944bb2f5a2c112ccd1e32a44a352792ae51a819e525449f4fb93ea4f8819e4a6447708a8831042ca7e21981090d8d38208c83624b044371d384350d8c31e048419b0ad9e967f2a08a1f1819a0e942d711d82d508ec4760d841cb072823903ec47603e417305c8239126c47656b426f11d826d00fc03e08e449311d90dd106c41a08e448f11d8d91122c476191447f11d9b59119c476119446b11d846911ec476814446f11da2c9118c476858445f11d9e29116c47678444572d782390d7c35e08e437711d8375114c4d608e444f11582390dac4760da436f11d836d10bc47611843ab11d846d0d9c4f208e42df2d88239096c4e208e41871138239059cb6e4138239048c0020b7804224e893e24b8166420981e5fc97de606980208c8a22286889e2138c3e52682a682d82ea0aa8a0239882120ea8dea80e980e0eb81220968991059c2de0d993d24f381861e293ce24e93aa2868c3e24b93ba24f939600082a682d82ea0aa936608483aa1cf8dea39ba03a8978c664f1823a2f8822a05981150d9c36608c85d50d9c2de0c6818608c94e9061ca2224b893e24e800230f82320a9a0b60ba94ae53494c20aa947e3988212286889e1cf836606183aa37a8e6e80e8c6627394dd0eaded23934367286823a2dca1ce817995a81942df0b7804245142df492831a08c9179094c6be74440430c98042000823e094981e606980e2fb8a16080902e04887ae7fd8c5e0b08e923a682de7728dde084896a259a4e226097de24f893224a924a5fc9802230a289080c0023048201094c23e000825240b9e7a79d82120ea842e0d9831e195929210dca162fb878a30f8b3d10bc0020ea874e0d9c31e4a34253094989e314832a5f1425300083666258bee285825282d97c90d9cc521c6a0b65ee404308c949a010823253b40430d980427f29f56063819a0c983a5010c23e5378002010a0b6398404310b804253a442f79d94ea0848c3e1d3a4490d9c23250e87860d994ea1b49e7630f874e53d821291294dd0d9c23240b943a0d982c2)) (q (ReplayFast.packedGroup 6 0x75a852a34b8d3e2b39cb614581c211185ca032810605481fe69641530009cb607b9b1a0229d6a0708ace07e8445041c1ee11881f1032c00272d808a75a8ace07081ee6c68446041800207b9b1a0229d6a72d85160709af22b384461169d5a01780ca1239a5904fc00272d828614d9d4e054813e07187e655741c707b9b9104fc0026bc81ee6c6808a03d84122a8963e2188892696836a04f81c5054c0020ed9cb624f963e75883fe0fe9a5a7459b4e3a7408b000814a0229c3e0a18ae214f9de609ea2f5022c002022828d03fc54603f408b07b81f25bf80020a18002758800272d81ee6c681d63448cc2142808a0709af2046815205b88f20bd9d4e1518ba502cc0b2080c1f207bc0020709cb607b9a5a0a182026ac814e0e1845e2469de62b09d627539c3e0ff87e602185060e2420300081ee6969af201482860a39cb6070995e75a820203d8aa20829c3e031827e09c9d164a09b61082c53a02a40c70f3808614380c5080c1c204841070419d6107fc41e0b341fb0009d62016881a75641d300083ce0ff9c3e9239d6106ec0020a1419b0009abd063c41e6e14127049800211b82e905dc1760498002099412704981771248157000802a6af81330ba9b2a0b84127000802a04c814a6ad82ea82d98f6049414b000828d04cc28e2a9846504bda8a0799b0d049e04e03e410b01a8479041caa210b40ff2cd8e3903ddcb67588bb675a40ef84093e1038c95a19540d70e882d9008c0020d182e22808a0a02b9abe00083460b88a020c482320e8892e00881f202980a2027893e070802a00087ce04889be3048c1e308843a0f59cae55895664b5954e55595325529009008c0020c482e2008a2160ae80ee0424023000a2160d1847228e82e20ae813624e893e00a80223098a9a08b40230d1813600082e22808a0a02ba21611c8a5a8b08baa114831224b823224f81c21f3812203580220ec8c1220940d736680d61fb814a7618bba75f40d77538bba75240af0969a920a3409b0269c021809bc9026c62e17f9d09010c04267099d618099b9010c04268c862e68b404317f860a698402b000809a0c9823e03886d61b48c323088c2a07480ae010832a06980221f282e20baa38a0b48a0228282be0ae82220a28bde10a89be2b99e62216802a03d826e10688ee34380fe035956103fc3c212640f70008109010c00282d804203cc2be0a940430c984ca03886d202b87ca00880420c981d20268296088821a10a848600940af03886d20c9809a000920e091818e066404303886d20109a960a9404301080e230883261319e720b440430a980e20c98c220748c2a30c86d21b5804202684f60b080220b48a0208f800209289be21280ae1d39d566bb9c366549d4a694858a2fb80fe2bd886a54d958e80993e9038c326010800282d82e208c82ea0b48a020af822209281ba92b830a0e981fe3048c0a30784ba6a5802203880f200885ee3439e469348e3264483562d1a06e5dd40f31d38299038c0e25cb97921e997e1038c02203880f22bd959a4fb953e314954503cc00275287ea74940e3558949e5c78af61a99b15037d566558955a5538c3e2fb9285035c3f2467409b03d80020c9823e010823204c80d604b80260558012037809605d809a3048c1e3d580f204183e27908f62366a0b61e6409b0c9804204c812e00080d60098156037817602580e20268232049823e03d8e6a27e98ca05689220808f6278d82fe03c41570c982d104cc32603d82a104bc23203d80020a982c20d24127000a2168b740f71b586d230c8c2a87581d204b821e03d874e07e8bee08c87d2049a436499412700099567529a5249183de70d40f708786d61b48c2a875804204b81321a780f6049820a5db837e1dd8f7a35e8d5a19385d2055420b4b68b8a1e189e21fd899a35e8d863749ed2394a0b208295f9049c6d2010812e03d821e00096ee5a2812609440f704b80021ce815603d825382d9699055c00282d97cd03dc00204b873a08786d61b48c2a875804204c869e1e180f682d970103dcb8a76b837e03d8eea3a58e9a0558d6234e9fca193852e1f4871e094421f1b586d230a804204b821e54f959a54a92da1d2873a0d19545087e1d61d381fa2fb953654892da56341fb000832a08c80221f29d5504cc5b28db858e546952e1c6952104bc04230aa1d61b486d603c812e161859e5aa96b29198bee24b82320d18ba605287d20089d8d03cd566558955a54c813203c951d04ccbee176a3660d1954104bc1d20108c321b486d604c802624b893a08c8ba6052812e1f4834600884c275f9a6e0f79c45074c0026d341331b58c321b4800204c9abe790a21628ea0b611c810900ac02a2159e62250413338583e6491a12e07498c904bc00204b84ce1b5835904bdab60c9800204c82d603782d1024c40e84d4027494800208c9166009923e087809249291fa493865604b8c061eb8c3e39c89463a481fa48e892a49091c20bca1e9087c3021958232087430308c9166) (ReplayFast.packedGroup 6 0x8c1f20084013039814a004802a04d806601080ca02d404300a893224e8111004c2a628080720b08a0a03980ae01682be08c81360048062010807624e80b501dc0261e881ae24980b5018c1721508021010c0e60528a9601682a628080720b08a0a02b810a38581360af83260048a3e8b08aa60e8807601383be2d0802a08c8212018848600981f224f88da01180de04c809a010849e54580860c680c5042c61614e80231e88025004c0e6052802a0048022032caa62aa80c9008c3260a980720ae801200880e628082c228282320af802601680ae1e881a20528b2a0c984066b641071138405040c1c21f3817e1a1815a1e6812d039c136066a3aa790819a00a8aba032c11600040730b082be04d80fa06680720db820e06e4087041810a2198101014c31651a402708c8026021805209a831a0ca91621f281b102dc14a8a68059024c0e60114087009823206d832600a81220ad84c615d831a1d386be631832e195915a0808086454809230a8c320458d0e07b822605b409300a8326304808a07180f20f680b5021c32619083b61b3838e049808a032816e02183820b28d0a22f8cae0018091080c32630484aa05b41b7014924e0c6823245f40c32d2820102fc93a08c892606d40b701180b60d980be03082ad080c752003418b34190322eb910501bc89e2138af62ef4047011806e00a939e0c6823252d40572d1800d011c32a0818232011818a082806e0808055082c06e24b8209062c02a01b801a4d692b24e3873e43a831e062892e44d404700a806e24e8926011821a0c782b5086c06e082c31a011420700a806e4e6831a08c94b1080c31a01bc232522806e5f4820206297e65f897de40097da034832a5dc420308c948a00a93720c5892e48e406f08c948a00a937224e806d07fc746003404707f916a00a804507fc18a24e94b652994ae43a873e1d4834651b418b062823252a418b5f5802a0c69391057c2c20574023062802104cdcbe684886672e4003000813107ec00282a41f700082e502bc00202b41ef00083c9010c00201041e7000847d078c0020cd41db000823903ec00203e41a700081a505cc00205c41d7000858900fc00200f41670008165074c0021cc41c70008275061c002934417f0009cad05bc0020eb415f0008395054c002752413f0009d4504ec00272c410b0009d5d041c00269741030009d6503dc00267040ef000991d03ac00269440e30009991032c00270a40b30009ac502ac002683409700099fd024c0026b7408b0009a35020c002648406b0008205018c9ba83b80ed016c00203a400f000808a016800e7538062009400f00082320039d6a0ca87ce1518285018c0021f99cb5016c00272d805a0009cb60039d6a06e8a8e0789a59016c1da6c6401b00a8361003c0020069a5a72d81ea022800e745827e014c02a0ad400f000801a6969cb607a800e0528b7a02280526af837203d9199014c0020069a5a72d81ea003814a2de84221029d6203d9c3e14390220168d2e7568d3e01e8aba0dd85c5006c0020a1800272d800e05280526bc808270f8ace018806a6c699de073811a3428cae006406b000806a107a26e75b808a0cc810222282927569b6225e81e60384083000814a6bc806a72d800e2de808a657840e025813a8949b6e218888a75880f67568a7e83c8d7635285f66c6830609080a9018c0020149af272d80823428cae0189b1a073811a0064063000814a0149af20208d2e34f9cb61439d1601a800e2de808a023806275387de17080f6109a151018c00272d808a01840830009cb61438ace745800e022841614a9d4e6c6806315082ce07991d9014c002052806a72d84627588ac6014841e1039d1670f80826c6809275b829e38b8d2e10580627539cf61c58489024c10a0524083000814a0758d1635d829e11e9d6d014c48e052401b000814a050800601788be8319d59003c00272d814a0039a5a0069d160fe8105006c002052800e696818e000814a02c9b1a72d9af2073800e696801a2de808a28d8aa275880f62d59c3e04e86d2024401b0ed848d003c00202c9b1a72d9af2073828614583b605280820fd83fe0f380527459d6270f8aa22b68f164a0836a0009b6275383b63cf80b26c69af2046814a02280ca061800e1978019003c002753808a1349cf60cf81f60038cbe05b82ee05740cb000817e125830e05740b300083b602c9a5a72d81d20a140b3052800202283b601a8102023995e72d82860c1824202a9c3e0f4810502ac53a33e408b00080aa70f808a0ed80c902ac08a0718149022c00204f81ee6c69cb60229d6a14580aa75880f654983ea0f483fe0fe9bee70f9a5a745827a28d818d02ac00204f9cb602a9c3e02c9a5a05483ba6fb8462008415300080cb032828d02ac00204f995e02a828d04fc0020a3800272d813e70f80ca0f383d269681075bf9d61032c00207b9b1a72d808a75a851614a8d2e34f80ca03d9af208084627928c320b340cb00081ee6c6808a))) (q (q (ReplayFast.packedGroup 6 0x4f8106047812a30f81f604486ce04b81ee06a8da5000c02a00081060c5803308c811d000cc2200a800213180ae02880620118031028ce6a06c813500ccc2a045800202b823200a801a1d080a20c5938a00c937d000cc2a000811605c80460398061000c13600aa04e08c9f3e038800201981d61d08019060c316032414f0c58131050c20605380eb1d5800d016c42201640b72a98146064a40e2798326072822a07482be1358182008408f1dc808e050405703a80b500ec05602d401f007803905cc01e05c406f01b80b5062c18a02d42070079ab5080cff202d41ff007991202d408f007808d034c0d202d41f740280b507cc01e54041ef3f380b507acbea02d41e740080b5059c01e05941df3f580b5076cd0202d41d30078b25073d0d602d41c714680b506ed3fe02d41b70079e6506adbde02d41a73b280b5068c01e8684193007a279063df6602d418786980b505dc01e715416368080b5057d60602d415b16e80b5054cb8602d414f2d280b5052cb4602d41470078b65050c01e532413f00797f904bc01e554412b00797e9048c01e064411f007948d046c01e3cb4113007970d043c01e41b410b00797f5041c01e4dd410300793b103fc01e4eb40fb00792b503dcb8e02d40d716380b5033c01e5a840c700794c5030c01e02d9ab6030404f084804d018c756018407f1dc876e01f81aa53c40a70338071005c6de00540431b78041025c6de02540a31b784a1027c6de069408f1b798fd01fc6de044401b0ca801900fc6de38a402f1b787cd007c0a2011815a031802a00f801e00b807e11588aa23b402f02880460b78185007c02e007817501fc03e10182a6070813500fc01203d8326027802a08c8926028815a052805a0b78456101803e01f812a0609f3e038407f023801900fc0a2027814a11582de101805a24980463fe807e00f80d609383928be9e7207d9dba15b408f075808e0c581a1027c34200a80a201182a6061813606683a20b78456008809e0299f3e1019df503dc0a20d140eb2d281fd02fc02a00940a30a982be0ca81da03e409303a8151023c6de9298742527405f39a8175013c62a0064047002805e0398046013808b016810a01e40870989289013c0f2002804e0caa2d601640571cf805500ec32200e407b10c801101dcaaa04b406b28182ba0a0405f0138aaa23a883e07e80f5013c00a052402705888e1002c00a2118aba01e883e343834203c816e04d80926b380220288075002c1360218aba01e8d0e11a88ea05682a60ca800a06e802279c834204180bd002c2320d0840e063808e13581ba12e89260418101001da0a232800667e800a0099a46114804e10f8011013c00667e800a0099a4611499be0228c2618b9a4d009da0a02d8bb22ee9a4a0099a41002d98e02284ae682400711081220028442001805a0d081ba2c78aae08c804e2b8837a017801a0e6806a10085521f4405f02286de1b886e668e9a2a15484bd013c006009843a004400b1108006009805a0d0808a2ad801210e8ae206e8b1e0d3810e68a40076929a0a110998e016811e0028d2a32d8142001805e22f9a3e6b381b66904027682998e04f9a4606e814a2a8808a12b8ad26ac99a2073811a03f9a3a1f58512009804e6b38cb668f8d460519e4a0ed8351009c1ce22f8026001835232d83b63519e4904fda0a022998e12b8ad22c781c607499a2246814e04f8ba267e805a23a855a0479a3e12c815d074da0a66381ce056813d071ca96071413f2a59c55013c08a12b813e7969a3e0139f41071c8be715415f68e9a0a02284ae0fb845267e99da1b8833904fc05e796410f057810d03ac0ea219813d070c06613541b72ed80b501dc32625283be01d8092308843906cc06605d41a300682fa1d0938504bc8ea20f410f1b98019014ce6a043401b08c801a01481b65e1405304b8232006805206c9789014c05204c823200681c2068a16e5de41c3014815a08c801a7179775068c0b640095f25df412f014815a02d8132006823204b81a201481c204b40530068322006823201441c3006823206dc31a52041b30c69485037c0de26f41af2859ff1006c02a006936a06b82324aa41af4d5874e0c7936e04c936205688a1068c74e112401700581e20d7805a8f1a2d504bc1325de80b65b4978605680ca1469775036c12e008404b01980da0124183252807502dc23202d41770708df105cc1c26ae40e307081ad009c0e2009415b24e802504cc92e00940db036802504bc18200941230f18061044d5f64e240f72188835011c88601140e72228045038c93601140df2208045033c85201140b700a812207080b5032c04624f8025031c93201140b700983623e9831652640af24a804502ac44e016409b1d081d1025c096033825d025c5e2095825d021c34206681e501dde720ef40732258045018c176018893a6ad4063009806207a8072009406302a80e201884a6120800e03d8e22025407307780b1018c0aa12d80e1010c14a7808059) (ReplayFast.packedGroup 5 0x50d402700080c2006873e032823200b80460128091007c00200a8232003c3220c792a1001c0160008aea0518b2a068823200681da05680ca0d4805a00b817d000c0026088006605802a0159389001c0160009822052801a001874200380460458c1a02d400700081426084003005802a000801e4df938600d8005007c00200a8f2600c894a009800605c801e05b4027000802a4ce823200a803200680024ab82c600940330058232006800200c802a4ab81324de80d20184033000802a4e14007000938602b803e4de400308c800200180ca00c803e060949100fc01606e80c900cc26a00940070058032000800652798060588dde3a681de00640070058172272814a2868c3e001813608d805e01997fe41d8052317816e0069712036826200b803e1a340670058a2222781620698dd62638e060aa82a5017c01630f814a06f4033000832605c8049001c016524815207181e6525400309a814e52781fe02b81320008006525894a07e805e3068051001d49e30f81fe06f40035278c3e02b813202e81fe00081be52540033d9949e2528002001816e1aa88560219449005c016042823200580c60c6801600a80fd005c0160488032015c19e006401700c80160c8801603080460c9816e0458232032801a01280da1cf8c26023806500cc016030802a0468102011823203e878a04d8032048816e0458c26306874e12a80a6024831e00680da00b4033005802a040823203e821210d40170058112000802a041801a0278099005c01600a8105005c01a0058206015401701c803201b8232047823604382a604c812a07380ce03680120e88002005407300c810e012c2a604d80120af82ba012406f032803300c802a0c58105019c02e024401f2158085002c002308801e30a80c2045800a059401f01b802a131813600780a201980dd007c002030874e01b802a30c8136011807601c83220c7823200792be00dcbee00d40777cf80f213189b608c81d657b80e1019c066669406f01b80020308c32011874e04d82320c980ca00681560a9807e07080926a5866201e406f1b5801100dc9c2052881606b8c42006400330a802a308800208c813213180ca039814a00d938a602805260582160624053045897608a804601d80e900dc02a039814a014937a0548036018c1e64df405330f802a0398a1a05281be01486ce01897123179491018cc3e07d81e65c5405305280525ff955a054806d014c11625d822a011805201840e7)) (q (ReplayFast.packedGroup 4 0x4803e03683a206681e202a81b6022400308c800a000800604c8025001c00a000801600e400300a803a003800204c803207a80f605a8dde9008005005c01621380f623d8dde3a6801e057801900fc326012403b032803708c8009005c89e005400700193d500cc0064ef402f001932d000c782000402700194d5008c00650f401f00194f1002c0be001c01600080060358a1a007801a0a9873e0618c420aa800a39b401f00080c2011400f0c68001001c002005800600e8019001c006006800203280c201182a600080160618e6e310873e0568a1a0aa800b005813a03b808223180b1001c002001800e05c8326006804a0a980da008800a0e8817e0668041003c002005800600380c2011814a04c801e009801a1cf82b1009c02a08c80020c79be1007c002030819625c822a0c9806a07c400f00080c201181a208c8b7a05d8b1e2a98116007800e05e813200aa0420058002056818e3929eb63919ed28fe87da080401f02b8b99003c0160008b7a068817a04c815a0638e4a7729eb680e8186013400700a80062a98aaa0458232007800e000401f005800200a8232052801a04d80ca1cf82121ba802d001c2320518a62001801e0068096009402f4c9831a) (ReplayFast.packedGroup 1 0x49803600a800208c800600b800e00840070a98326)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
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
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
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
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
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
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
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
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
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
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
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
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3470:=zb 15 1 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3510:=zb 19 2 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  intro h16 h26 h70 h78 h88 h90 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u108 := (R u124 (R u112 (R u107 (zu 43 1 [42,47,59] (by decide)) 107) 112) 124)
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u112 (R u109 (R u78 (zu 45 1 [44,47,13] (by decide)) 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u104 := (R u112 (R (R (R (R (zl 47 1 [46,45,43,39,15] (by decide)) u80 80) u108 108) u110 110) u111 111) 112)
  have u128 := (R u112 (R (R (R (R (zl 47 1 [46,45,43,63,15] (by decide)) u80 80) u108 108) u110 110) u111 111) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u64 := (R u128 (m.sepC 63 (by decide)) 128)
  have u127 := (R u128 (R u124 (R u112 (zu 63 1 [62,59,47] (by decide)) 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 (zu 63 1 [59,55,47] (by decide)) 112) 124) 128)
  have u96 := (R u128 (R u124 (R u112 (zu 63 1 [59,47,31] (by decide)) 112) 124) 128)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28449 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [22,55] [32] 0 1 (by decide)) u120 120),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1009,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1009,Z1009⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp true [31,38,55] [] 0 0 (by decide)) u96 96) u120 120),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk43.2.2.2.2.2.2,(zp false [17,30,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z188,(R (R (zp true [55,61] [16] 1 0 (by decide)) u120 120) u126 126),Z188,Z188⟩,⟨Z1152,(zp true [19,21,37] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R Z2021 u40 40),(zp false [20,33] [40] 1 0 (by decide)),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z3495,(zp false [24,30,53] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,26,37] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1314 26),(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 42 1 (by decide))⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [11,21,55] [] 0 0 (by decide)) u120 120),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1496,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1496,Z1496⟩,⟨(R u124 Z2663 124),(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1042,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z1042,Z1042⟩,⟨Z1781,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1781,Z1781⟩,⟨bk45.2.2.2.1.1,(zp false [18,30,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z268 u14 14),(zp true [7,11,41] [] 0 0 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1188,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1188,Z1188⟩,⟨(R (R u104 Z2098 104) u120 120),(zp false [27,30] [40] 1 0 (by decide)),(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,⟨Z3546,(zp false [27,53,54] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1360,(R (zp true [21,37,55] [] 0 0 (by decide)) u120 120),Z1360,Z1360⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,27,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 54 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,26,37] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u26 Z1526 26),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨Z2734,(R (zp false [9,23,27] [] 0 0 (by decide)) u88 88),Z2734,Z2734⟩,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [31,55] [16] 1 0 (by decide)) u96 96) u120 120),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1098,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1098,Z1098⟩,⟨(R u104 Z1870 104),(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z3237,(zp false [20,53,54] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z332,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z332,Z332⟩,⟨Z1207,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),Z1207,Z1207⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3616,(zp false [30,51,57] [] 0 0 (by decide)),Z3616,Z3616⟩⟩,⟨⟨Z589,(R (zp true [7,41,55] [] 0 0 (by decide)) u120 120),Z589,Z589⟩,⟨Z1404,(zp true [22,26,38] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 61 4 (by decide))⟩,⟨⟨Z957,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u96 96) u120 120),Z957,Z957⟩,⟨Z1580,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u96 96) u120 120),Z1580,Z1580⟩,⟨Z2793,(zp false [17,18,51] [] 0 0 (by decide)),Z2793,Z2793⟩,(R (zp true [14,55] [32] 0 1 (by decide)) u120 120)⟩⟩,⟨⟨⟨Z161,(R (zp true [37,55] [32] 0 1 (by decide)) u120 120),Z161,Z161⟩,⟨Z1114,(R (zp true [14,37,55] [] 0 0 (by decide)) u120 120),Z1114,Z1114⟩,⟨Z1949,(R (zp false [5,54] [40] 1 0 (by decide)) u70 70),Z1949,Z1949⟩,⟨Z3388,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3388,Z3388⟩⟩,⟨⟨Z353,(zp true [7,21,41] [] 0 0 (by decide)),Z353,Z353⟩,⟨Z1223,(R (zp true [21,22,62] [] 0 0 (by decide)) u127 127),Z1223,Z1223⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 37 2 (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [11,14,55] [] 0 0 (by decide)) u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1427 26),(zp true [22,37,41] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2575,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),Z2575,Z2575⟩,(zp true [7,26] [16] 1 0 (by decide))⟩,⟨⟨Z992,(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),Z992,Z992⟩,⟨Z1615,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),Z1615,Z1615⟩,⟨(R (R Z2864 u40 40) u64 64),(zp false [17,24,27] [] 0 0 (by decide)),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,(zp true [21,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1019,(zp true [14,21,41] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1731,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1731,Z1731⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨Z192,(R (R (zp true [61,62] [16] 1 0 (by decide)) u126 126) u127 127),Z192,Z192⟩,⟨Z1156,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1156,Z1156⟩,⟨(R u104 Z2028 104),(zp false [20,57] [40] 1 0 (by decide)),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z3505,(zp false [27,29,30] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨Z459,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z459,Z459⟩,⟨(R u26 Z1318 26),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 44 1 (by decide))⟩,⟨⟨(R Z776 u111 111),(zp true [11,22,28] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1501,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1501,Z1501⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [28,37] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1071,(zp true [14,26,37] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,53,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zp true [7,14,19] [] 0 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1192,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z1192,Z1192⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [29,30] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3564,(zp false [29,30,54] [] 0 0 (by decide)),Z3564,Z3564⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u96 96) u127 127),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1382,(R (zp true [21,38,55] [] 0 0 (by decide)) u120 120),Z1382,Z1382⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 55 3 (by decide))⟩,⟨⟨Z883,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z883,Z883⟩,⟨Z1534,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1534,Z1534⟩,⟨Z2754,(zp false [9,27,29] [] 0 0 (by decide)),Z2754,Z2754⟩,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [31,62] [16] 1 0 (by decide)) u96 96) u127 127),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1102,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1102,Z1102⟩,⟨(R u104 Z1882 104),(R (R (zp true [41,55,61] [] 0 0 (by decide)) u120 120) u126 126),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z3328,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z341,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z341,Z341⟩,⟨Z1211,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z1211,Z1211⟩,⟨bk43.1.2.2.1.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3632,(zp false [51,53,54] [] 0 0 (by decide)),Z3632,Z3632⟩⟩,⟨⟨Z605,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z605,Z605⟩,⟨Z1410,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1410,Z1410⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 62 1 (by decide))⟩,⟨⟨Z968,(zp true [11,35,38] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1584,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1584,Z1584⟩,⟨Z2807,(zp false [17,20,27] [] 0 0 (by decide)),Z2807,Z2807⟩,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127)⟩⟩,⟨⟨⟨Z167,(zp true [38,41] [16] 1 0 (by decide)),Z167,Z167⟩,⟨Z1126,(R (zp true [14,38,55] [] 0 0 (by decide)) u120 120),Z1126,Z1126⟩,⟨(R Z1964 u40 40),(zp false [9,30] [40] 1 0 (by decide)),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z3436,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u16 Z358 16),(zp true [7,22,26] [] 0 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u26 Z1255 26),(zp true [21,26,37] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨bk45.1.2.2.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨(R u78 Z703 78),(zp true [11,19,26] [] 0 0 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u124 Z1449 124),(zp true [22,38,41] [] 0 0 (by decide)),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(R (zp true [7,31] [32] 0 0 (by decide)) u96 96)⟩,⟨⟨Z996,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z996,Z996⟩,⟨(R (R Z1623 u96 96) u127 127),(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(zp true [21,41] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [26,38] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1030,(zp true [14,22,26] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1756,(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126) u127 127),Z1756,Z1756⟩,⟨(R u128 (R u124 Z3085 124) 128),(zp false [18,24,27] [] 0 0 (by decide)),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,11,21] [] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1161,(zp true [19,22,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R Z2048 u111 111),(R (zp false [23,29] [46] 0 0 (by decide)) u88 88),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3519,(zp false [27,30,33] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,28,37] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1322 26),(zp true [21,35,37] [] 0 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 48 0 (by decide))⟩,⟨⟨(R u16 Z794 16),(zp true [11,22,38] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1514,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1514,Z1514⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,51,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1089,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1089,Z1089⟩,⟨Z1837,(R (zp true [37,41,55] [] 0 0 (by decide)) u120 120),Z1837,Z1837⟩,⟨(R Z3180 u64 64),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z310,(zp true [7,14,28] [] 0 0 (by decide)),Z310,Z310⟩,⟨(R Z1196 u88 88),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2177,(zp false [30,53] [40] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z3575,(zp false [29,51,53] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,37,38] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1391,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1391,Z1391⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,29,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(m.conC 8 (by decide))⟩,⟨⟨Z922,(zp true [11,28,38] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1572,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),Z1572,Z1572⟩,⟨Z2779,(zp false [9,29,53] [] 0 0 (by decide)),Z2779,Z2779⟩,(zp true [14,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [35,41] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1106,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1106,Z1106⟩,⟨bk45.1.2.1.1.2.1,(zp false [3,17] [40] 1 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z3357,(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z345,(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127),Z345,Z345⟩,⟨Z1215,(zp true [21,22,28] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,6,27] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 33 5 (by decide))⟩,⟨⟨(R (R Z616 u80 80) u108 108),(zp true [11,14,22] [] 0 0 (by decide)),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u26 Z1414 26),(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 62 5 (by decide))⟩,⟨⟨Z983,(zp true [11,37,38] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1588,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨(R Z2836 u120 120),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),(R Z2836 u120 120),(R Z2836 u120 120)⟩,(zp true [19,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z176,(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),Z176,Z176⟩,⟨(R (R Z1142 u70 70) u88 88),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u104 Z1970 104),(zp false [17,53] [40] 1 0 (by decide)),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z3464,(zp false [24,27,33] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z365,(zp true [7,22,38] [] 0 0 (by decide)),Z365,Z365⟩,⟨(R Z1302 u90 90),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,18,27] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 38 4 (by decide))⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1468,(R (zp true [22,41,62] [] 0 0 (by decide)) u127 127),Z1468,Z1468⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zp true [7,38] [32] 0 1 (by decide))⟩,⟨⟨Z1000,(zp true [14,19,28] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u16 Z1631 16),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2946,(zp false [17,27,53] [] 0 0 (by decide)),Z2946,Z2946⟩,(R (zp true [21,61] [32] 0 0 (by decide)) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [26,55] [32] 0 1 (by decide)) u120 120),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z1038 u88 88),(zp true [14,22,38] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1775,(zp true [35,38,41] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨(R u128 (R u124 Z3096 124) 128),(zp false [18,27,51] [] 0 0 (by decide)),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1173,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1173,Z1173⟩,⟨(R u112 (R u104 Z2086 104) 112),(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),(R u112 (R u104 Z2086 104) 112),(R u112 (R u104 Z2086 104) 112)⟩,⟨Z3531,(zp false [27,30,57] [] 0 0 (by decide)),Z3531,Z3531⟩⟩,⟨⟨Z512,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),Z512,Z512⟩,⟨(R u26 Z1326 26),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u49 Z2505 49),(zp false [3,24,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 51 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1518,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z1518,Z1518⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zp true [11,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1094,(zp true [14,28,37] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨(R Z1859 u40 40),(R (R (zp true [37,55,62] [] 0 0 (by decide)) u120 120) u127 127),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z3232 u64 64),(zp false [20,27,53] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z323,(zp true [7,14,38] [] 0 0 (by decide)),Z323,Z323⟩,⟨Z1200,(zp true [19,37,41] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨(R (R Z2203 u108 108) u110 110),(zp false [51,53] [40] 1 0 (by decide)),(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,⟨Z3596,(zp false [30,33,53] [] 0 0 (by decide)),Z3596,Z3596⟩⟩,⟨⟨(R u16 Z576 16),(zp true [7,38,41] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1397,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1397,Z1397⟩,⟨Z2522,(zp false [3,51,53] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 61 1 (by decide))⟩,⟨⟨(R Z933 u90 90),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1576,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1576,Z1576⟩,⟨(R (R Z2784 u120 120) u126 126),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,(zp true [14,38] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [37,38] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1110,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1110,Z1110⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,51] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z3375,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z349,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z349,Z349⟩,⟨Z1219,(zp true [21,22,38] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨bk107.1.2.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 35 3 (by decide))⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [11,14,35] [] 0 0 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1419,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1419,Z1419⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zp true [7,14] [32] 0 0 (by decide))⟩,⟨⟨Z988,(R (zp true [11,37,62] [] 0 0 (by decide)) u127 127),Z988,Z988⟩,⟨Z1592,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z1592,Z1592⟩,⟨Z2844,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2844,Z2844⟩,(zp true [21,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z181,(R (zp true [41,55] [32] 0 1 (by decide)) u120 120),Z181,Z181⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1996,(zp false [20,24] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z3471,(zp false [24,29,30] [] 0 0 (by decide)),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (zp true [7,22,62] [] 0 0 (by decide)) u127 127),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1309 26),(zp true [21,28,37] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,18,54] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 41 2 (by decide))⟩,⟨⟨(R u16 Z726 16),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1489,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1489,Z1489⟩,⟨Z2640,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z2640,Z2640⟩,(R (zp true [7,55] [32] 0 0 (by decide)) u120 120)⟩,⟨⟨Z1005,(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),Z1005,Z1005⟩,⟨(R u16 Z1642 16),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u96 96) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u124 Z2975 124),(zp false [17,29,57] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(zp true [22,28] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1014,(zp true [14,21,35] [] 0 0 (by decide)),Z1014,Z1014⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,33,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z189,(R (R (zp true [55,61] [32] 0 1 (by decide)) u120 120) u126 126),Z189,Z189⟩,⟨Z1153,(zp true [19,21,38] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u104 Z2023 104),(zp false [20,51] [40] 1 0 (by decide)),(R u104 Z2023 104),(R u104 Z2023 104)⟩,⟨Z3498,(zp false [24,30,54] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,26,38] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1315 26),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨bk109.1.2.1.1.2,(zp false [3,20,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 42 2 (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1497,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1497,Z1497⟩,⟨(R u124 Z2669 124),(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,(R (zp true [7,62] [16] 1 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1063,(zp true [14,26,28] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1782,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z1782,Z1782⟩,⟨bk45.2.2.2.2.2.2,(zp false [18,30,54] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨(R Z269 u14 14),(R (zp true [7,11,55] [] 0 0 (by decide)) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1189,(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),Z1189,Z1189⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [27,53] [40] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3550,(zp false [29,30,33] [] 0 0 (by decide)),Z3550,Z3550⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1362,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1362,Z1362⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 55 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,26,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1528,(R (zp true [26,37,62] [] 0 0 (by decide)) u127 127),Z1528,Z1528⟩,⟨Z2748,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z2748,Z2748⟩,(R (zp true [11,62] [16] 0 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [31,55] [32] 0 1 (by decide)) u96 96) u120 120),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1099,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1099,Z1099⟩,⟨(R u104 Z1875 104),(R (R (zp true [38,55,61] [] 0 0 (by decide)) u120 120) u126 126),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z3318,(R (zp false [23,24,27] [] 0 0 (by decide)) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z334,(zp true [7,19,21] [] 0 0 (by decide)),Z334,Z334⟩,⟨Z1208,(R (zp true [19,41,55] [] 0 0 (by decide)) u120 120),Z1208,Z1208⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3617,(zp false [30,53,54] [] 0 0 (by decide)),Z3617,Z3617⟩⟩,⟨⟨Z593,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z593,Z593⟩,⟨Z1407,(R (zp true [22,26,55] [] 0 0 (by decide)) u120 120),Z1407,Z1407⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 61 5 (by decide))⟩,⟨⟨Z958,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z958,Z958⟩,⟨Z1581,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1581,Z1581⟩,⟨Z2795,(zp false [17,18,54] [] 0 0 (by decide)),Z2795,Z2795⟩,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126)⟩⟩,⟨⟨⟨Z162,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z162,Z162⟩,⟨Z1115,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1115,Z1115⟩,⟨Z1950,(zp false [6,20] [40] 1 0 (by decide)),Z1950,Z1950⟩,⟨Z3432,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z354,(R (zp true [7,21,55] [] 0 0 (by decide)) u120 120),Z354,Z354⟩,⟨Z1224,(zp true [21,26,28] [] 0 0 (by decide)),Z1224,Z1224⟩,⟨bk43.2.1.2.1.1,(zp false [3,17,30] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 37 3 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1430,(R (zp true [22,37,55] [] 0 0 (by decide)) u120 120),Z1430,Z1430⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zp true [7,26] [32] 0 1 (by decide))⟩,⟨⟨Z993,(R (zp true [11,41,55] [] 0 0 (by decide)) u120 120),Z993,Z993⟩,⟨(R (R Z1620 u96 96) u127 127),(R (R (zp true [28,55,61] [] 0 0 (by decide)) u120 120) u126 126),(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R (R Z2865 u40 40) u64 64),(zp false [17,24,29] [] 0 0 (by decide)),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,(zp true [21,37] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1024,(R (zp true [14,21,55] [] 0 0 (by decide)) u120 120),Z1024,Z1024⟩,⟨Z1742,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u96 96) u127 127),Z1742,Z1742⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z193,(R (R (zp true [61,62] [32] 0 1 (by decide)) u126 126) u127 127),Z193,Z193⟩,⟨Z1158,(R (zp true [19,21,62] [] 0 0 (by decide)) u127 127),Z1158,Z1158⟩,⟨(R u104 Z2029 104),(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z3506,(zp false [27,29,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨(R u26 Z475 26),(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1319 26),(R (R (zp true [21,31,55] [] 0 0 (by decide)) u96 96) u120 120),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 44 4 (by decide))⟩,⟨⟨(R u16 Z782 16),(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1503,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1503,Z1503⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,27,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zp true [11,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [28,38] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1072,(zp true [14,26,38] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨bk107.1.1.2.2.2.1,(zp true [37,38,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z300,(zp true [7,14,21] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1193,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1193,Z1193⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [29,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3566,(zp false [29,30,57] [] 0 0 (by decide)),Z3566,Z3566⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,35,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1383,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1383,Z1383⟩,⟨bk113.1.1.2.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(m.conC 9 (by decide))⟩,⟨⟨(R u26 Z894 26),(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u26 Z1537 26),(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨Z2757,(zp false [9,27,30] [] 0 0 (by decide)),Z2757,Z2757⟩,(zp true [14,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [31,62] [32] 0 1 (by decide)) u96 96) u127 127),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1103,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1103,Z1103⟩,⟨(R Z1887 u108 108),(R (R (zp true [41,55,62] [] 0 0 (by decide)) u120 120) u127 127),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z3337,(R (zp false [23,27,29] [] 0 0 (by decide)) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z342,(zp true [7,19,41] [] 0 0 (by decide)),Z342,Z342⟩,⟨Z1212,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z1212,Z1212⟩,⟨bk43.2.1.1.1.2.1,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨Z3633,(zp false [53,54,57] [] 0 0 (by decide)),Z3633,Z3633⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1411,(R (zp true [22,28,55] [] 0 0 (by decide)) u120 120),Z1411,Z1411⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 62 2 (by decide))⟩,⟨⟨Z970,(R (zp true [11,35,55] [] 0 0 (by decide)) u120 120),Z970,Z970⟩,⟨Z1585,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),Z1585,Z1585⟩,⟨Z2809,(zp false [17,20,29] [] 0 0 (by decide)),Z2809,Z2809⟩,(zp true [19,21] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [38,41] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1128,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1128,Z1128⟩,⟨(R Z1966 u40 40),(zp false [17,20] [40] 1 0 (by decide)),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z3437,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z359,(zp true [7,22,28] [] 0 0 (by decide)),Z359,Z359⟩,⟨(R u26 Z1261 26),(zp true [21,26,38] [] 0 0 (by decide)),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨bk45.2.1.1.1.1,(zp false [3,17,57] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 38 1 (by decide))⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u124 Z1459 124),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96)⟩,⟨⟨Z997,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z997,Z997⟩,⟨Z1627,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1627,Z1627⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,27,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(R (zp true [21,55] [32] 0 1 (by decide)) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [26,41] [16] 1 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1031,(zp true [14,22,28] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1768,(zp true [35,37,41] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R u128 (R u124 Z3089 124) 128),(zp false [18,24,30] [] 0 0 (by decide)),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [7,11,22] [] 0 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1164,(R (zp true [19,22,55] [] 0 0 (by decide)) u120 120),Z1164,Z1164⟩,⟨(R u112 (R u104 Z2077 104) 112),(R (zp false [23,30] [40] 1 0 (by decide)) u88 88),(R u112 (R u104 Z2077 104) 112),(R u112 (R u104 Z2077 104) 112)⟩,⟨Z3521,(zp false [27,30,51] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,28,38] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1323 26),(zp true [21,35,38] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 48 2 (by decide))⟩,⟨⟨(R (R u16 (R Z799 u14 14) 16) u48 48),(zp true [11,22,41] [] 0 0 (by decide)),(R (R u16 (R Z799 u14 14) 16) u48 48),(R (R u16 (R Z799 u14 14) 16) u48 48)⟩,⟨Z1515,(zp true [26,35,38] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1090,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1090,Z1090⟩,⟨Z1853,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1853,Z1853⟩,⟨(R Z3181 u64 64),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z318,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z318,Z318⟩,⟨(R Z1197 u88 88),(R (R (zp true [19,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2178,(zp false [30,53] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z3579,(zp false [29,51,54] [] 0 0 (by decide)),Z3579,Z3579⟩⟩,⟨⟨Z559,(zp true [7,37,41] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1392,(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),Z1392,Z1392⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z930 u90 90),(R (zp true [11,28,55] [] 0 0 (by decide)) u120 120),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1573,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z1573,Z1573⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [9,29,57] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [35,55] [16] 1 0 (by decide)) u120 120),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1107,(zp true [14,35,37] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨bk45.1.2.1.1.1,(zp false [3,20] [40] 1 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z3359,(R (zp false [23,27,54] [] 0 0 (by decide)) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z346,(zp true [7,21,22] [] 0 0 (by decide)),Z346,Z346⟩,⟨Z1216,(R (zp true [21,22,31] [] 0 0 (by decide)) u96 96),Z1216,Z1216⟩,⟨(R u43 Z2225 43),(zp false [3,6,29] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 35 0 (by decide))⟩,⟨⟨(R (R Z617 u80 80) u108 108),(zp true [11,14,26] [] 0 0 (by decide)),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u26 Z1415 26),(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zp true [7,11] [16] 0 0 (by decide))⟩,⟨⟨Z984,(zp true [11,37,41] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1589,(R (zp true [28,37,62] [] 0 0 (by decide)) u127 127),Z1589,Z1589⟩,⟨(R (R Z2837 u120 120) u127 127),(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126)⟩⟩,⟨⟨⟨Z177,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z177,Z177⟩,⟨(R (R Z1144 u70 70) u88 88),(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u104 Z1972 104),(zp false [18,20] [40] 1 0 (by decide)),(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z3465,(zp false [24,27,51] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨(R u16 Z367 16),(zp true [7,22,41] [] 0 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1304 u90 90),(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 38 5 (by decide))⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R (zp true [11,19,62] [] 0 0 (by decide)) u127 127),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1471,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z1471,Z1471⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zp true [7,41] [16] 1 0 (by decide))⟩,⟨⟨Z1001,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1001,Z1001⟩,⟨(R u16 Z1633 16),(R (R (zp true [31,35,62] [] 0 0 (by decide)) u96 96) u127 127),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u26 Z2953 26),(zp false [17,27,57] [] 0 0 (by decide)),(R u26 Z2953 26),(R u26 Z2953 26)⟩,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1039,(zp true [14,22,41] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1778,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z1778,Z1778⟩,⟨(R u124 (R Z3102 u108 108) 124),(zp false [18,29,30] [] 0 0 (by decide)),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,11,35] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1185,(zp true [19,26,41] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R u104 Z2088 104),(zp false [24,30] [40] 0 0 (by decide)),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z3536,(zp false [27,33,53] [] 0 0 (by decide)),Z3536,Z3536⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u26 Z1327 26),(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk113.1.1.1.2.1,(zp false [3,27,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 51 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,26,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1519,(zp true [26,37,38] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1095,(zp true [14,28,38] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R Z1862 u40 40),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z3234 u64 64),(zp false [20,29,53] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z328,(zp true [7,14,41] [] 0 0 (by decide)),Z328,Z328⟩,⟨Z1203,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1203,Z1203⟩,⟨(R (R Z2204 u108 108) u110 110),(zp false [51,54] [40] 1 0 (by decide)),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,⟨Z3613,(zp false [30,33,54] [] 0 0 (by decide)),Z3613,Z3613⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [7,38,55] [] 0 0 (by decide)) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1398,(zp true [22,26,28] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(m.conC 7 (by decide))⟩,⟨⟨(R Z934 u90 90),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1577,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1577,Z1577⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [17,18,27] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,(zp true [14,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [37,41] [16] 1 0 (by decide)),Z158,Z158⟩,⟨Z1111,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1111,Z1111⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z3378,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z350,(zp true [7,21,35] [] 0 0 (by decide)),Z350,Z350⟩,⟨Z1220,(zp true [21,22,41] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 35 4 (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,14,37] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1421,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1421,Z1421⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zp true [7,14] [32] 0 1 (by decide))⟩,⟨⟨Z989,(zp true [11,38,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1609,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),Z1609,Z1609⟩,⟨Z2847,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z2847,Z2847⟩,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96)⟩⟩,⟨⟨⟨Z182,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z182,Z182⟩,⟨Z1148,(zp true [19,21,26] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R Z2017 u40 40),(zp false [20,27] [40] 1 0 (by decide)),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z3488,(zp false [24,29,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,26,28] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u26 Z1310 26),(zp true [21,28,38] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 Z2312 45),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 41 3 (by decide))⟩,⟨⟨(R u16 Z732 16),(zp true [11,21,35] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1490,(zp true [26,28,37] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨Z2647,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2647,Z2647⟩,(R (zp true [7,55] [32] 0 1 (by decide)) u120 120)⟩,⟨⟨Z1006,(zp true [14,21,22] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨(R Z1647 u64 64),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u124 Z2986 124),(zp false [17,30,51] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R (zp true [22,31] [16] 1 0 (by decide)) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1017,(zp true [14,21,37] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [31,38,62] [] 0 0 (by decide)) u96 96) u127 127),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [17,51,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z190,(R (R (zp true [55,62] [16] 1 0 (by decide)) u120 120) u127 127),Z190,Z190⟩,⟨Z1154,(zp true [19,21,41] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u104 Z2025 104),(zp false [20,53] [40] 1 0 (by decide)),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z3500,(zp false [24,30,57] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,26,41] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u26 Z1316 26),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 42 4 (by decide))⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1498,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1498,Z1498⟩,⟨(R u124 Z2674 124),(R (zp false [6,23,27] [] 0 0 (by decide)) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,(R (zp true [7,62] [32] 0 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1065,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1065,Z1065⟩,⟨Z1784,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z1784,Z1784⟩,⟨bk45.2.2.2.2.2.1,(zp false [18,30,57] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R Z271 u14 14),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1190,(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),Z1190,Z1190⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [27,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3551,(zp false [29,30,51] [] 0 0 (by decide)),Z3551,Z3551⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u96 96) u120 120),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1365,(R (zp true [21,37,62] [] 0 0 (by decide)) u127 127),Z1365,Z1365⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,27,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 55 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,26,55] [] 0 0 (by decide)) u120 120),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u26 Z1530 26),(zp true [26,38,41] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨Z2749,(zp false [9,24,27] [] 0 0 (by decide)),Z2749,Z2749⟩,(R (zp true [11,62] [16] 1 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1100,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1100,Z1100⟩,⟨(R u104 Z1876 104),(R (R (zp true [38,55,62] [] 0 0 (by decide)) u120 120) u127 127),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z3319,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z336,(zp true [7,19,22] [] 0 0 (by decide)),Z336,Z336⟩,⟨Z1209,(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),Z1209,Z1209⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3619,(zp false [30,53,57] [] 0 0 (by decide)),Z3619,Z3619⟩⟩,⟨⟨Z594,(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),Z594,Z594⟩,⟨Z1408,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z1408,Z1408⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 62 0 (by decide))⟩,⟨⟨Z959,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z959,Z959⟩,⟨Z1582,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1582,Z1582⟩,⟨Z2796,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2796,Z2796⟩,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126)⟩⟩,⟨⟨⟨Z164,(R (zp true [37,62] [16] 1 0 (by decide)) u127 127),Z164,Z164⟩,⟨Z1119,(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),Z1119,Z1119⟩,⟨Z1961,(R (zp false [6,23] [40] 1 0 (by decide)) u88 88),Z1961,Z1961⟩,⟨Z3433,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1226,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1226,Z1226⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 37 4 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1447,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z1447,Z1447⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zp true [7,28] [32] 0 1 (by decide))⟩,⟨⟨Z994,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z994,Z994⟩,⟨(R (R Z1621 u96 96) u127 127),(R (R (zp true [28,55,62] [] 0 0 (by decide)) u120 120) u127 127),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R (R Z2866 u40 40) u64 64),(zp false [17,24,30] [] 0 0 (by decide)),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,(zp true [21,37] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [26,37] [16] 1 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1025,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1025,Z1025⟩,⟨Z1754,(R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u120 120) u126 126),Z1754,Z1754⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,11,14] [] 0 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1159,(zp true [19,22,26] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R u104 Z2032 104),(R (zp false [23,27] [40] 1 0 (by decide)) u88 88),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z3510,(zp false [27,29,54] [] 0 0 (by decide)),Z3510,Z3510⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1320 26),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u16 Z783 16),(zp true [11,22,35] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1507,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u96 96) u120 120),Z1507,Z1507⟩,⟨bk49.2.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zp true [11,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [28,55] [32] 0 1 (by decide)) u120 120),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1078,(zp true [14,26,41] [] 0 0 (by decide)),Z1078,Z1078⟩,⟨bk107.1.2.1.1.1,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R (R Z3153 u126 126) u127 127),(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z308,(zp true [7,14,22] [] 0 0 (by decide)),Z308,Z308⟩,⟨Z1194,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1194,Z1194⟩,⟨Z2175,(zp false [29,53] [40] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3572,(zp false [29,33,53] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1385,(R (zp true [21,38,62] [] 0 0 (by decide)) u127 127),Z1385,Z1385⟩,⟨bk113.1.2.1.1.1,(zp false [3,29,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 55 4 (by decide))⟩,⟨⟨Z906,(zp true [11,28,35] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u78 Z1553 78),(R (zp true [26,41,55] [] 0 0 (by decide)) u120 120),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2759,(zp false [9,27,53] [] 0 0 (by decide)),Z2759,Z2759⟩,(zp true [14,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [35,38] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1104,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u96 96) u120 120),Z1104,Z1104⟩,⟨Z1890,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1890,Z1890⟩,⟨Z3351,(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z343,(R (zp true [7,19,55] [] 0 0 (by decide)) u120 120),Z343,Z343⟩,⟨Z1213,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1213,Z1213⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 33 2 (by decide))⟩,⟨⟨(R (R Z614 u80 80) u108 108),(zp true [11,14,19] [] 0 0 (by decide)),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1412,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z1412,Z1412⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 62 3 (by decide))⟩,⟨⟨Z971,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z971,Z971⟩,⟨Z1586,(zp true [28,37,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R (R Z2834 u120 120) u127 127),(zp false [17,20,30] [] 0 0 (by decide)),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩,(zp true [19,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z173,(R (zp true [38,55] [16] 1 0 (by decide)) u120 120),Z173,Z173⟩,⟨Z1130,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z1130,Z1130⟩,⟨(R Z1967 u40 40),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z3460,(zp false [24,27,29] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1293,(zp true [21,26,41] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 38 2 (by decide))⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(zp true [11,19,37] [] 0 0 (by decide)),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R (R Z1460 u90 90) u96 96),(R (zp true [22,41,55] [] 0 0 (by decide)) u120 120),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zp true [7,37] [32] 0 0 (by decide))⟩,⟨⟨Z998,(zp true [14,19,21] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u16 Z1628 16),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,27,30] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(R (zp true [21,61] [16] 0 0 (by decide)) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [26,41] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1036 u88 88),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1772,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1772,Z1772⟩,⟨(R u128 (R u124 Z3091 124) 128),(zp false [18,27,29] [] 0 0 (by decide)),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,11,26] [] 0 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1167,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1167,Z1167⟩,⟨(R u112 (R u104 Z2080 104) 112),(R (zp false [23,53] [40] 0 0 (by decide)) u88 88),(R u112 (R u104 Z2080 104) 112),(R u112 (R u104 Z2080 104) 112)⟩,⟨Z3524,(zp false [27,30,53] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,28,41] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1324 26),(zp true [21,35,41] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,24,27] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 48 5 (by decide))⟩,⟨⟨(R (R u16 (R Z801 u14 14) 16) u48 48),(R (zp true [11,22,55] [] 0 0 (by decide)) u120 120),(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R u16 (R Z801 u14 14) 16) u48 48)⟩,⟨Z1516,(R (zp true [26,35,55] [] 0 0 (by decide)) u120 120),Z1516,Z1516⟩,⟨bk113.2.2.1.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1091,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1091,Z1091⟩,⟨Z1857,(R (zp true [37,41,62] [] 0 0 (by decide)) u127 127),Z1857,Z1857⟩,⟨(R Z3182 u64 64),(zp false [20,24,53] [] 0 0 (by decide)),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z320,(zp true [7,14,35] [] 0 0 (by decide)),Z320,Z320⟩,⟨(R Z1198 u88 88),(zp true [19,35,41] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2180,(zp false [30,54] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨Z3589,(zp false [29,53,54] [] 0 0 (by decide)),Z3589,Z3589⟩⟩,⟨⟨Z565,(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),Z565,Z565⟩,⟨Z1394,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z1394,Z1394⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,30,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨(R Z931 u90 90),(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1574,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z1574,Z1574⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [9,30,51] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [35,55] [32] 0 1 (by decide)) u120 120),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1108,(zp true [14,35,38] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨bk109.1.1.2.2.1,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z3372,(R (zp false [23,27,57] [] 0 0 (by decide)) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z347,(zp true [7,21,26] [] 0 0 (by decide)),Z347,Z347⟩,⟨Z1217,(zp true [21,22,35] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 35 1 (by decide))⟩,⟨⟨Z618,(zp true [11,14,28] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R u26 Z1416 26),(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zp true [7,11] [32] 0 0 (by decide))⟩,⟨⟨Z985,(R (zp true [11,37,55] [] 0 0 (by decide)) u120 120),Z985,Z985⟩,⟨Z1590,(zp true [28,38,41] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R (R Z2838 u120 120) u127 127),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩,(R (zp true [19,62] [16] 1 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨Z178,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),Z178,Z178⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u120 120) u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u104 Z1981 104),(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z3467,(zp false [24,27,53] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [7,22,55] [] 0 0 (by decide)) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1305 u90 90),(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 41 0 (by decide))⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(zp true [11,21,22] [] 0 0 (by decide)),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1487,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z1487,Z1487⟩,⟨Z2628,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩,(zp true [7,41] [32] 0 1 (by decide))⟩,⟨⟨Z1002,(zp true [14,19,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R u16 Z1637 16),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u26 Z2964 26),(zp false [17,29,51] [] 0 0 (by decide)),(R u26 Z2964 26),(R u26 Z2964 26)⟩,(R (zp true [21,62] [16] 1 0 (by decide)) u127 127)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z1040 u88 88),(R (zp true [14,22,55] [] 0 0 (by decide)) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1779,(R (zp true [35,38,62] [] 0 0 (by decide)) u127 127),Z1779,Z1779⟩,⟨Z3105,(zp false [18,29,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z244 u70 70),(zp true [7,11,37] [] 0 0 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1186,(R (zp true [19,26,55] [] 0 0 (by decide)) u120 120),Z1186,Z1186⟩,⟨(R u112 (R u104 Z2090 104) 112),(zp false [24,30] [40] 1 0 (by decide)),(R u112 (R u104 Z2090 104) 112),(R u112 (R u104 Z2090 104) 112)⟩,⟨Z3540,(zp false [27,33,54] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u26 Z1330 26),(zp true [21,37,38] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,27,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 53 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u26 Z1520 26),(zp true [26,37,41] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,18,27] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(R (zp true [11,55] [16] 1 0 (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1096,(zp true [14,28,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R Z1863 u40 40),(R (zp true [38,41,55] [] 0 0 (by decide)) u120 120),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z3235 u64 64),(zp false [20,30,53] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z329,(R (zp true [7,14,55] [] 0 0 (by decide)) u120 120),Z329,Z329⟩,⟨Z1204,(R (zp true [19,37,62] [] 0 0 (by decide)) u127 127),Z1204,Z1204⟩,⟨(R Z2205 u108 108),(zp false [53,54] [40] 1 0 (by decide)),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z3614,(zp false [30,51,53] [] 0 0 (by decide)),Z3614,Z3614⟩⟩,⟨⟨Z579,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),Z579,Z579⟩,⟨Z1400,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1400,Z1400⟩,⟨bk49.1.2.2.1.1,(zp false [3,53,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 61 2 (by decide))⟩,⟨⟨Z936,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z936,Z936⟩,⟨Z1578,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1578,Z1578⟩,⟨Z2787,(zp false [17,18,29] [] 0 0 (by decide)),Z2787,Z2787⟩,(zp true [14,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [37,41] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1112,(zp true [14,37,38] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1939,(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),Z1939,Z1939⟩,⟨Z3380,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z351,(zp true [7,21,37] [] 0 0 (by decide)),Z351,Z351⟩,⟨Z1221,(R (zp true [21,22,55] [] 0 0 (by decide)) u120 120),Z1221,Z1221⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,24] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 37 0 (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,14,38] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1424 26),(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zp true [7,21] [16] 1 0 (by decide))⟩,⟨⟨Z990,(R (zp true [11,38,55] [] 0 0 (by decide)) u120 120),Z990,Z990⟩,⟨Z1610,(R (zp true [28,41,55] [] 0 0 (by decide)) u120 120),Z1610,Z1610⟩,⟨Z2853,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z2853,Z2853⟩,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96)⟩⟩,⟨⟨⟨Z184,(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),Z184,Z184⟩,⟨Z1149,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1149,Z1149⟩,⟨(R Z2018 u40 40),(zp false [20,29] [40] 1 0 (by decide)),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z3489,(zp false [24,29,57] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1311 26),(R (zp true [21,28,55] [] 0 0 (by decide)) u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 41 4 (by decide))⟩,⟨⟨Z750,(zp true [11,21,37] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1493,(zp true [26,28,38] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨(R Z2650 u60 60),(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126)⟩,⟨⟨Z1007,(zp true [14,21,26] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u127 127),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [17,30,53] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [26,28] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,(zp true [14,21,38] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u96 96) u120 120),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [17,53,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z191,(R (R (zp true [55,62] [32] 0 1 (by decide)) u120 120) u127 127),Z191,Z191⟩,⟨Z1155,(R (zp true [19,21,55] [] 0 0 (by decide)) u120 120),Z1155,Z1155⟩,⟨(R u104 Z2026 104),(zp false [20,54] [40] 1 0 (by decide)),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z3501,(zp false [24,53,54] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨Z455,(R (zp true [7,26,55] [] 0 0 (by decide)) u120 120),Z455,Z455⟩,⟨(R u26 Z1317 26),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(zb 44 0 (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [11,22,26] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1499,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1499,Z1499⟩,⟨(R Z2677 u120 120),(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127)⟩⟩,⟨⟨⟨Z35,(zp true [28,35] [32] 0 1 (by decide)),Z35,Z35⟩,⟨Z1070,(zp true [14,26,35] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u120 120) u127 127),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [18,51,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z272 u14 14),(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1191,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1191,Z1191⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [27,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3563,(zp false [29,30,53] [] 0 0 (by decide)),Z3563,Z3563⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1381,(zp true [21,38,41] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk113.1.1.2.2.1,(zp false [3,27,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 55 2 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u26 Z1532 26),(R (zp true [26,38,55] [] 0 0 (by decide)) u120 120),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨Z2750,(zp false [9,24,57] [] 0 0 (by decide)),Z2750,Z2750⟩,(R (zp true [11,62] [32] 0 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1101,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1101,Z1101⟩,⟨Z1879,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1879,Z1879⟩,⟨Z3322,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z340,(zp true [7,19,28] [] 0 0 (by decide)),Z340,Z340⟩,⟨Z1210,(R (zp true [19,41,62] [] 0 0 (by decide)) u127 127),Z1210,Z1210⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3620,(zp false [30,54,57] [] 0 0 (by decide)),Z3620,Z3620⟩⟩,⟨⟨Z599,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z599,Z599⟩,⟨Z1409,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1409,Z1409⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(m.conC 6 (by decide))⟩,⟨⟨Z967,(zp true [11,35,37] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1583,(R (zp true [28,35,55] [] 0 0 (by decide)) u120 120),Z1583,Z1583⟩,⟨Z2797,(zp false [17,20,24] [] 0 0 (by decide)),Z2797,Z2797⟩,(R (zp true [14,62] [16] 1 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨Z166,(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),Z166,Z166⟩,⟨Z1121,(zp true [14,38,41] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨Z1962,(zp false [9,20] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨Z3434,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z356,(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),Z356,Z356⟩,⟨Z1254,(zp true [21,26,35] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk45.1.2.2.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 37 5 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,19,21] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u124 Z1448 124),(R (zp true [22,37,62] [] 0 0 (by decide)) u127 127),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96)⟩,⟨⟨Z995,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z995,Z995⟩,⟨(R (R Z1622 u96 96) u127 127),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,24,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩,(zp true [21,38] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [26,37] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1029,(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),Z1029,Z1029⟩,⟨Z1755,(R (R (R (zp true [31,55,62] [] 0 0 (by decide)) u96 96) u120 120) u127 127),Z1755,Z1755⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,11,19] [] 0 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1160,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1160,Z1160⟩,⟨Z2035,(R (zp false [23,29] [40] 0 0 (by decide)) u88 88),Z2035,Z2035⟩,⟨Z3517,(zp false [27,29,57] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z492 78),(zp true [7,28,35] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1321 26),(R (R (zp true [21,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u16 Z785 16),(zp true [11,22,37] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1513,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1513,Z1513⟩,⟨bk113.2.2.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [28,62] [16] 1 0 (by decide)) u127 127),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1082,(R (zp true [14,26,55] [] 0 0 (by decide)) u120 120),Z1082,Z1082⟩,⟨Z1833,(R (zp true [37,38,62] [] 0 0 (by decide)) u127 127),Z1833,Z1833⟩,⟨(R Z3179 u64 64),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z309,(zp true [7,14,26] [] 0 0 (by decide)),Z309,Z309⟩,⟨(R Z1195 u88 88),(R (R (zp true [19,31,55] [] 0 0 (by decide)) u96 96) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2176,(zp false [29,53] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z3574,(zp false [29,33,54] [] 0 0 (by decide)),Z3574,Z3574⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,35,62] [] 0 0 (by decide)) u127 127),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1388,(R (zp true [21,41,55] [] 0 0 (by decide)) u120 120),Z1388,Z1388⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨Z921,(zp true [11,28,37] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨Z2770,(zp false [9,27,57] [] 0 0 (by decide)),Z2770,Z2770⟩,(zp true [14,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1105,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1105,Z1105⟩,⟨bk45.1.1.2.2.1,(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u120 120) u126 126) u127 127),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z3352,(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z344,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z344,Z344⟩,⟨Z1214,(zp true [21,22,26] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨(R Z615 u108 108),(zp true [11,14,21] [] 0 0 (by decide)),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1413,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1413,Z1413⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 62 4 (by decide))⟩,⟨⟨Z979,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),Z979,Z979⟩,⟨Z1587,(R (zp true [28,37,55] [] 0 0 (by decide)) u120 120),Z1587,Z1587⟩,⟨(R (R Z2835 u120 120) u127 127),(zp false [17,20,53] [] 0 0 (by decide)),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96)⟩⟩,⟨⟨⟨Z175,(R (zp true [38,55] [32] 0 1 (by decide)) u120 120),Z175,Z175⟩,⟨Z1139,(R (zp true [14,41,55] [] 0 0 (by decide)) u120 120),Z1139,Z1139⟩,⟨(R Z1969 u40 40),(zp false [17,51] [40] 1 0 (by decide)),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z3463,(zp false [24,27,30] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨(R u16 Z364 16),(zp true [7,22,37] [] 0 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1301 u90 90),(R (zp true [21,26,55] [] 0 0 (by decide)) u120 120),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 38 3 (by decide))⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(zp true [11,19,38] [] 0 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1466,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zp true [7,38] [32] 0 0 (by decide))⟩,⟨⟨Z999,(zp true [14,19,26] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1630,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u96 96) u120 120),Z1630,Z1630⟩,⟨Z2942,(zp false [17,27,51] [] 0 0 (by decide)),Z2942,Z2942⟩,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [26,55] [16] 1 0 (by decide)) u120 120),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z1037 u88 88),(zp true [14,22,35] [] 0 0 (by decide)),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1774,(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),Z1774,Z1774⟩,⟨(R u124 Z3093 124),(zp false [18,27,30] [] 0 0 (by decide)),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,11,28] [] 0 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1170,(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),Z1170,Z1170⟩,⟨(R u112 (R u104 Z2084 104) 112),(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),(R u112 (R u104 Z2084 104) 112),(R u112 (R u104 Z2084 104) 112)⟩,⟨Z3525,(zp false [27,30,54] [] 0 0 (by decide)),Z3525,Z3525⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [7,28,55] [] 0 0 (by decide)) u120 120),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1325 26),(R (zp true [21,35,55] [] 0 0 (by decide)) u120 120),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 51 0 (by decide))⟩,⟨⟨(R (R u16 (R Z803 u14 14) 16) u48 48),(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),(R (R u16 (R Z803 u14 14) 16) u48 48),(R (R u16 (R Z803 u14 14) 16) u48 48)⟩,⟨Z1517,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1517,Z1517⟩,⟨bk113.2.2.2.1.1,(zp false [9,17,27] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zp true [11,37] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1093,(zp true [14,28,35] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R Z1858 u40 40),(R (R (zp true [37,55,61] [] 0 0 (by decide)) u120 120) u126 126),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z3184 u64 64),(zp false [20,27,30] [] 0 0 (by decide)),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z321,(zp true [7,14,37] [] 0 0 (by decide)),Z321,Z321⟩,⟨(R Z1199 u88 88),(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2202 u108 108) u110 110),(zp false [30,57] [40] 1 0 (by decide)),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,⟨Z3591,(zp false [29,53,57] [] 0 0 (by decide)),Z3591,Z3591⟩⟩,⟨⟨(R u16 Z570 16),(R (zp true [7,37,62] [] 0 0 (by decide)) u127 127),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1395,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z1395,Z1395⟩,⟨(R u113 Z2521 113),(zp false [3,30,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 61 0 (by decide))⟩,⟨⟨Z932,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z932,Z932⟩,⟨Z1575,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1575,Z1575⟩,⟨(R Z2783 u120 120),(zp false [9,30,54] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(zp true [14,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [35,62] [16] 1 0 (by decide)) u127 127),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1109,(R (zp true [14,35,55] [] 0 0 (by decide)) u120 120),Z1109,Z1109⟩,⟨bk109.1.1.2.1.2,(zp false [3,27] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z3373,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z348,(zp true [7,21,28] [] 0 0 (by decide)),Z348,Z348⟩,⟨Z1218,(zp true [21,22,37] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,9,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 35 2 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1418,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u96 96) u120 120),Z1418,Z1418⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zp true [7,11] [32] 0 1 (by decide))⟩,⟨⟨Z986,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z986,Z986⟩,⟨Z1591,(R (zp true [28,38,55] [] 0 0 (by decide)) u120 120),Z1591,Z1591⟩,⟨Z2841,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z2841,Z2841⟩,(zp true [21,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z179,(R (zp true [41,55] [16] 1 0 (by decide)) u120 120),Z179,Z179⟩,⟨(R Z1146 u70 70),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u120 120) u127 127),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R Z1994 u70 70) u110 110),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z3470,(zp false [24,27,57] [] 0 0 (by decide)),Z3470,Z3470⟩⟩,⟨⟨(R u104 Z386 104),(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u26 Z1308 26),(zp true [21,28,35] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨bk45.1.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 41 1 (by decide))⟩,⟨⟨Z724,(zp true [11,21,26] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1488,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1488,Z1488⟩,⟨Z2634,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2634,Z2634⟩,(R (zp true [7,55] [16] 1 0 (by decide)) u120 120)⟩,⟨⟨Z1004,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1004,Z1004⟩,⟨(R u16 Z1639 16),(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u26 Z2965 26),(zp false [17,29,53] [] 0 0 (by decide)),(R u26 Z2965 26),(R u26 Z2965 26)⟩,(R (zp true [21,62] [32] 0 1 (by decide)) u127 127)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [26,62] [16] 1 0 (by decide)) u127 127),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z1041 u88 88),(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1780,(R (zp true [35,41,55] [] 0 0 (by decide)) u120 120),Z1780,Z1780⟩,⟨bk45.2.2.2.2.1.1,(zp false [18,29,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z263,(zp true [7,11,38] [] 0 0 (by decide)),Z263,Z263⟩,⟨Z1187,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1187,Z1187⟩,⟨(R u112 (R u104 Z2093 104) 112),(zp false [27,30] [40] 0 0 (by decide)),(R u112 (R u104 Z2093 104) 112),(R u112 (R u104 Z2093 104) 112)⟩,⟨Z3545,(zp false [27,51,53] [] 0 0 (by decide)),Z3545,Z3545⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1333 26),(zp true [21,37,41] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,27,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 53 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,26,35] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1523,(R (zp true [26,37,55] [] 0 0 (by decide)) u120 120),Z1523,Z1523⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(R (zp true [11,55] [32] 0 1 (by decide)) u120 120)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1097,(R (zp true [14,28,55] [] 0 0 (by decide)) u120 120),Z1097,Z1097⟩,⟨(R u104 Z1864 104),(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R Z3236 u64 64),(zp false [20,30,54] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z331,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z331,Z331⟩,⟨Z1206,(zp true [19,38,41] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3615,(zp false [30,51,54] [] 0 0 (by decide)),Z3615,Z3615⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [7,38,62] [] 0 0 (by decide)) u127 127),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1403,(zp true [22,26,37] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 61 3 (by decide))⟩,⟨⟨Z941,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z941,Z941⟩,⟨Z1579,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1579,Z1579⟩,⟨Z2789,(zp false [17,18,30] [] 0 0 (by decide)),Z2789,Z2789⟩,(R (zp true [14,55] [16] 1 0 (by decide)) u120 120)⟩⟩,⟨⟨⟨Z160,(R (zp true [37,55] [16] 1 0 (by decide)) u120 120),Z160,Z160⟩,⟨Z1113,(zp true [14,37,41] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1943,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z1943,Z1943⟩,⟨Z3384,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z352,(zp true [7,21,38] [] 0 0 (by decide)),Z352,Z352⟩,⟨Z1222,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1222,Z1222⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(zp false [3,17,27] [] 0 0 (by decide)),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,(zb 37 1 (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,14,41] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1425 26),(R (zp true [22,35,62] [] 0 0 (by decide)) u127 127),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2574,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2574,Z2574⟩,(zp true [7,21] [32] 0 1 (by decide))⟩,⟨⟨Z991,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z991,Z991⟩,⟨Z1612,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z1612,Z1612⟩,⟨(R (R Z2861 u40 40) u64 64),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,(zp true [21,35] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z187,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),Z187,Z187⟩,⟨Z1150,(zp true [19,21,35] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R Z2020 u40 40),(zp false [20,30] [40] 1 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z3491,(zp false [24,30,51] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,26,35] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1312 26),(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨bk109.1.2.2.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 41 5 (by decide))⟩,⟨⟨Z764,(zp true [11,21,38] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1494,(R (zp true [26,28,55] [] 0 0 (by decide)) u120 120),Z1494,Z1494⟩,⟨Z2651,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2651,Z2651⟩,(R (zp true [7,61] [32] 0 0 (by decide)) u126 126)⟩,⟨⟨Z1008,(zp true [14,21,28] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2999,(zp false [17,30,54] [] 0 0 (by decide)),Z2999,Z2999⟩,(R (zp true [22,55] [16] 1 0 (by decide)) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
