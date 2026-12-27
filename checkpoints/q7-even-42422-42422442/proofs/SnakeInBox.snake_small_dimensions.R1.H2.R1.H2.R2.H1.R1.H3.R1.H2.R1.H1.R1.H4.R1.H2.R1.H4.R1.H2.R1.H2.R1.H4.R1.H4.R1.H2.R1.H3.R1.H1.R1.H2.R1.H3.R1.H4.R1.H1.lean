import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s33211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 8707691942095406694412) (lf 57349)) (node (lf 10773348921001831055364) (lf 918844288233209928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634004080183119200394) (lf 8264898036627138740254) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205487591464) (lf 1008916274136809536) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 84122371432581) (lf 3244397) (lf 828753601639153702) (lf 84122371432581)) (node (lf 8560118009301034123400) (lf 1008889889079164952) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 123709085573265) (lf 9150593953745941037086) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144046262788374758) (lf 1144030867410108494) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 114908697043081) (lf 131954482741360) (lf 140753461575790) (lf 114908697043081)) (node (lf 2007225) (lf 1144024266179592264) (lf 2007225) (lf 2007225)) (node (lf 14564368585) (lf 112155286683692) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 17181696160) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715631349897) (lf 1080971124227833896) (lf 7674728333653995716650) (lf 101715631349897)) (node (lf 175926222979120) (lf 116558433468440) (lf 175926222979120) (lf 175926222979120)) (node (lf 9445746397715736690848) (lf 14227603502) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 141304291786976) (lf 1153011673687425032) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 6789140487533087719438) (lf 7158066364012550996100)) (node (lf 1035927981128999074) (lf 1080976073842098252) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306155323533) (lf 86865713938462) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579047833768) (lf 123159530176576) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2885787659) (lf 3309941) (lf 1098971778305130538) (lf 2885787659)) (node (lf 59926403964941) (lf 86871083286558) (lf 59926403964941) (lf 59926403964941)) (node (lf 8855446076609772716176) (lf 1008898681950535720) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488242360368) (lf 9150666047623862812768) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013723795) (lf 900827138058944536) (lf 8560081973902582349860) (lf 12013723795)) (node (lf 105015642841239) (lf 1117015862554853472) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007643) (lf 1144014369366392876) (lf 1007643) (lf 1007643)) (node (lf 136905775456441) (lf 122608298623024) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10671579275) (lf 10939760684) (lf 8707908134668730171440) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 927825091357048856) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 131955623329838) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 8781478916191355863048) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 801728704534691860) (lf 13221601413)) (node (lf 26940786647049) (lf 131955624009840) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644899552838074382) (lf 819742001921966110) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 954875284610973768) (lf 1941613) (lf 1941613))) (node (node (lf 9731940491) (lf 3473789) (lf 1062947379332612146) (lf 9731940491)) (node (lf 61026049777679) (lf 131951059927084) (lf 61026049777679) (lf 61026049777679)) (node (lf 729111) (lf 900812289283194920) (lf 729111) (lf 729111)) (node (lf 141303419314353) (lf 140752454746120) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268876933) (lf 756694358199435294) (lf 8781695104366632828964) (lf 10268876933)) (node (lf 35737953443865) (lf 954849992621932568) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 109959484866604) (lf 6510321741) (lf 6510321741)) (node (lf 17114816755) (lf 130856850538606) (lf 17114816755) (lf 17114816755))) (node (node (lf 1288081172555055118) (lf 139651063988270) (lf 1071984267414585448) (lf 1288081172555055118)) (node (lf 57729796874249) (lf 8265060162915189489688) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 927841584031465526) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 738678309214519308) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 747687708834709540) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 1144046257687216240) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750395977) (lf 9371846796239801221150) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307833233612) (lf 1008922878454530124) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 113810124955783) (lf 9664225326) (lf 936856485370658884) (lf 113810124955783)) (node (lf 11879645328) (lf 1008906381753581622) (lf 11879645328) (lf 11879645328)) (node (lf 1728663) (lf 927833890537193512) (lf 1728663) (lf 1728663)) (node (lf 16712114419) (lf 116009886548010) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671546515) (lf 1008895937332641822) (lf 8781532975879558823974) (lf 10671546515)) (node (lf 172626681348122) (lf 9371702677753190219800) (lf 172626681348122) (lf 172626681348122)) (node (lf 1826975) (lf 1080987063388209196) (lf 1826975) (lf 1826975)) (node (lf 141304358985919) (lf 765699906710355976) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15100813465) (lf 109964249595968) (lf 15100813465) (lf 15100813465)) (node (lf 128107668971721) (lf 9150593950447406153752) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 1080980471016194102) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 8707601870102859120652) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 1153051256375050252) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 1080973874818842696) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928820162573) (lf 86864505962526) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915945) (lf 1144024264971190336) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92919001391241) (lf 3285391) (lf 1062940782262845478) (lf 92919001391241)) (node (lf 3154468875) (lf 1143997877900525592) (lf 3154468875) (lf 3154468875)) (node (lf 114912724066449) (lf 1080950780309930014) (lf 114912724066449) (lf 114912724066449)) (node (lf 1974385) (lf 1117005965608026190) (lf 1974385) (lf 1974385))) (node (node (lf 97317584773257) (lf 139651064135806) (lf 8560036937906308562980) (lf 97317584773257)) (node (lf 2007189) (lf 1117004867438575692) (lf 2007189) (lf 2007189)) (node (lf 16711950553) (lf 131948911902764) (lf 16711950553) (lf 16711950553)) (node (lf 16577781943) (lf 122608298524708) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969822186296669536392) (lf 10939269164) (lf 8781695107665167712298) (lf 7969822186296669536392)) (node (lf 1663171) (lf 83571205586968) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 8322023470) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 8781397851398063046664) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 8781397854696597929998) (lf 4630585349)) (node (lf 1384489) (lf 112163273277516) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 1008893184392413214) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742795) (lf 139652204838976) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3408249) (lf 104465417109552) (lf 11476770955)) (node (lf 59926403915789) (lf 116559508013096) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728707) (lf 1144006672784916520) (lf 1728707) (lf 1728707)) (node (lf 132507192107185) (lf 9372063005305799114848) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243006692703223812) (lf 1008895936929988632) (lf 8560118002699601379364) (lf 1243006692703223812)) (node (lf 9076653869361651925158) (lf 131951060025456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 14227603500) (lf 1810635) (lf 1810635)) (node (lf 141303956185273) (lf 140751649767472) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269901) (lf 10939269166) (lf 140750240497714) (lf 1269901)) (node (lf 1630279) (lf 1116976278525181976) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1080987063388209198) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 1071961174046523400) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3440975) (lf 1044923084413141012) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 139652205142142) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297862) (lf 927828389891932190) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930605) (lf 927851482723237960) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13758505101) (lf 3383707) (lf 104465953980472) (lf 13758505101)) (node (lf 26941189365801) (lf 100065222246446) (lf 26941189365801) (lf 26941189365801)) (node (lf 778263) (lf 1008898681950699560) (lf 778263) (lf 778263)) (node (lf 8892402629997261095088) (lf 122608298328076) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408773) (lf 86865915248670) (lf 7674611237864660615206) (lf 14295408773)) (node (lf 11511308765289750265880) (lf 711652312329994264) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101305037) (lf 1117004865827602476) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065756268) (lf 1071984262045827155) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8191075032088930599054) (lf 918841538581725238) (lf 140753864474740) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 9371864807339775852568) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 1116992771199598646) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 801728703997820940) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 828752502127525924) (lf 40134926082057)) (node (lf 128104984289445) (lf 1144050657881211000) (lf 128104984289445) (lf 128104984289445)) (node (lf 101553901350691461298487368) (lf 9150503881753393463326) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826572574767) (lf 1144030867275890764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927828394321764490) (lf 10939924544) (lf 140750643003460) (lf 927828394321764490)) (node (lf 1466419) (lf 109960827043904) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 116559507849256) (lf 2023623) (lf 2023623)) (node (lf 16712114389) (lf 116010423418930) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159239) (lf 1116999920575774750) (lf 6789194546121779052586) (lf 12282159239)) (node (lf 140200551833759) (lf 900803493190008856) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 1117024657037197356) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204578824383) (lf 882793497022201864) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 303139) (lf 113262784528448) (lf 303139) (lf 303139)) (node (lf 7969930299079227113608) (lf 1080947481775046680) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 8855446061760190873654) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 6494019602851450667020) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 765699907113009166) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 109964250021960) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100344827939109294114947084) (lf 918821190502809630) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803273) (lf 1080976068271767616) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 6198790635083801870468) (lf 3441009) (lf 801734202898137130) (lf 6198790635083801870468)) (node (lf 128654337392778) (lf 86871082795038) (lf 128654337392778) (lf 128654337392778)) (node (lf 132506252353737) (lf 1144001175227432990) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 123159530405984) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7674566190327676371080) (lf 89620398571544) (lf 6789167521225479897124) (lf 7674566190327676371080)) (node (lf 11437512781245968695318) (lf 1117005966950203470) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16711884953) (lf 100059853537324) (lf 16711884953) (lf 16711884953)) (node (lf 66528440295481) (lf 140752454975524) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2080595987) (lf 112163272884268) (lf 8707691961886615994416) (lf 2080595987)) (node (lf 11953940561512599404548) (lf 954863186761662488) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990885) (lf 109959484866606) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 7674611221371986198536) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3375433) (lf 8560172033800502018062) (lf 2483200005)) (node (lf 57727112241189) (lf 1008919579315667022) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854107422429315212) (lf 1144001175226794014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846266603) (lf 1144037459110920256) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3506553) (lf 1062946279820984368) (lf 13624270987)) (node (lf 26941189349391) (lf 1144006673993547816) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470204565) (lf 1080956277062221864) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363505) (lf 1144046255204171888) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 151734215417860) (lf 1080971123154092056) (lf 936853187104210980) (lf 151734215417860)) (node (lf 9076653868811560468630) (lf 139647641436284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 8322023468) (lf 1826971) (lf 1826971)) (node (lf 9445854497302812229816) (lf 116011228921912) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1810593) (lf 14228676654) (lf 140750240546872) (lf 1810593)) (node (lf 15503843527) (lf 7600959361861928157208) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 1117024657037197358) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 8781587002582412951560) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3178833) (lf 140748226986004) (lf 2617368583)) (node (lf 57728185999369) (lf 1117015865977405536) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 1116979577060065310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 59930162339885) (lf 1008916276016054344) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 43433863667727) (lf 3506559) (lf 1062950677867495480) (lf 43433863667727)) (node (lf 62126769446959) (lf 131951059927086) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038938879508502) (lf 1144006672785080360) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9224480056519836713138) (lf 122608298344462) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080579607) (lf 878301993499017246) (lf 8560081975002093977638) (lf 2080579607)) (node (lf 101717107875993) (lf 6715371531134182948888) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810637) (lf 1117005965339246636) (lf 1810637) (lf 1810637)) (node (lf 1711436585663037532) (lf 7674476113383164837896) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8191210140077751713934) (lf 1008913531129298998) (lf 8781695128555888640080) (lf 8191210140077751713934)) (node (lf 128107132035271) (lf 9150512885654113337368) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 900819989354315830) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 936836692819181580) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869319544422404) (lf 3162467) (lf 1044925284241702948) (lf 79791760605869319544422404)) (node (lf 101716705222793) (lf 83572547747864) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912858317001) (lf 9150512888952648220702) (lf 114912858317001) (lf 114912858317001)) (node (lf 110621361578709332567834670) (lf 9150666036628746534988) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 97316511015053) (lf 112161125957708) (lf 1098992669026058320) (lf 97316511015053)) (node (lf 1089971177395601554) (lf 123154966773824) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777753) (lf 9150666016837537234984) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 122607895838776) (lf 8523817079) (lf 8523817079))) (node (node (lf 31337759301641) (lf 92369915838504) (lf 8707655929791062081578) (lf 31337759301641)) (node (lf 17047216286) (lf 1008889885857513496) (lf 17047216286) (lf 17047216286)) (node (lf 141302345441489) (lf 1144050653250650156) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445881518900173848766) (lf 1098966279136378888) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1351843) (lf 123158389325888) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443753096) (lf 1143997876692549656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 9150666024534118629430) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178801) (lf 1153014972490792972) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 104464343220238) (lf 1204363)) (node (lf 127005875314855) (lf 116561923375171) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713566560397) (lf 1080950779504066590) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 116562057609280) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454317793767399558) (lf 3178869) (lf 936842191719497770) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 116558836924446) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966728) (lf 900812289283031080) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722499121) (lf 1144046260975550576) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674638256168252833928) (lf 819744752580083736) (lf 8781415881189735350308) (lf 7674638256168252833928)) (node (lf 105015777091751) (lf 136353670103160) (lf 105015777091751) (lf 105015777091751)) (node (lf 680011) (lf 1008906378532012076) (lf 680011) (lf 680011)) (node (lf 13872496543863466033208) (lf 122608298573866) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1302683) (lf 131952334995500) (lf 1062953977476120624) (lf 1302683)) (node (lf 117111478853765) (lf 819738703387082776) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 1144026463994478638) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 8560081958509419560968) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3490121) (lf 738678309751390228) (lf 11074084997)) (node (lf 31338833174537) (lf 113262784905294) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465414) (lf 954863187164315678) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 136347764326464) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3375485) (lf 828760198708920370) (lf 1155085)) (node (lf 61026184060943) (lf 109960827043884) (lf 61026184060943) (lf 61026184060943)) (node (lf 9002984002601856041108) (lf 954863187835404328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856689) (lf 950373879711924232) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295408787) (lf 89620399226904) (lf 140750240383012) (lf 14295408787)) (node (lf 66524816023607) (lf 6715326495137909162008) (lf 66524816023607) (lf 66524816023607)) (node (lf 1663131) (lf 116561654906924) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 140751649833016) (lf 2056315) (lf 2056315))) (node (node (lf 990879889287708812) (lf 136350381572142) (lf 1153049060304551992) (lf 990879889287708812)) (node (lf 57729259986953) (lf 9150485864056349065240) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 1144050653250650158) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 8781695088973470040072) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 8560081965106489327636) (lf 13355786375)) (node (lf 128104447402149) (lf 1144037463741677664) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843434573) (lf 8265042151815214858270) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 1117002667073142856) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87420906365063) (lf 107212988088350) (lf 127556100817000) (lf 87420906365063)) (node (lf 62126769446953) (lf 100065222328374) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023641) (lf 954875282463490088) (lf 2023641) (lf 2023641)) (node (lf 13724936103172250681444) (lf 122608298393620) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268893331) (lf 918841536971112478) (lf 8560118003799113007142) (lf 10268893331)) (node (lf 16711622825) (lf 954855490180153368) (lf 16711622825) (lf 16711622825)) (node (lf 778271) (lf 131955623329836) (lf 778271) (lf 778271)) (node (lf 1720444884563640414) (lf 720657313366704136) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88521357598865) (lf 100066497888310) (lf 8781713156148537688168) (lf 88521357598865)) (node (lf 114912455598217) (lf 1117009266021957656) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 954876382914658358) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 6272631652368769122316) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92918464454791) (lf 3211625) (lf 140748495519780) (lf 92918464454791)) (node (lf 6789194545579406164104) (lf 900803498022076440) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 123709085573321) (lf 1117009266424610846) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 9372062994310682837068) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114908697059465) (lf 14228258883) (lf 1099005863165591656) (lf 114908697059465)) (node (lf 2007219) (lf 139647641436224) (lf 2007219) (lf 2007219)) (node (lf 8120901705) (lf 1144006672785571880) (lf 8120901705) (lf 8120901705)) (node (lf 8523800631) (lf 129757338665068) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573028832560988180) (lf 107213658521640) (lf 8707691958588081111082) (lf 10330573028832560988180)) (node (lf 175926222979120) (lf 1143997876691894296) (lf 175926222979120) (lf 175926222979120)) (node (lf 9445746397716005191888) (lf 1116992771199516718) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358904033) (lf 855774098280972296) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1351717) (lf 136352529055808) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 756691603112132638) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820872) (lf 9372062982216054931510) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195187) (lf 8781442889593360089100) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 1062953975060201484) (lf 90119)) (node (lf 10773348923200854310916) (lf 116561655914568) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 8855193846986918133790) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 1080973869248479296) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 92918464454789) (lf 3309933) (lf 882796797167697958) (lf 92918464454789)) (node (lf 8560118009301034107016) (lf 1080947483117223960) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 132505178595473) (lf 1008893186271871006) (lf 132505178595473) (lf 132505178595473)) (node (lf 1080995317913796814) (lf 9150593980134220103758) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97317584773261) (lf 136352529252472) (lf 6494001601647080685604) (lf 97317584773261)) (node (lf 16443187365) (lf 116561923932236) (lf 16443187365) (lf 16443187365)) (node (lf 16711885013) (lf 113254932529196) (lf 16711885013) (lf 16711885013)) (node (lf 16577880247) (lf 950356289404665892) (lf 16577880247) (lf 16577880247))) (node (node (lf 6789122479188201341064) (lf 92369916493864) (lf 8560172049193664806954) (lf 6789122479188201341064)) (node (lf 565315) (lf 1008889885857529880) (lf 565315) (lf 565315)) (node (lf 843877) (lf 123151745286190) (lf 843877) (lf 843877)) (node (lf 1157564758855909600) (lf 6494001586253917896712) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 872488965) (lf 3547567) (lf 855774098683625486) (lf 872488965)) (node (lf 1035920284480454790) (lf 1117004868713644108) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306960629957) (lf 918821190502826014) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052578913616040) (lf 131955623329856) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2885804043) (lf 3342709) (lf 140748898172970) (lf 2885804043)) (node (lf 26941055082509) (lf 1144001176435408926) (lf 26941055082509) (lf 26941055082509)) (node (lf 942163) (lf 1080956277062205480) (lf 942163) (lf 942163)) (node (lf 13577312604388730732592) (lf 1080987064193646688) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7748434236364146507923) (lf 918841536568459288) (lf 8707655926492527198244) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 123154967003232) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 109955995140140) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956283625) (lf 1044951123838697520) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805797005) (lf 13087244332) (lf 8781713125362212110384) (lf 10805797005)) (node (lf 8412634141899923931268) (lf 116558433615896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 136353669906478) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 1153022668803866632) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 828750302298963988) (lf 11074183301)) (node (lf 57727649128485) (lf 136353670520952) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967755) (lf 9371765731446508404766) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792478797) (lf 8855355999663247949896) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112709673787531) (lf 3506557) (lf 1071954578587369522) (lf 112709673787531)) (node (lf 11142049619144025096206) (lf 136349106503724) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 680007) (lf 918826688061112360) (lf 680007) (lf 680007)) (node (lf 132506789224625) (lf 122606285062156) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117108257235077) (lf 878294296917508126) (lf 1153051257985663012) (lf 117108257235077)) (node (lf 66524816023593) (lf 8264852997332330070040) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389402717) (lf 1144024264971190316) (lf 8389402717) (lf 8389402717)) (node (lf 17114816747) (lf 17181597886) (lf 17114816747) (lf 17114816747))) (node (node (lf 1288081172555022350) (lf 100066497396790) (lf 1071986466437841004) (lf 1288081172555022350)) (node (lf 99135754527527676485877828) (lf 8855355973274968883224) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 116560446881846) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 747685508469276684) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3375457) (lf 765702107344224292) (lf 1122313)) (node (lf 128104447402121) (lf 1144046259834699888) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843418185) (lf 954875281792401438) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957302001868) (lf 1080980472492589132) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 711647915559436422) (lf 13087408174) (lf 1044942876427747396) (lf 711647915559436422)) (node (lf 16107577512) (lf 1080963975791640630) (lf 16107577512) (lf 16107577512)) (node (lf 1827015) (lf 1008922876038610984) (lf 1827015) (lf 1827015)) (node (lf 16443662549) (lf 122606956314666) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159251) (lf 1008913529518686238) (lf 8560226090190170095654) (lf 12282159251)) (node (lf 172631513251882) (lf 83565971079192) (lf 172631513251882) (lf 172631513251882)) (node (lf 1843297) (lf 1117015860944044076) (lf 1843297) (lf 1843297)) (node (lf 141304358953199) (lf 792721504474628104) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15100813457) (lf 112155286855744) (lf 15100813457) (lf 15100813457)) (node (lf 128107132035209) (lf 1008889887736987672) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 1117009268035223606) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 1153011673955860492) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 720657313769357326) (lf 1106053)) (node (lf 1368103) (lf 1117002669690388552) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 819741997224263710) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 927853678659469376) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 110511187435657) (lf 3342703) (lf 1098969579281874982) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 756691608480841758) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353741) (lf 9372026940224896368670) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 1144027563506499662) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114910844559497) (lf 734173610880778264) (lf 8781397866791225835556) (lf 114910844559497)) (node (lf 1098979476094877844) (lf 112159850725452) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 15101272217) (lf 136347495284780) (lf 15101272217) (lf 15101272217)) (node (lf 9372063017957968363702) (lf 950373881590972452) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7969822190145161576584) (lf 4496818220) (lf 1153051258388316202) (lf 7969822190145161576584)) (node (lf 1613893) (lf 1143997876691910680) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 918844280247222318) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 6494019600652427411464) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 8560054940210190172174) (lf 1409392645)) (node (lf 26940786663461) (lf 1144026466477916236) (lf 26940786663461) (lf 26940786663461)) (node (lf 8117504253868195217548) (lf 1080950779504082974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742763) (lf 1080987063388209216) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3424633) (lf 882802294725836848) (lf 13624254603)) (node (lf 11068262641749675245580) (lf 1008898685172187176) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1990867) (lf 819747494782418984) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 1144037459111149664) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 151734215417874) (lf 1008913529116033048) (lf 8707691955289546227748) (lf 151734215417874)) (node (lf 9076653869361651925142) (lf 1144046256412147824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 123151745286188) (lf 2056413) (lf 2056413)) (node (lf 136904835801273) (lf 140752455073840) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805747853) (lf 13086752814) (lf 936853188446388280) (lf 10805747853)) (node (lf 5302198343) (lf 83571205734424) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 1117015860944044078) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 7674728314962298044424) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3457359) (lf 1062937482922655764) (lf 1105927)) (node (lf 31339370061833) (lf 139652205404286) (lf 31339370061833) (lf 31339370061833)) (node (lf 8191291231262545068174) (lf 116558836269086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722466349) (lf 1008922878186094664) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918813498284261508) (lf 3408255) (lf 882806692772347960) (lf 918813498284261508)) (node (lf 35737416622125) (lf 9664200750) (lf 35737416622125) (lf 35737416622125)) (node (lf 974919) (lf 1080956277062369320) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 1062965519932293132) (lf 7852679219) (lf 7852679219))) (node (node (lf 1745045) (lf 107212987269150) (lf 1153014974235623462) (lf 1745045)) (node (lf 12416639145) (lf 9371657641756916432920) (lf 12416639145) (lf 12416639145)) (node (lf 1843421) (lf 112158508154924) (lf 1843421) (lf 1843421)) (node (lf 1711436586065756252) (lf 140753326932051) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 8191210140627843104918) (lf 927848737836482614) (lf 8707800059272789360708) (lf 8191210140627843104918)) (node (lf 99135754527527676485861384) (lf 954876380901392408) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 100063880151094) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 828750301762093068) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061028098481635332) (lf 3490145) (lf 104464611803172) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 139648916504700) (lf 101716168319113) (lf 101716168319113)) (node (lf 12396716465226540220488) (lf 918821193724297246) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856700463) (lf 9150593979034708475980) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927828394321764486) (lf 9664225344) (lf 1044949473497514064) (lf 927828394321764486)) (node (lf 11289920813158002606098) (lf 112159850332224) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1630359) (lf 1144030864859971624) (lf 1630359) (lf 1630359)) (node (lf 16443547861) (lf 122607493185586) (lf 16443547861) (lf 16443547861))) (node (node (lf 6715326495144419672198) (lf 107212987924510) (lf 855780697632538666) (lf 6715326495144419672198)) (node (lf 12819284126) (lf 918817891967926296) (lf 12819284126) (lf 12819284126)) (node (lf 1585320401457348688) (lf 131949717749804) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099734106334) (lf 936836692550746120) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 319523) (lf 14228414528) (lf 319523) (lf 319523)) (node (lf 8560226109437932765320) (lf 9372026936926361485336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 9150593966940080570422) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 6789167508031340363788) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 792721504877281294) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1144024269602144328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939107644646129676) (lf 927828389891768350) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803241) (lf 1117004865827602496) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 828755800662409258) (lf 7379382255801213173892)) (node (lf 128654337392778) (lf 900806796556959774) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085524113) (lf 92362064101416) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913457) (lf 1144037464882528352) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7674638247921714299016) (lf 107212584615960) (lf 855777398694952996) (lf 7674638247921714299016)) (node (lf 11437512781245968597014) (lf 113259362353230) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1007709) (lf 918834384642424876) (lf 1007709) (lf 1007709)) (node (lf 66528306077753) (lf 950356289538883622) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080595979) (lf 14228414508) (lf 1153022671488221232) (lf 2080595979)) (node (lf 117111747322053) (lf 8264961083723387158552) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 116561923375150) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 8560054936911655288840) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3408201) (lf 8560226076996030562318) (lf 4630683653)) (node (lf 31339370061863) (lf 1117005968225271886) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898083468) (lf 819741997895434270) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 1117024657037197376) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3539321) (lf 1071953479075741744) (lf 11476885643)) (node (lf 61026184060971) (lf 9664053292) (lf 61026184060971) (lf 61026184060971)) (node (lf 9003002018649834406084) (lf 1116985074618056744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507191877809) (lf 1144050653250683000) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876947) (lf 1116982327987077144) (lf 1044939578161299492) (lf 10268876947)) (node (lf 1515577) (lf 6198817661073102192664) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 139646432968748) (lf 2056403) (lf 2056403)) (node (lf 9187586568371679461560) (lf 122608298688568) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1220749) (lf 123156241842222) (lf 7674728341350577111096) (lf 1220749)) (node (lf 13893165191) (lf 954873082366459928) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 131949717749806) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 9002947931467330224136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 7674611227969055965204) (lf 9597689991)) (node (lf 97318121824421) (lf 123156242071648) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712209) (lf 86869740617758) (lf 1712209) (lf 1712209)) (node (lf 68726792233005) (lf 9150666034429723279432) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105863866925062) (lf 3539327) (lf 1071957877122252856) (lf 9961593105863866925062)) (node (lf 35737416605737) (lf 136349106503726) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777875) (lf 7527172394363048755240) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 87970863013908) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 89620801388574) (lf 8707655927592038826022) (lf 3691192343)) (node (lf 136901614297257) (lf 756688304577249304) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 113258019799084) (lf 794719) (lf 794719)) (node (lf 2089087) (lf 855762003652886536) (lf 2089087) (lf 2089087))) (node (node (lf 10805829785) (lf 1080963977066709046) (lf 1153049061915164752) (lf 10805829785)) (node (lf 114912455614601) (lf 927825094444171288) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 954875283403014198) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 1044923083876270092) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152083657170950) (lf 3228003) (lf 1062939682751217700) (lf 9740205152083657170950)) (node (lf 128105521225897) (lf 83572547764248) (lf 128105521225897) (lf 128105521225897)) (node (lf 123709085573325) (lf 927828392979054622) (lf 123709085573325) (lf 123709085573325)) (node (lf 110620845065368920025317422) (lf 1080976069077368908) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 114908697059469) (lf 112163273441356) (lf 140751448309840) (lf 114908697059469)) (node (lf 1515699) (lf 131951059927104) (lf 1515699) (lf 1515699)) (node (lf 6510288969) (lf 1080956277868068904) (lf 6510288969) (lf 6510288969)) (node (lf 8121147447) (lf 14966833312) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 107213658357800) (lf 1153018273038991402) (lf 31337759285257)) (node (lf 139650796011678) (lf 1080947480969183256) (lf 139650796011678) (lf 139650796011678)) (node (lf 123709622460577) (lf 139646433460268) (lf 123709622460577) (lf 123709622460577)) (node (lf 9408965512754617893054) (lf 140748226887688) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368227) (lf 131952334995520) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 756691601769955358) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1080963974449463350) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211569) (lf 6789194529629104635916) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 1098966279539032078) (lf 1335435)) (node (lf 127004935774343) (lf 116561924350028) (lf 127004935774343) (lf 127004935774343)) (node (lf 130305886871693) (lf 1116979577059901470) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579048063144) (lf 1080977167783411776) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7379454317793767399556) (lf 3195253) (lf 1044928582776586282) (lf 7379454317793767399556)) (node (lf 59926672416811) (lf 1008893187614048286) (lf 59926672416811) (lf 59926672416811)) (node (lf 8265082710607389065360) (lf 918826688060948520) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992464) (lf 136353669939320) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 878301993096364056) (lf 1153014974101405732) (lf 1204243)) (node (lf 101717107859607) (lf 14228258940) (lf 101717107859607) (lf 101717107859607)) (node (lf 679963) (lf 1080963973643681836) (lf 679963) (lf 679963)) (node (lf 13872496543862660726840) (lf 936842186552115242) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269907) (lf 131954482479148) (lf 1071961176730878000) (lf 1269907)) (node (lf 125908377247941) (lf 9371765728147973521432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 116562057609262) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 1153018270757289992) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3539273) (lf 747685509006147604) (lf 13221568645)) (node (lf 57728185999399) (lf 1144027568137027662) (lf 57728185999399) (lf 57728185999399)) (node (lf 100948774286038799349235726) (lf 8264961087021922041886) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 1144050653250650176) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206988890263601156) (lf 3391869) (lf 882803394237464626) (lf 1206988890263601156)) (node (lf 25841409253391) (lf 112159850332204) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002017000365523092) (lf 8264961092519480180776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347153) (lf 936823495659749384) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268876933) (lf 83571205759000) (lf 8560172045895129923620) (lf 10268876933)) (node (lf 31339772715033) (lf 711652308303462424) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056347) (lf 1008916274136809516) (lf 2056347) (lf 2056347)) (node (lf 8523849851) (lf 122609506697296) (lf 8523849851) (lf 8523849851))) (node (node (lf 1302559) (lf 136352529055790) (lf 1153051259327840312) (lf 1302559)) (node (lf 57729796874309) (lf 900803496679899160) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 139646433460270) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 6493893502061884063756) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 8707655917696434176020) (lf 11208351879)) (node (lf 101716705222823) (lf 1117024659922944112) (lf 101716705222823) (lf 101716705222823)) (node (lf 53331750412361) (lf 8855337962174994251806) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994218402152652) (lf 1144024264971616328) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113809185431687) (lf 10939924524) (lf 129755124072556) (lf 113809185431687)) (node (lf 11216124826914795126824) (lf 918834389206007862) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1777815) (lf 8265060171711282511912) (lf 1777815) (lf 1777815)) (node (lf 1675405039932162148) (lf 140752454844436) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10671562903) (lf 927848736225869854) (lf 1153022670817132582) (lf 10671562903)) (node (lf 16711622809) (lf 8264898033328603856920) (lf 16711622809) (lf 16711622809)) (node (lf 1843423) (lf 136353669906476) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529118) (lf 7674512142180183867400) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123705863954585) (lf 107214598537270) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107668906181) (lf 116558434107416) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 8265069186607118663734) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 6493992581253686394892) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499207) (lf 3260777) (lf 765703206855852070) (lf 110510650499207)) (node (lf 8560118009301034123428) (lf 918817896531591192) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132505178595529) (lf 116558836760606) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 1144026463994871884) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 97317584773263) (lf 14228676752) (lf 1071986464424575084) (lf 97317584773263)) (node (lf 16443138213) (lf 116561655496776) (lf 16443138213) (lf 16443138213)) (node (lf 5973286937) (lf 100059182383148) (lf 5973286937) (lf 5973286937)) (node (lf 17114800375) (lf 134154579869812) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573028832560988168) (lf 918841537642201128) (lf 1153022671085568042) (lf 10330573028832560988168)) (node (lf 21475369016) (lf 83567179055128) (lf 21475369016) (lf 21475369016)) (node (lf 8302034753247350751392) (lf 100063880069166) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141303956250849) (lf 7674584199774221926408) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 10773096719422698307588) (lf 10939760704) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758980235) (lf 7379454321087469649950) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820840) (lf 1144014369366966326) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227955) (lf 1153018271025725452) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 140750240186380) (lf 155655)) (node (lf 11342749829) (lf 1008916278633300040) (lf 11342749829) (lf 11342749829)) (node (lf 59928820162629) (lf 9150341752166807830558) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803303) (lf 1117002666804314176) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92919001325701) (lf 3342701) (lf 936839992696242214) (lf 92919001325701)) (node (lf 1400875) (lf 1116976280136253464) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 9371954882630858309662) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374734) (lf 1008919574550937678) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114909770817677) (lf 10939924604) (lf 6789149506826970382372) (lf 114909770817677)) (node (lf 1351829) (lf 1008918476381487180) (lf 1351829) (lf 1351829)) (node (lf 14564368537) (lf 14227456044) (lf 14564368537) (lf 14564368537)) (node (lf 17114783975) (lf 1004399484933111844) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969714099905612644488) (lf 1144021519011135528) (lf 8560226092389193351210) (lf 7969714099905612644488)) (node (lf 1614019) (lf 1080947480969199640) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 131948912050222) (lf 876647) (lf 876647)) (node (lf 141303889133792) (lf 7674593206973476683784) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 7674584203072756809742) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1117004870861127756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886822541) (lf 927828389891784734) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 136353669906496) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3252619) (lf 801737501433020464) (lf 9597722763)) (node (lf 59926672416805) (lf 92368640770088) (lf 59926672416805) (lf 59926672416805)) (node (lf 679955) (lf 1116985074618040360) (lf 679955) (lf 679955)) (node (lf 132507192107241) (lf 9372026976508780085344) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 927848735823216664) (lf 1153018272636338212) (lf 1220629)) (node (lf 135802505322663) (lf 1144037460319125600) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 112155286831148) (lf 1827037) (lf 1827037)) (node (lf 141303956283609) (lf 1044957720908464176) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1319067) (lf 139648916504620) (lf 9003074054247129382960) (lf 1319067)) (node (lf 8412670170696942895236) (lf 1008889885857677336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 14228095022) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 936853185225162760) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 882793497827508244) (lf 13221666949)) (node (lf 31338833158153) (lf 14228414588) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967695) (lf 900806791725056030) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792478765) (lf 918844283468480584) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13758472331) (lf 3539325) (lf 1098976176351641650) (lf 13758472331)) (node (lf 11142328842871013457934) (lf 9664692268) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 974931) (lf 927833887450071080) (lf 974931) (lf 974931)) (node (lf 141303419117745) (lf 950356287794053132) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14295441557) (lf 86864371671070) (lf 6494019617145101828134) (lf 14295441557)) (node (lf 66524816023577) (lf 8855148807692109463576) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369933) (lf 927853678659469356) (lf 8389369933) (lf 8389369933)) (node (lf 139654823035114) (lf 17181696190) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 105014166282383) (lf 107214598045750) (lf 140753327603820) (lf 105014166282383)) (node (lf 99135164195684672269221896) (lf 9150503878454858579992) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 1008906378532094006) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 765699906978791436) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852209159) (lf 3408225) (lf 792723705108496420) (lf 40133852209159)) (node (lf 101716705222821) (lf 136350381604984) (lf 101716705222821) (lf 101716705222821)) (node (lf 62128917192781) (lf 8265060166213724373022) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1117009269511618636) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 107214598701110) (lf 1062957274937262148) (lf 7600770206283894702214)) (node (lf 16107577488) (lf 100065222819894) (lf 16107577488) (lf 16107577488)) (node (lf 2023647) (lf 1080980470076669992) (lf 2023647) (lf 2023647)) (node (lf 136905641205973) (lf 116010289201200) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671546503) (lf 1080971123556745246) (lf 1153035864956862502) (lf 10671546503)) (node (lf 172631513251866) (lf 819738698689380376) (lf 172631513251866) (lf 172631513251866)) (node (lf 12986944728738600517712) (lf 123153624596524) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358953151) (lf 801728703729385480) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 123705863905425) (lf 112163272884288) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107668906121) (lf 9371954879332323426328) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 116560447373366) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 6494001588452941152268) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 738678309348737038) (lf 1138821)) (node (lf 30239724216359) (lf 1117002671837872200) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947140) (lf 86865713922078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388489) (lf 116561923375168) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110512261177481) (lf 3375473) (lf 140748629737510) (lf 110512261177481)) (node (lf 11476942986) (lf 86871082631198) (lf 11476942986) (lf 11476942986)) (node (lf 123709085556881) (lf 1116979577328959518) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946257) (lf 1080987070099226720) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114910844690577) (lf 878288798956634136) (lf 1153012775078117412) (lf 114910844690577)) (node (lf 1499191) (lf 1144026465202847820) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 8321876012) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 1044957720103157796) (lf 2039929) (lf 2039929))) (node (node (lf 7969822190145161560200) (lf 13086752812) (lf 8707664940288851722288) (lf 7969822190145161560200)) (node (lf 97926681079912863791333380) (lf 819738699360550936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 927851479636181038) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 6789167505832317108232) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 8707655914397899292686) (lf 2483134469)) (node (lf 31338833174565) (lf 1144026468625399884) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707800064226900869260) (lf 1116979577059917854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960491) (lf 1117015860944044096) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403045515) (lf 3449251) (lf 936845490254381104) (lf 10403045515)) (node (lf 11068532859376786292748) (lf 1080956279210246184) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728659) (lf 92363272077352) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 1117024657305698416) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1243006692703223812) (lf 1080947480969109528) (lf 8781478931584518651940) (lf 1243006692703223812)) (node (lf 9076626847213796245654) (lf 136349106536568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 131948912050220) (lf 1810587) (lf 1810587)) (node (lf 9445854497302812360920) (lf 122608298639410) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319061) (lf 109964249595950) (lf 1062953978012991544) (lf 1319061)) (node (lf 13893181639) (lf 1143997876692058136) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 123153624596526) (lf 7852597349) (lf 7852597349)) (node (lf 3326223) (lf 8560226073697495678984) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 1071944682177413140) (lf 1006706695)) (node (lf 57728186064937) (lf 1080987068958376032) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125297806) (lf 1008893184392560670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68726792429645) (lf 1080980472224153672) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 3441023) (lf 936849888300892216) (lf 1171471)) (node (lf 62125695688749) (lf 14228258862) (lf 62125695688749) (lf 62125695688749)) (node (lf 581655) (lf 1116985074618204200) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 140752454778892) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295408773) (lf 107212987285534) (lf 6789194543922755797030) (lf 14295408773)) (node (lf 12416639129) (lf 756688303235072024) (lf 12416639129) (lf 12416639129)) (node (lf 14832804045) (lf 1144026463994478636) (lf 14832804045) (lf 14832804045)) (node (lf 1711436586065690716) (lf 140753864745076) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 8191210140627843104910) (lf 116561320263734) (lf 8707908145663846449220) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 8265069170114444247064) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1144014369366474806) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 104464343203852) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 882795697656070180) (lf 9740205143286557491204)) (node (lf 128105521160357) (lf 139651063988348) (lf 128105521160357) (lf 128105521160357)) (node (lf 12396716473473078771784) (lf 9371864810638310735902) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826438324271) (lf 1008918475039309900) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 927828394254614662) (lf 13087408192) (lf 1062963872007028816) (lf 927828394254614662)) (node (lf 12282388627) (lf 113259361976384) (lf 12282388627) (lf 12282388627)) (node (lf 2023575) (lf 1008898683830009896) (lf 2023575) (lf 2023575)) (node (lf 1117027414004498644) (lf 101165807853624) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1253401) (lf 1144003926154002462) (lf 7674638261661448142890) (lf 1253401)) (node (lf 17047216310) (lf 927825091356885016) (lf 17047216310) (lf 17047216310)) (node (lf 1585320401457315920) (lf 1144046255204073516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099733975230) (lf 1044923083607834632) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 352291) (lf 14228676672) (lf 352291) (lf 352291)) (node (lf 8560262138234951729288) (lf 1116976278794076184) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500755017) (lf 1008906380411404342) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506479) (lf 855777397084340236) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 801728704132038670) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 116561923375139) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082829) (lf 116558836105246) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789159081) (lf 112158508154944) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 104465014456362) (lf 7379454313395251101828)) (node (lf 128654337392778) (lf 918821195066474526) (lf 128654337392778) (lf 128654337392778)) (node (lf 132505178546321) (lf 819747494782402600) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695761) (lf 1117024663211278448) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674638256168252850316) (lf 89620398587928) (lf 7674611236765148987428) (lf 7674638256168252850316)) (node (lf 105015777091763) (lf 123159530569824) (lf 105015777091763) (lf 105015777091763)) (node (lf 761883) (lf 927841584031383596) (lf 761883) (lf 761883)) (node (lf 13872496543863466164312) (lf 122608298541094) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 253979) (lf 123156241842220) (lf 882809992380973104) (lf 253979)) (node (lf 125907840344261) (lf 8855256894083166552088) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 1008918473160097838) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 1153014972222357512) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 8707908115977032499214) (lf 9463472261)) (node (lf 26940786663433) (lf 1117005970372755534) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 7379517371482252951582) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 131949717749824) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3187075) (lf 1098975076840013872) (lf 13624500363)) (node (lf 26941189316623) (lf 100065222246444) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117540287063797563540) (lf 92367298609192) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347177) (lf 1004392885984198664) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268876947) (lf 1116976278525206552) (lf 1062953976670814244) (lf 10268876947)) (node (lf 35737953558569) (lf 711652306961285144) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 918844280247222316) (lf 1728667) (lf 1728667)) (node (lf 9445854497302006923448) (lf 1044957721445335096) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1810581) (lf 123158389325870) (lf 8707800052675719594040) (lf 1810581)) (node (lf 8486430125394151096454) (lf 8265042148516679974936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 1144046255204073518) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 1153035862943596552) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 1153014973027663892) (lf 10134560903)) (node (lf 101716168335525) (lf 123158389555296) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523156041) (lf 1144001175226941470) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016382146554406048989228) (lf 1080973870054113352) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87420906365067) (lf 89620399390744) (lf 140749837697080) (lf 87420906365067)) (node (lf 62125695672361) (lf 9664692270) (lf 62125695672361) (lf 62125695672361)) (node (lf 1827033) (lf 954873083440201768) (lf 1827033) (lf 1827033)) (node (lf 68727597867123) (lf 116009215361044) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2080563219) (lf 107212987432990) (lf 1153018272770555942) (lf 2080563219)) (node (lf 136901614297241) (lf 7379454317788934766616) (lf 136901614297241) (lf 136901614297241)) (node (lf 778319) (lf 1144027563506122796) (lf 778319) (lf 778319)) (node (lf 1720444884832141406) (lf 7674485120582419595272) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 10805829777) (lf 1080971125167358006) (lf 1153051260938453072) (lf 10805829777)) (node (lf 128106595147913) (lf 1008922874964869144) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 8265060179407863906358) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 1062937482385784844) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152083657170948) (lf 3342691) (lf 1071946882005975076) (lf 9740205152083657170948)) (node (lf 128104984289417) (lf 819738704729260056) (lf 128104984289417) (lf 128104984289417)) (node (lf 132505178595533) (lf 1008922875367522334) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735787) (lf 9372026965513663807564) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88520417992841) (lf 14228258851) (lf 1062977066146562152) (lf 88520417992841)) (node (lf 1466533) (lf 136349106503744) (lf 1466533) (lf 1466533)) (node (lf 8120967257) (lf 1116985074887098408) (lf 8120967257) (lf 8120967257)) (node (lf 8523800691) (lf 114359947386960) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330428896601853558792) (lf 107213658374184) (lf 855785095679115306) (lf 10330428896601853558792)) (node (lf 139650796011678) (lf 1116976278525018136) (lf 139650796011678) (lf 139650796011678)) (node (lf 141302345441441) (lf 100059853537326) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358969585) (lf 6125057697579801018376) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1400995) (lf 131954482479168) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 756691601904173086) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 9372026953419035902006) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244337) (lf 855780695619272716) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597579) (lf 3473729) (lf 140748226936846) (lf 1597579)) (node (lf 127005875298439) (lf 1008918477656555596) (lf 127005875298439) (lf 127005875298439)) (node (lf 130306155323589) (lf 86869740453918) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 1117005965339246656) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 3228021) (lf 1062942981286101034) (lf 1138699)) (node (lf 24741897609229) (lf 1080950781652107294) (lf 24741897609229) (lf 24741897609229)) (node (lf 8855378520966094717072) (lf 927833887449907240) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225344864161882050265136) (lf 1144050659022061688) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3422724115) (lf 89620398735384) (lf 6789194542823244169252) (lf 3422724115)) (node (lf 135802102669479) (lf 139652204986494) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007691) (lf 1116992771199516716) (lf 1007691) (lf 1007691)) (node (lf 13872496542763149099064) (lf 1004403883784994864) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269899) (lf 136350381572140) (lf 8707800048277673082928) (lf 1269899)) (node (lf 117111747289221) (lf 900803493190172696) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 113258019799086) (lf 1892515) (lf 1892515)) (node (lf 3383707) (lf 7674647250169005228040) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 765699907515662356) (lf 10000375941)) (node (lf 57727112241161) (lf 123159530725472) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 8855256897381701435422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 139646433460288) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 936846589766008882) (lf 9887797121270128132100)) (node (lf 61026049810471) (lf 14228258860) (lf 61026049810471) (lf 61026049810471)) (node (lf 729159) (lf 9150404808059149271080) (lf 729159) (lf 729159)) (node (lf 141303419347121) (lf 1004417075240370184) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1253525) (lf 107212585271320) (lf 8560226089090658467876) (lf 1253525)) (node (lf 66524279136297) (lf 7379409281792660979736) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956932425629850) (lf 1080973869248479276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 127558315655272) (lf 1024123) (lf 1024123))) (node (node (lf 10551960965571011592206) (lf 10939760686) (lf 1071971073275052112) (lf 10551960965571011592206)) (node (lf 44535120437257) (lf 7600977376260437671960) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 900819985864589366) (lf 6778560549) (lf 6778560549)) (node (lf 3473689) (lf 720657313635139596) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 140750240251924) (lf 11208417415)) (node (lf 97318121824393) (lf 1117024662070427760) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843434569) (lf 9150485867354883948574) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957302051044) (lf 954876384391053388) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 113810124972175) (lf 13087408172) (lf 130854635700334) (lf 113810124972175)) (node (lf 11216124835161333661736) (lf 927841588460765238) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1728711) (lf 918826691282436136) (lf 1728711) (lf 1728711)) (node (lf 1675407238955417700) (lf 116009483894820) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10268893319) (lf 116559172583454) (lf 140750240399398) (lf 10268893319)) (node (lf 136901614182553) (lf 9150341748868272947224) (lf 136901614182553) (lf 136901614182553)) (node (lf 1827023) (lf 14228095020) (lf 1827023) (lf 1827023)) (node (lf 141304358985975) (lf 738678308946083848) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 123705863954577) (lf 1144021519950659638) (lf 123705863954577) (lf 123705863954577)) (node (lf 119310502109321) (lf 1144030863786229784) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 927841587118587958) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 6789140486433576091660) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325703) (lf 3309929) (lf 792724804620124198) (lf 92919001325703)) (node (lf 8560081976655523119240) (lf 927825095786348568) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912858284177) (lf 1144030864188882974) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735759) (lf 1008922878588747854) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114910844559503) (lf 123158389719136) (lf 1099008062188847212) (lf 114910844559503)) (node (lf 1515685) (lf 1008916277358231624) (lf 1515685) (lf 1515685)) (node (lf 8120901657) (lf 4295344172) (lf 8120901657) (lf 8120901657)) (node (lf 16712130791) (lf 134155385176180) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573028832560971784) (lf 1008898686447255592) (lf 1062953977073467434) (lf 10330573028832560971784)) (node (lf 21475369008) (lf 900803493190025240) (lf 21475369008) (lf 21475369008)) (node (lf 9445746397716005191840) (lf 109955995140142) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304291852528) (lf 8560027915313891016712) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 10773348923201055662114) (lf 13087244352) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15772278987) (lf 7527028273677414498334) (lf 15772278987) (lf 15772278987)) (node (lf 108807456308923179341512744) (lf 918844280247222336) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309875) (lf 855785093665849356) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 548875) (lf 3506487) (lf 8781713105571002810380) (lf 548875)) (node (lf 15369314469) (lf 1008916280780783688) (lf 15369314469) (lf 15369314469)) (node (lf 44535388872717) (lf 756691607138664478) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 109959484866624) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110511187370117) (lf 3162479) (lf 1044926383753330726) (lf 110511187370117)) (node (lf 3154485291) (lf 83572548403224) (lf 3154485291) (lf 3154485291)) (node (lf 132505178579145) (lf 9150666011339979096094) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341966) (lf 1080977168588996686) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 114910844559501) (lf 13087408252) (lf 7674593222366639472676) (lf 114910844559501)) (node (lf 2007205) (lf 1080976070419546188) (lf 2007205) (lf 2007205)) (node (lf 15101272265) (lf 123151745138732) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 1004403882979688484) (lf 17114783927) (lf 17114783927))) (node (node (lf 7969822190145161576596) (lf 4295327779) (lf 8707908131370195288106) (lf 7969822190145161576596)) (node (lf 1630403) (lf 1116976278525034520) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 136347495432238) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 8560036922513145774088) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 8560027918612425900046) (lf 2483101701)) (node (lf 1035927981061849222) (lf 112161125793868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629901) (lf 116558836121630) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976939) (lf 14228095040) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 3375481) (lf 828759099197292592) (lf 10403029131)) (node (lf 59926672416781) (lf 92368640933928) (lf 59926672416781) (lf 59926672416781)) (node (lf 1745107) (lf 92367298592808) (lf 1745107) (lf 1745107)) (node (lf 141303419363565) (lf 1117015861212676192) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1243006692703223812) (lf 116561320017944) (lf 7674674287159932289060) (lf 1243006692703223812)) (node (lf 7010591510958326464662) (lf 1117024658647875696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 113254932676652) (lf 1810643) (lf 1810643)) (node (lf 141303956283577) (lf 1062965522348212272) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269909) (lf 139651063988268) (lf 1153051258790969392) (lf 1269909)) (node (lf 8412670172895966150788) (lf 1080947480969347096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 139652204838958) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 1044939576282251272) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 936836693356052500) (lf 13221798021)) (node (lf 57728185999397) (lf 14228676732) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532684431) (lf 918821190502973470) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930637) (lf 8855365006862502707272) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731940485) (lf 3359103) (lf 140749435043890) (lf 9731940485)) (node (lf 1450033) (lf 139647641436204) (lf 1450033) (lf 1450033)) (node (lf 679959) (lf 116559507357736) (lf 679959) (lf 679959)) (node (lf 9445818464107210014896) (lf 116011228561420) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220741) (lf 89620801224734) (lf 855777398829170726) (lf 1220741)) (node (lf 66524279021593) (lf 9150296712871999160344) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101305045) (lf 1008918473160097836) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347548) (lf 1062977062656868435) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014031999119) (lf 900819991971561526) (lf 140753461821550) (lf 105014031999119)) (node (lf 99135754527523827993837576) (lf 918817895189413912) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443613413) (lf 1080963973643763766) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 792721504743063564) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 801730904363253796) (lf 40133852209157)) (node (lf 97318121808009) (lf 136352529088632) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192777) (lf 8855355976573503766558) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 116561923768396) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927820697673220230) (lf 9664200739) (lf 1098986071956291652) (lf 927820697673220230)) (node (lf 131953274978448) (lf 1144014370574942262) (lf 131953274978448) (lf 131953274978448)) (node (lf 1826967) (lf 1117009267095699496) (lf 1826967) (lf 1826967)) (node (lf 16712114405) (lf 122607358967856) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282224791) (lf 1116982328389730334) (lf 8781695105466144456742) (lf 12282224791)) (node (lf 172631513186330) (lf 83567179038744) (lf 172631513186330) (lf 172631513186330)) (node (lf 12986944728738600517712) (lf 1144037459110920236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358887615) (lf 828750301493657608) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1008894837821472912) (lf 113254932701248) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443769540) (lf 9150666008041444212760) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 1144030865799495734) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 8707610877302113878028) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 747685508603494414) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 109962102538312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344237589254090412032012) (lf 900806791724892190) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 1008918473160097856) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 110512261243017) (lf 3408241) (lf 792727003643379754) (lf 110512261243017)) (node (lf 15704875170) (lf 819742003264143390) (lf 15704875170) (lf 15704875170)) (node (lf 132505178579089) (lf 9372062969021915398174) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946225) (lf 1117015867118256224) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6493974569610265067656) (lf 878294296514854936) (lf 6494019616045590200356) (lf 6493974569610265067656)) (node (lf 31339772796967) (lf 116562058149966) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564270233) (lf 139646432821292) (lf 14564270233) (lf 14564270233)) (node (lf 66528440393833) (lf 1062965521542905892) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269787) (lf 112161125400620) (lf 8560118009296671146032) (lf 1269787)) (node (lf 11953940559313576148996) (lf 7527091320773662916632) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925349) (lf 116561654906926) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 855777396815904776) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 855785093800067086) (lf 4630618117)) (node (lf 22542605918217) (lf 116562058567758) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 86869740470302) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 123153624596544) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3473785) (lf 1044931881311469616) (lf 11476787339)) (node (lf 26941189349415) (lf 92368641425448) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704738771141) (lf 1008898681950552104) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074417) (lf 9372063014101892137072) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 151734014066692) (lf 1080947480969371672) (lf 1153022670682914852) (lf 151734014066692)) (node (lf 9076653869361651826838) (lf 1144050654458658936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 136347495432236) (lf 1827019) (lf 1827019)) (node (lf 9445854497302812360888) (lf 140752455090226) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319053) (lf 112163272884270) (lf 1071961177267748920) (lf 1319053)) (node (lf 13490512007) (lf 7527172385566955733016) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 1144037459110920238) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 8707800026287440527368) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 1098966279941685268) (lf 2617319431)) (node (lf 57727649128457) (lf 1117015863829921888) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125265038) (lf 1080950779504230430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792429613) (lf 116561655332936) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 43432789794827) (lf 3473791) (lf 1044936279357980728) (lf 43432789794827)) (node (lf 35737416622121) (lf 123154966773806) (lf 35737416622121) (lf 35737416622121)) (node (lf 974871) (lf 92367298756648) (lf 974871) (lf 974871)) (node (lf 16846315699) (lf 950349690858405902) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 819744752982736926) (lf 855780697364103206) (lf 1237015)) (node (lf 16711622839) (lf 756688303369289752) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 1008919572671741996) (lf 1810645) (lf 1810645)) (node (lf 14020088513050675347548) (lf 720652915320127496) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140627843072142) (lf 1008906383028650038) (lf 8707908152260916215888) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 8855364980474223640600) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 954873084379725878) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 882793497290637324) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152082650513412) (lf 3539297) (lf 936838893184614436) (lf 9740205152082650513412)) (node (lf 128104447385737) (lf 711652313672171544) (lf 128104447385737) (lf 128104447385737)) (node (lf 12396716473473078755400) (lf 954876381304045598) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438094895) (lf 9371954907919625748556) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 79724190736521) (lf 109964250185800) (lf 1071971071261786192) (lf 79724190736521)) (node (lf 16308953267) (lf 14228258880) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002143725928598) (lf 9371954888128416448552) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 101165807951928) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 1144021518340046878) (lf 8560081977201117233194) (lf 13745439023113)) (node (lf 139650796011678) (lf 116558433452056) (lf 139650796011678) (lf 139650796011678)) (node (lf 141302345474257) (lf 136347764326444) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099197104318) (lf 1062937482117349384) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 417827) (lf 123156241842240) (lf 417827) (lf 417827)) (node (lf 8560262142083443769480) (lf 9372062965723380514840) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500738633) (lf 9371954895824997842998) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522863) (lf 8707628891700623392780) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 828750301896310798) (lf 1597575)) (node (lf 100616656707719) (lf 116561924087884) (lf 100616656707719) (lf 100616656707719)) (node (lf 130305886871749) (lf 1008893184392396830) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835670185) (lf 1144026463994478656) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7379454317793297612932) (lf 3506545) (lf 882798996190953514) (lf 7379454317793297612932)) (node (lf 26941055131685) (lf 927828394321231902) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353681) (lf 92363272060968) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695729) (lf 131955623428208) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7674638256168252850312) (lf 107212584632344) (lf 8707628904894762926116) (lf 7674638256168252850312)) (node (lf 101717107957927) (lf 131955623592048) (lf 101717107957927) (lf 101717107957927)) (node (lf 778267) (lf 116560446799916) (lf 778267) (lf 778267)) (node (lf 13872496543863466164280) (lf 140752454991910) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 221203) (lf 123158389325868) (lf 1044939578966605872) (lf 221203)) (node (lf 112713432342661) (lf 9150404799263056248856) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 112158508154926) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 7674638242969750470664) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 9003056021156922195982) (lf 10000343173)) (node (lf 57727649128487) (lf 113260637421646) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028331806735) (lf 7527091324072197799966) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 1144046255204073536) (lf 16846282987) (lf 16846282987))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 140749300826160) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 9664200748) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002018649834406036) (lf 819747495453573160) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 122608298295304) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220755) (lf 1116999920173121560) (lf 1071961175925571620) (lf 1220755)) (node (lf 35737953558553) (lf 711652307095502872) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 927851479636181036) (lf 2056395) (lf 2056395)) (node (lf 9445854496202495295672) (lf 1062965522885083192) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1810573) (lf 131954482479150) (lf 8781695115361749106744) (lf 1810573)) (node (lf 1646665) (lf 8855337958876459368472) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 136347764326446) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 8707908112678497615880) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 855780696156143636) (lf 11208302727)) (node (lf 92919941079177) (lf 1144037461594194016) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412365) (lf 954873082769113118) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 9372026963314640552008) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113809185431691) (lf 107212585435160) (lf 114361961283664) (lf 113809185431691)) (node (lf 62126769446957) (lf 139647641436206) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777863) (lf 8265042157312772997160) (lf 1777863) (lf 1777863)) (node (lf 68727597867109) (lf 122606285127700) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691241495) (lf 900827138461597726) (lf 855785095410679846) (lf 3691241495)) (node (lf 12416524441) (lf 7527028270378879615000) (lf 12416524441) (lf 12416524441)) (node (lf 1040479) (lf 123159530176556) (lf 1040479) (lf 1040479)) (node (lf 1720444884832075870) (lf 8559928836122088685576) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 15100813471) (lf 1116999922186387510) (lf 1153052360450097232) (lf 15100813471)) (node (lf 128107132035269) (lf 1080980469002928152) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 918834387863830582) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 1098966279404814348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 84122371432583) (lf 3178857) (lf 1098968479770247204) (lf 84122371432583)) (node (lf 128105521160329) (lf 83572547911704) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858316945) (lf 1080980469405581342) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192090831) (lf 1117004866096398412) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 97316511015049) (lf 14228414608) (lf 1071984265401319528) (lf 97316511015049)) (node (lf 1466517) (lf 9664692288) (lf 1466517) (lf 1466517)) (node (lf 6510288921) (lf 9372062974519473537064) (lf 6510288921) (lf 6510288921)) (node (lf 8523800679) (lf 129756533358700) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573011789929414664) (lf 92369916002344) (lf 8560118005998136262698) (lf 10330573011789929414664)) (node (lf 175926222979120) (lf 83571205570584) (lf 175926222979120) (lf 175926222979120)) (node (lf 141302345375905) (lf 1008906378532012078) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358969569) (lf 6493992579054663139336) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1466531) (lf 136350381572160) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 6715371534432717832222) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 1116992771468492854) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162419) (lf 8707655913298387664908) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 6125057700878335901710) (lf 1597587)) (node (lf 819747502366670982) (lf 1008918479804039244) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724033677) (lf 1144001175226777630) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 113258019799104) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739467) (lf 3277173) (lf 1071950180540858410) (lf 1006739467)) (node (lf 59926403964965) (lf 1116979578671136798) (lf 59926403964965) (lf 59926403964965)) (node (lf 8855446076609906933904) (lf 116559507193896) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510795824) (lf 139652204839036) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 107212584779800) (lf 855780697229885476) (lf 10403094675)) (node (lf 105015642841255) (lf 1080987065535823968) (lf 105015642841255) (lf 105015642841255)) (node (lf 614427) (lf 100063880069164) (lf 614427) (lf 614427)) (node (lf 136905775554793) (lf 116011228856368) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10671579283) (lf 136352529055788) (lf 1153035865627951152) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 918817891968090136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 123159530176558) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 7674674271766769500168) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 792721505279934484) (lf 11074117765)) (node (lf 31339370061861) (lf 123159530987616) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929432590) (lf 9150404802561591132190) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 7600977402648716738632) (lf 15772246187) (lf 15772246187))) (node (node (lf 1207006484530044932) (lf 3441021) (lf 1044932980823097394) (lf 1207006484530044932)) (node (lf 61026049810447) (lf 123154966773804) (lf 61026049810447) (lf 61026049810447)) (node (lf 974937) (lf 819747499480105000) (lf 974937) (lf 974937)) (node (lf 141303419314385) (lf 1044957718224109576) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295441557) (lf 1144021517937393688) (lf 8781587017975575740452) (lf 14295441557)) (node (lf 66524279136281) (lf 7526983234382605828120) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 1117002666804314156) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 129757338910828) (lf 1040507) (lf 1040507))) (node (node (lf 1288081172555055126) (lf 13087244334) (lf 140751448555600) (lf 1288081172555055126)) (node (lf 57729259970569) (lf 954875281389748248) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 918834384642506806) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 6493920523659648335884) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 8707800032884510294036) (lf 13356032135)) (node (lf 128104984289447) (lf 131954482577520) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192783) (lf 900806795214782494) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302051020) (lf 8855365009061525962828) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 113810124955787) (lf 9664053283) (lf 17181425824) (lf 113810124955787)) (node (lf 132503030800529) (lf 116560447537206) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023635) (lf 8265069178910537269288) (lf 2023635) (lf 2023635)) (node (lf 1675407239156768868) (lf 122606553661476) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 12282175639) (lf 116561320067102) (lf 7674728331454972461094) (lf 12282175639)) (node (lf 1116994424628641944) (lf 756688308603781144) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 2089183) (lf 139652204838956) (lf 2089183) (lf 2089183)) (node (lf 141304358985967) (lf 747685508200841224) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10805780625) (lf 109962102112320) (lf 10805780625) (lf 10805780625)) (node (lf 128106595131529) (lf 8855446045267516456984) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 1008922876978135094) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 855774098549407756) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110511187370119) (lf 3342697) (lf 801732003874881574) (lf 110511187370119)) (node (lf 8560118005452542083208) (lf 116558434271256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 132506252353743) (lf 8855446048566051340318) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 1080980472626806862) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97316510998665) (lf 131952335257712) (lf 140753327358060) (lf 97316510998665)) (node (lf 1515669) (lf 109960827469896) (lf 1515669) (lf 1515669)) (node (lf 15101272277) (lf 109955994992684) (lf 15101272277) (lf 15101272277)) (node (lf 16712130743) (lf 17181597856) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462601) (lf 1008913530189774888) (lf 140750240432170) (lf 101715094462601)) (node (lf 175926222979120) (lf 918817891967942680) (lf 175926222979120) (lf 175926222979120)) (node (lf 9445746397716005126304) (lf 112155286831150) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304291852512) (lf 8781388844198808289288) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 88255274378863047984037892) (lf 139651063988288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197963) (lf 954855490582806558) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 116561654906944) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326259) (lf 8560117989505461846028) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p33211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9647d687130b5a226436d420f800610947c883f11f2e07c4107426d8c5e1972107c2b305623ec47aa85e300b6089a001c2fd084a0fc49078f851f2207b405082291f3e000c17a8f9d061e08443ee878b0ff210947c881ed060a3d6c08e82eb0d9648f2001c58701420fc4212920f1f0a3e440f6822904da0bd41828f9d1eb6083c08e80030f0d09b67c28f9f061e48e2107c42507e2483c7c28f9103da108c05082290b0a161c2ec828b1f5a1f8c3f2826d0f161e3c7cf87dd0ff60c3c219820e8b3f167c340478785d648d410745cb8f0e0022212c0a1045207c417e8f9f060a0c1c17a8f5b1f663e7408e86cb03de172c7c2924d061e0bac3fc878b0fba10922e5c3f1084602840f88259051a0a3c05480af0c6a18ec08991df0d922b02212c211041e176c028922688470fc47cb81f10b960fc47cb81f11d723af41828f5b084600ac0198f511f5610947d7829b11391096212925888470fc47cb81f11d723af42118faf054e0a6c7a8889d9f220a4e05481b7035202d4149863d0a79220644e88a51101108e1828f5b08463d4418382f505fa3ecc7ce8f9f24b2100c2128fab0b72496e3c887f6a4b33ae475e92589137226c45b8878a4b306dc0d492578c6619823fbc3830b720e42211c3f11f2e0a643fb8f90882f108c20b853c8fef18d40f8828e852b1e243fb82ea81430fc47cb81f10142495c104800d007e3d4414c82a7052a3e4292bc0a107e23e5c0f885cb8b1e172c7d782a705363d447c880a905251f0645a87f68f3705ec3cd87c0a4ab1b7409792538f262282925c7fb114a1f921d3c385074d48fe02f84ee913f20ac3dac889113d02861838fb307e23e5c0f88eb9060a0bf47cf80a1007e082491485c51f5a09343898c9f0f6a3292050c2fd1f3e0bd47ce83051eb60c1c7d98f51005648a47d583830b721e441c884030142102c7d785cb0c6a1982050cf5124520c147ad802b05ea3e7408e81f11f22492c92a85cb0412002c91f80a1060a3d6c17a8f9d023a0c1c7d986cb03de0bf47cf81f10fc21fdc14582eb0c5a0c3c7d88f850bc6088a3c8c11d0d9607bc412882b0f121e443fb87b3113e494c17552559f563d447d7842d08163402929c6db24a30cfc096524f80b6088a3f9c8b70fe549361f88f9703e20adc15a9226a48b087c11080132489492e7c883f11f2e483c158924b00b63d52925cf9107e23e5c0f8920f0566088c2f18fb0910b1e5c44247db916a1f6a43ac58b0f2e21d2924c6890d021d9c7da46338c6218cc29e5241a41e0c7c7d247f18fb622d43f847098b4e008410e85a700421c240b4832e852b0a547d743f1860a3d6c17e8f9f03e20fc412992291f5649247d292410412002c111821f0bc20c3418f8fad1f3a16bc08e83071f661c4c3659243a4860baa920c3051eb6173c7d983f104a648a42e282fd1f3e3eb438985a90b1a491c7c892491f5600cc1c181f10442088c025805b1eaa028c7d2831f1f3a047436580090db649043c3524784a607c4923524984a607c40f68f91248f491c104858f051d491e005800d044649162cb8290a4871b6c3fb9241916a226291fc7890f5e04ba1f8c3f1247b0c1c7d948098fee22d4404523b870a011c2e883a287e30fc47c247b58a0612e23c9c7930f690fc61f8923985ea3e7291bc8b50fc10fc60f583051eb60bf47cf811d0d960c3c17587f70f12209444c83f124523eac1c185b900661b6c1c7870d0e260edc7d68fb50d8218821f8c2fd1f3e0c3c0f586cb060a3d6c08e82eb0ff21e2c3ee87f70f1221dc11482691f5a16b438985d907e217ec0288f6b0d123d5407d82e4a46b1f74919c8b70ff148c60f7823b061e0fc4219c00505d510b62198529085948be1fd842e8f5321843d4522d8a0248ae2a784b690532294414522983e2011c2e882088fa722943e9463f8b6e00c410140b58c7e02d414948738f1e21cc2c552279eaa3ec405786868cc7151c27f857a8cbf197c2c78662a44b07b402882bb042503ae46487c281d303a400980ea96a30d0c19c834516a1488e19e83471719488602785d90425487e65285f51a7d487626a84d32437067405a853ca433135426980ad016214f27d4c0af052b18d414a4f539f1e3d4c15f8fa8a42f1c6c90ac37f241322ac456881a8ae7156c2ba85730ed614dc2244c5ba4122fec62e85f318b5484e4579211912a20da907cf851f2e0abc7c8520d8ab6141c249857aa41703641ed5209a41230142f88c02a41317d42fb8c868c471afc310c6230b1a1882903c55b094e13fc2775205846e08ac7be52038ab614243bd857ca403156c23983f708950f6e0cc81c8879b0f6c1e684ee9d8f3b1c76484eea3ff068401043f18bb208521f5c3f109ae0faa31cc6390c6e14f28fec50f031147ee0cd819d0041180e287818a8c03180c2c18600a3f322f443251f787fe11428fac1f103e609fa3aec55f09de1d7429e484d8cce234421c87998f322132264c4cf09921d528f9c55b090a15242bc46878c760a52342c6870b2e1a128f8c17b23df1f0c46487b8a3db15640ca873f038247ae3aa818d8f9621b44684183831a136c0c1485381660a4a237c3bd071a11bc41388b710a547a62ea862d0ce5479e2e08618a3cb13f419f8718a3c706640e551e182ae06fa8efcfb11f5e1a3c7cb51dd89ee15928edc0a7015614f20ffc1e903fd) (ReplayFast.packedGroup 6 0x4a9492692cd8a221cc427692cb827a061a964c73b24b14b1e2a4848b0af14b160cf8020a56f1cec95b91e09ea3205c40f88c910da1f0c4358f50a5871d5c159837ca4e349c492447cd90461f32960c549091a15ea402c8ad10094afe43392a9915a1eea3e5c09b1952155c92692a924b2231c46888c910da218c3e5928f0a2a478295ec54b21b14aee04d8ca925731cfc94992b7831a496295ac1d515494ace09c8020a563026c654924d0e76150c92c925f251d4abe45181bea55b22f445d874c8bcf156c2f352ab902e207c464886d0f8621ac0df85150ad14aa604d8ca90aae4934290851323c249cc94752a791922004188484d86de437a2f3c54b0af62a94229877b1946026c6548557090248342468c9d1932326c2f383ab07ea2132416c82d118d4a9664b8333013632a439f92a5069e3252952c09b19524a8e92092588137026c64b52a18cfa112294dc15325354a7e2a981950ace49c643188c902a249c294ec46508c2328c3088c98a4e749cc3e1529b89ee154c0ca9285037d4a663a187410b4d4a5e25587410da1498e3e5926306f9467e06e844a8d33129c2a684b681371a6404d8ca70eee32842a18aa5249a4a3c0ea81df10c62fcc5a6916591920544877c7c323bd436625384b68d33026c3bb8ca10eea2a9437d924d22ca329c2a18ca321b2467c2c785970e7a4a3c432886b117a21b445d881f0e9a0df432386990d2e1a3c64d90f721de122430e528f8aa615a464f84f109ee129c2a7928ea33f467c65352958192154423b83f70855467e2a98ca30abe25c439e919f192a4a4446487c325262fcc905821f19260b8c14782d12166423c15e907ca527055c8ef52918a86154c40b886311720df42b586990e99467e651897106d22fcc64982e3051e065416890b3211e0df415f881f1d76070286ccca3194e157c3b987390e86150c2a990dd21b20df440c881f117a21b445d886b0e9a1a342b550d98d1e1a4c86d90d90b7e19728b2c09b0eea1d9c6518c9305c60b4485447e382ce4a0a356c4a70965026e55286fb249a4a1c39883330d5a026c6508ca70aa6328c2a18c930fc60b440ef837f169a207c27b886d10d615a27c8c86d10d51f8e65187e31925026e9438aa503c6026a356c6fb249a4a1c396855f25221dac2ee86650eda1cc4552897112e61844305867d0d5a1abc64c8f911926327425586d1062a088465391651942078c2c05165875613cc22d85550a8615a48b2919f10c60ad44648845087d4a46653855f154a4a1c295928b1942150c2a98533249a1bec398833306f6207c436886b0ad213dc64f928f969a4a3609f84b6a517078c2be5289a4ce15a2943c503193d4a168f78178a50707548f1528197e649fe0a891de8137157c2be8547193d026604c800b013549f63058f90a46b48d41bf527b85a20dfa93cc6750cf2169a93bc511030d49d633487569f4b155c7d252739192218a938c7c3037d3e962b4886311921f0c4638fa4a4df01dc04091faa4db14447c252398aae48e2905c165241549ae0d080d5039149a60f18aa4a4cf0dec932c86b24c721b440f52618a1a184439a525f90c6497646488c6a4b3155c37c8754a49b1ba464f524989ee15a2921c7552483231c464923d902e0dea91cc5430fe63ecc45d84bf117a21942b4413b8df23eca099c13b0266008291ac2d11925489e1d683eea41f3e5c3a551f9917a22ea8efc559032a06fa419c8bd10653ece2ab873b0fe61d547d8c8bb1f5722f44654fa5837e133c3aa4f9f82b6061a7cec74b0ad23e5e8fc88ba9f231bec2af86050b4e1d0c33a876a9f0b057c0c34f5b917a22ec7aac73d0e953d462b484c1037d3af60ef8aa49d7721b43e54eb990d621b445848a386f622763e1882d9192205a3fdc15f0e0e0caa3fcc33921911fce39d874a8fc70b8c16890b68fc3156c33147d18df61ba428187308f3b14042a784b48f2f15341c984b48f1f0d1427e817a8bcf1dec3bb8ca3194e32a4333873b0ead17962f385e509dd1e2e383876c800f07cc2f380068f13168c2cb805704451e1e458886d0f7d1cde2df861a879b170c1e6861e8e5f1fcc3e846318d820b8a1d7c631075d18b631a828e84bf1ae42df85e104be186a190c15b06420daa312c62d057e028c14545d78bc2097c927457389ae13642b9458581460aec14544278f6622243ea44258a1a185c39944238706102c1c8441b90c220b21f8c7db0f9d080e0f48202875f106c213853c871f106429e4295875e0082107c383071d028628084ee800f017c1124003884a0fc4001820f061a490414a8f9c8007000c2128f91000e18b47d885e30c563ebc31280a104b23eb412a8f9f08460c1c7d987131f4a49246848d0b0d4e10ca2c1c7971145001e00385870b06028400182591f5a09547cf84251f2207b417a8305060e3e747ad8fb3023a1c4c2c2820f061a490a2c2c0a1000609547cf82591f5a0c1c7d98713060a001c2ea8fb10bae108c75d8fa51a1610cc3b38cfd1a1e1d647b588c70f3a218c2c2873309e215d42b68d068b0b136427686ff031233ec19b8b6288671cbc26c8736800f0bd47ce8007041e0c3414ac4251f2207b418283071eb63ecc08e86cb052a10ca003c2f51f3a028400182591f5a10947c881ed08460c1c7d986cb0b5a10cc3c487e110e20a2c003858a8867028400182551f3e)) (q (ReplayFast.packedGroup 6 0x230c421c86d108549262ad92c6906720cc41f48378df60d6c3dfc7310e6a1b8493e47bd9a4612ce2a9924910d6219c43688ad11621eec97d43c7894e01a427e8347264e133c265817b0f7a1efc44a886d106e22c41e3871d07161b4c259532f81aa036401052fb89fa0d1c03485f725f54cb62a98568a6571254045818509d60fba45dc4f511754ca639e8f9ca48705449215327894e13f41a385f7264e1c6c26688af1162225443688370f7e0f1c0ba838b024a12d2993c4fd068e01a42fb817b0f0e1c6a45dc8bb0e954c961a68bf2a64748a418553218ab205440df51f180d247c298fd2a902f54c7609290d88f8713043e1531b905a0de298cc81706f94c5e4568834a62b1eec456881b06f54c4e25f8ca4a5f74bec0bd531182b607640458184a56f155c95b530f88aa351a95bc73f256d4c3638d88a7118f23242ab88c70ea94c2e19a92d89f571cfc92c480f9f56203a7d2cfa5098212fc4b853098dfe0d5439a530786b610ca982c66b19f94c0e2af867d0ed61dbc383836aa33f15841d6847d233d4c0619e92ff8de61c6a3c5c56106d21e2a97ec5610cfa03743b584e925a120c64228830a56b156495a47c38ab20dfc40b881b119222b43e188ab037e4bee267871aa5f317cc2fb8d3ca5ef0eac1e452f5875a349a979c6a311564bc64568890a5df0cd4976c2d906fd4b5637d8730a53b1bc41a1855902a213f496a929ca4e31564938468783ea1a1a975c15102f14ba605c8112a3c315648f052e781a233f2950c3ad25413e2627581849eff3ee47bf82311f1121164648844a5cb01a47d1417d85b22b020bac17d098205d2971c72d252e49f2970d2a910354b7e26084bf06254b762538796a5b74b2c43752d9859e0dda449c89511254b5e26d84ed0e611fbe41187eea5ab232440b88a70f720dfc38d824f02f54b2e410837ea55f08341895269919e1fae44a87eaa4871cf43788970a3d7156495747fb869a1fea45dc71906530ca445d4ca7a3f220624b8c55723d5026e04d926912e132962ab9242994304dc0a38020993f05349594c9789d613a4195409b8136329465084f50aa625c464b81b1035a329c2a1856910ca21ac45e886d1176207c7aa86d3193e129c25b850525a92a96253854f154949d62a985430e7649d294ec7c3118e06fc2908754865322f44544327864e13b419451eba3d606fa5f9c13f02be2d36282818692e3026c6528c9712e22fcc9658b4d25030d14654c1511146477a4b8d2810ab6325c4b8809b194a059c8f183691952155c94e88c71192205c96792d5969a4b4e1a2837aa59f142c95d528181363294650855309ea329c2a1856910c623243e188c725962d34940929d92e2059c94e52cba596141464f529d8ac24a748f152cb92e24aee0af834d25954ade3789242a56b06fc958c89d06fd4a96416837ca53b25c404d8ca506d232a4378928f8e7e1d52301c08b0c054a368fd81b8a513032408c526f810201dc0104fb38de23eca7cec55309ea150c7ce522d894e48b2926c50f030d0c461888365246b200c915c8bd101d20064648800994749bc0c148579192215c2684c9d8e021c142d3497192e249a49444c9991464a4a64ac4a72455324e2538aa5827e141425b49738ab61244283857892e3325404d8ca5192e0ce44b88c9306be1fe486a89730a962a943bc836e954b026c6528ca3154a483464c86210be2433a4b9cc950136329464b8339192625ca349c6930e35324e04d8c931942156c285854b192a325c2bd924d1946327465283390de648d438c84f91932124c55252358136329419c88ab115a206c91a524d892e2a92649cc95192e25c45f981570ab2026c652833909ea4aac1bd4971992a026c6528c970672324c64a809b194a325c19c897112e70d7c7778b4d09fa49346504821904620824b8c97112e64a24285928d15494a269448ca0a51b15840ad83db0332482c06a928ca513026c65284f50aa6325464b8339249b329c2a19288993b1b4c9264c9b919e212e44a884a99272a942a5809b194a3254379920d1932324c3f08c9e9927026c65284f908a6125c240848d1946327464d85f10aaa0eac1fa871b114e232442284390cd6324a946c133030e06140408021095a0bcc09152878ab24ada93ac75524be15a2877c4970afd3af627c85e78be21c6a04dc09b194249a404d8ca10a12179c95d45658aae49d2223c4f308ce159204dc09b195243bc5f98447169a13dc653873b0a8606547d244479d7a111a926cc9f094e4a32877d2b5088f4a1c22347cb919243ba223c44717e64ac45a6815109ee4aec04d8ca90f96325437f8563254a155c9268733194e1e0439d85430d7e1844360928f1932218c43388c9115a1f0c463883503861d5406684cb154a17ac08a81170192018c64d929d07914b0e8ed8020a563111c5f987cb192a4a9409e926c888f4a1c04d8ca90ac24ac40b3873f19260f6c37f8c97254a155c92689710e66111c3028ca7249e150c196928f05d2218c43588c910da2034463881f25860d8a223cc93192e32a465182e30cd20b4477290b309de111c34252b1992a4ac465352bba54a49349678ca10ab614242a587310afa1bfc0eb8c9525762fca967d2cf192d4b46241844ea59f4a9492692cf17e61f2c96852cfa56a493495290d5259e2d3419b92d1992a1bfc9438730a59f) (ReplayFast.packedGroup 6 0x3ac34482df075242b408b8d2305ba033403287f5037a06440c9878ca65705840915303819a10ea974c359078d4b461e3929f06b243321dcc3b910ad4abe2e183a2881f4b4438a43a985be219441f8863108a140430a934925ba0fbc1f58d271a4a0ea41c583f50876103c06692e8a557217c95592af07161b4c25d48b7892a120c435cd23116e349a067c4fd02a2150c9968867255205e40128d2910d6217c43180eb0a9e129c2ac898b130e1bcc8f2871b0da64cf425d85010716348c9558065077234b442b84830a36129469381bd025e033c97ec5cb0f5d4a7e0f18d2b03aa30345b38d310a864a7a973ceb90ad94b4626583c2a55f17c438e52aba62e217c2f883c309961c6a950c4fd0ad94a2e1fa8438a4fb211421c52458c8210ba921c6670871488e39d8564840f081c10283a6817f1ea405f48b787564b9c45b522186764d0a902c037007612d27a8c1691193016427748bd8a8e15e245dc16300411efe3ba87be916f15549a5446f870611ba45ac1d5269d20de2888836915b150c45d48aba5fa4c0a452c553255522562a98f509117143c9954889832a490a443c6f9255d21fe3ba927c88f711ec950417d85a605f2438c55d25a121b62ad928a90c307d4922462d83ea18b22c2c1eb0b09108e2da842290470d0c9114235846a481231fc23d244107a60f4863e838315640e0456d8aa615b2175c1ef05d5084e0f58212842307ac108428b83da0a2a1c6c38307190e461c1839083fb07a40fe443b8aaa10ea2b5c5530ad51d562ab8754837b15640de41c38ab2070a3abc5570ead1d6e2ab875a88831554220443f8aaa10fa21cc555087110f62aa843c840307a410041fb83d207ea409c82310251e564368794907321b441c478d914a1e32413c8b7104d1ec645b87b09083225442044d1915a134242fc8ad1155216645e8858907f22f441f47e7917a1f9a291c8c90a452036464880c8fd323243f44815902a222a42ec81510fd20be40a882e8f4721843d1480b9112202a3d9c8890f65162e45a858a8b9722d42e5485b916a221a2c5c8710b15148e42e852290b3217c29144d190b213423cac85b09a100263ca80088f1b1e3400453278de24c4639f819512e14c262ec821583d60852223c553088d06fe2ac81be8acf154c2b352cf8332074c0ad81ca8eb3155c3ac51e58de64792960c55b258149b62889308a49f143c988520b83c24b3a8fbc35524d91e76253879c8fef00cc3fb462583da18927d4c1f3249d3dee2b0920a87b715841ed485383ea3ea2368c55d23ed0e7e1c2839e874b0e141d244ab89561b42256c1f510a5048e2568122841307c4104422583e60892113c1f3044d0a360fa828c8aff156c2bf457d8ab615f22bdc55b0af515e62ad8578844707cc111422183e6088210fc1f3043d12ee25384ba896b129c25a44b9894e12e2200c38908010e861c283a087470e141d1444b8aba112a2c0c55b0b010ed61c383b4851f07d4147429183ea0a42226c55d089911262ae8448889f157422744518aba11423b9c55f0ee51dae2af876a8edf157c3b7400380063dea178c1f705e1073e2b081cea3c715848f141c98ac207220e5c561039507362b081cc8edb157c3b647718abe1dc294bc507264d47ce38092968baf07cc2eb40b583ea02d2877c50723e520c60ef80c7018215a6010813302b206121e3c3c70ad1198e2a5855b03c643ba1e3c3c7156e156c0f184970cc634a21e3c3c7156e152c2ad928b09fe34a21e3cab716ce026c0f1854b241a348c03488310c4234bc69685f31eda0f1c26b857121d6118c22e8d251a4e480494a80db0076025a1e3d20d1a46026c69685f316ce0f1c69448318a96156c28488310ef64a2c55b483196ce026c6968831156d4bc601d842a906314242a5855b03c64a2c97885570ab615ec22992c1241a12046928d231a4e13ec03485f510614d6e28686110e654d6609281b88ad34d5c2b441d18ac20742941c56125054d5e69484b78a06153c253814b096d4d5632f864721a14a7e27b929ea6a7069429e535182a2054c60687e31a214d3e2b0920b018203bc010816107b54d362a880c9037121ae4c4898d024a052409c8179029e0544606856103aa482c435534b837a147c21d5349875a11f41f753478cbe4d1632390fe896f1ba425b534382a6477627b855302f64afc8ee534187ee10ba99cc6110e5921ae93580208f7b4a3c69945699a562d9c04d8d2f0ad234c42a1886b0f794bd66948f39894e4cf2435c7971a52129c2a7814b060212da3f1c55f06d21f8a3ddc035012115a604d8b671a5e34ac2b487971a4634c42a184b28f2f1404694456996ce34bc69593391e7234c43c285431a52129c2a7933d094e026c1a384f70aa615a4435886710da22b445887bb0e321c7426785eb02f205ec092806304921e5c25a8ab71a4a48a424a912707de115c97a4f399a5e3ce4698533f8a861cec37888ba9e73026c1a38f390a8613dc2a9856910d6219c43688ad11621eec694854f267a1c6438e84cf02f205ec0928249096a48a4897533d8a9e1b4c0a584b6a677054c189533981362d9c6978d230bee34a42a783c6a66f153c063814903714cd60608020a66715741d684eea66348ac3e2483187560fd433383c9106210e2935c56124d54c9e2ad8549090a15ea978c7771a6520d69788834a58f))) (q (q (ReplayFast.packedGroup 6 0x47ec01080c503714e2e7c8932ca70b0d5c0c1478da67a019469485051312263409f854f156e4e140c18187240a1e349c4c15d01294e1e78084ee8f1b04fc28280770f194e062a79380956f34a4032813f270a4dcc55b53859a5201949c1c54f0a0a04fc9c0c30121b14dfe22984e907dd4df61d68448a6f701f49bcc15d0309103e2a68699096a1b4c1c5840ea6ef217c98b840ea6eb230c7c8856aa6e7077c0458182a6c7123c9b1537180820e829b7c4ed030d4db629c842ea6d70eac94553698a22184c1ae8734a6cf1544064929507ee4d961d285c9085d4d8e064842ea6c317dc980535f8eea1bec39a535d90ee17ea3dfc6fb0f7d4d5e0448182a6ab056c9358f7b02654d4637d876aa69f135c2758188a697183c2d353498ba20e9a9a2c84b10d14d0e0ad818aa63b04f498e533d80ca077c55b456982ba15a298ec35b03054c1602b827aa6070e2c36986ac83970da40e54419894e14f425a81b9008210648ee52ff9096233c3ac52f580820e8a2abc55702a61be43ca88d10eb5326e21c8c9b0eb5038607083daa5d3029406552d18922152c283857aa5674c5c1e252a18cce1a1487d529f86964352699c1670e0e0da419543cb89f61b4c25d838b079634cc1e2528f8e0e0da43b9528d90961f22381c50102964b72255c4cf0e310bbe38182ef095549f62908754a3bb476c06548bd89fe22f21fec3fd0cee112286bc6770b4d3bd639d8ed38de21d6a176c0370125058e0b182ec9a230314688478796ce1e1c8f2406580ca2ada699c4cd0e2605ea698c0350196004c0494d2f8e7e34b637887549a571b4c98e4d27867e4bfa692c3ad0895348e06280209a230fec2154b6782a60cfc0bd48bb8de249d21e3c3ab087509b6284877b0b01064e0b488ba80cb09b40328453078e064a3cbcebb03850f1e0f1826c872b14243bd857884db019469583951a4a118469183c7011a09b430a84571a4e1e5c9a44395878e09b4695806508a626244c683951a46116c6938b67181b0b7c064811900f2020c6884b6780ca34ac1ca8d2308b6349c1368b6708a60fdc27b81d50aa20324606842f02a219046988543265a218c43280eb23f234b4225844d09ae19f497a8d330e761d1a696c0cd037a14843a64395878e09b40328453011a18541f583931a5109b6695806508a634b4233846508be348c6928d27075a0fdc224855101924a54217839504d934461fb855101924a548fd842f022a06e432c80d725660e924c5c55101924a3245bc08d116d261e92f932c916f143430b9348911b3dec07980c1018e22da419c43f19361d5a08fd30307b5033e7bd854f23b9019603280cf023e125c69684931a4634bc2f884811a4e0eac2468d2507ea34c432393050d3710e434d87f58f32225a0c8c3c31066103208fc065019e120469384971a5a12346928493253e0f1c5b38989131a34c432f8647130e412c446814f02a605446888c0d06a649ac0c881710fea01e404180f90042047c0e4488d9a5a34c432385451a460eac27d83f513161ddc4468d3302ee199c93e87b8931734b49a28d30911b0eac1fa87771a66199c21c8847108a20fc446840d077e1a6a4c3d29f019e019424b848d078e2d9c4c4898d024a4ba40c881730fea01e404187bd82021c462a5928c819f4a7c5b38d2b13164a84431884524ba033c0a784cd099e054c0a88d11181a1c4469983690e0e073c0e580cd01ba14ec6938ef50ee51c462a9928e819f2d9c4c58d2b09ee019495088672552033c0bc817710c64a7c3868d2b0aa634a40a58ed320a21e1435f84952092348c38883b8819f262c032929f078e2d9c4c4898d019e018c03c8083011a03e486b8d2b09ee4a844338125255205ec19f8d11131226344c38d28819f2d9c695898b2542218c92e8553019e133c9a887bc819f0494032929f13122634694854f019e30347bd819923bb4cdc0dc80f3018222de1ed886b82c20082067cb671a5601944c592a110c62114075886b019e2d9c695806513164a84431884501d64a7c8ee88b70fe94776032929f078e2d9c0b9819121aa125416f86bf1a46433c14183bf2476432a067cd2b00ca2d9c4c592a110c603ac422886b1a4a150419991dd1a620ccc4c58d2b00ca0f1c5b3834b019e3442962c6f121e71cec3aa50d7829e0544606926b258a072277ac665087d21ae244847710d533f626d83da93174d5c69747f59a4a34c4696865f0c8e3dba0c8cd251a5a4d54698406580ca4a7c0c840659a522d9c032929f078e26244c6812502e63dac03c8083011a1fd419f8d11130f153c8fd878d0372136c060802105db0bb409147f5878e4a7c5b3806502e604947b5808d010601e46948989131a34bc281878d8a9e47ec25a90d9269a1cbe2e683a28bdf0fdc22443a9819a0b761d5843e84ef152c2bd4065a53e01940c9c7e11a51019694f819100ca4b44697929f078e08a48668f6b04ee09ac138808d21d641bc8568d230bde00c42f881ff0e5e0b72032d29f00ca0646694814b208d0196694806325a22d9c69584f7253e0f1c092816f219a01946068ef51a5e34ac2a98d310a86159c87988630f0a211416f83a9215a045c69180cd01ba349c67e83ab10ae10fc37982b71a22435c18c908480cb34a4968802516ce05bc09280631a5613dc94f83c70452262c4c38d310a86159c87988630f0a) (ReplayFast.packedGroup 6 0x14947958eb51d82008c7a282fd05fe0bcc1808f111db63cbc7a686cb023a16ec1ba830d06320bac78b87c1045e1f3c1004ef18bc20c641104eb58ab615840c0810903cd1496766806f05fa0c047888f4d005a0a8c292406f9d8650ac037452f8abe156c3bf86130f01109e2e284268a4b16eca21442784de00e410441fd84c65102037cec91e8a01bc2af855b1e421dfc213830706121c8c7848f3d005a0a8ca1781fc884f157429784e50abe156c29284d50efe1e0439986bf0d6a1aac79d842f1e7e3d041538409086e35120fdc02b1e420be418387231e5a3c14784811d0546049c21381fa80df14bc292806f1e8a5124a23944b085e0c1c79d8f3f1e120aa42048aba80df3d14084855f0ab63bc4037878128960b7c36083071e0e026a037c10d0212157c2ad806f0d821e02037c02d03f23cec7998eb71e7a3ad402683c103f601bc3d187d69e0f3ad47834ef1a88e512c1838f3f05523c22761cec30a6213942af855b0a4a13540dc830505fe0c2476f8ef11e021dfc3c0944b0e663b9c30982a3047e026aa25c4e50abe156c26a877f0f021b0439954498abe156c3628780a88f157c2ad86bd0f0151167908f3304963adaa21c09f017702ec10154418bc2015c112543f85ea0caaa1ec6671b3950ee2f182209e1b016c10f4ebf886e47a275aceb504a209147864eb59d7e091c75a543980ae088aa1bc057043d50d602b94338bc2088a9ffc04d00dd0fc61f893fea86313cc6ff542f813e02ee05d87d68f531dfc7a240bb8f5202eaa16c371065550ae2af856106e108560278214a7ff014416093fea853015c01053ff8bb6084a9f2c34f0dd24ffa669c40519a544ce2fe8f3590ba1f7a78ec5e31f5107ee01681fa9e0b3c1479a8f1d04863c1a7d3c50b0af93c9628887349e0b3e9c79282471e093e9e11f824d1e193de67bc8247048a3e9a7bcd13304a23de20ffc5d50b624f9401681fe8fe30f6491d42db80a2176415a82db0fe2084aa13c06f105e1e92a12c50b03ca4b02a11c66f0ead397e1d5845b0875391e50d8a170041390e7238e4308b6397a71fc46508be119c71f4e4788ae118472354218cf60ec4224541f8a9a0fdc23a8659073610a2a0ec3df0b8600ec1d253ff8a22051434c93ff0971506e0f092d08c1b022c44581850c1a13ac1d383e8a83313cc22d8566a7e713cc9f9541789e615b2939c73f0ac912f625e84cd0ace49cc0df541589f217c49bb5413919e23444258f91087212f42b354118a0a02040a181848ad304fc2a78505096a43642e6933703724d3406083a3011615a40c2540f89e6119c9d9460f8c1e1cca9ffc6ff02be1ccc0c492f98076170c1ef83a29f0708348ab4f77827e12d27bacf77048608dc1278f749eef3ddc12482311f053dde9ff8f76a43f026c97c921f1ad1503601b8096a81713d423293bc9f7f29442f88a0683fb16c410181fd006200b41218fbea81311cc2bc5407850e451a9fec28727f9450e8928fe3054e450aa02c287214518ee05a863b095a14f275cceb90e35500e31d828ea8030a7c82553ff847a440a9fec2c9221d4f162a384ff0af92e6e3a98b9b27894fee2a08566a7f31cf445653f78a8211942b3427d83e607c413e53f58a9e1ab2973c65321fd34ae42f92a91a55179e27a846725ce179a9f9c5430acd4cbe27e81789a5713f48f28d2b02f14b7624a861507dd47fe28092dc807b00f402084b482c30584997816582c2073c0e6816523fd327664e8770a7e3153c8f181610332136c0b281cd037212d4052804100414fbe0ce819b27db020c03c8020a7d7029407344a5894a04ba9f4c4f7265922d606388b4a7cf023408b53e58bfa21743ec53e38e7e4eca9f0c4db09d60fb206dc3b301b6112a9efc2a522254f1e04693c6a7bb4cc41b25335818e4cd2995c4950231067e0cf932aa7b71c64194875082c305848f153d98bfa4f5e03787a310f94f4e1fa843c90d70594435524388c60fd41d592429d0315249e94da79d0219ac6d348b191621c6a9eac50709260fba9dac5492769160628384930b014f4e246857ea7a3191c39e874ca79f141c2488580a7534ea40de53cd81da120407153cb850e45fa9e4c6530e994f1e30a849507d50f8627a83e0a50b05449429320a78b1be45cb53c38a264cb292fd25f0acd0f8627e8bd487a30f841e884ee9d1f2f6427b8e8ea7674ecc2b343758ac2157c1ba53c182a605e29dfc5451cc94ef638c8eb99d72159a5cdc6f10de62e6a9ddc4fd10be4aa438d84cf02f14ee60068290a76f11fc2bf486d8a9621b29dac48b0afd1e76283857c8733055c452837a82930e640a4879ca767231c43153b18a1a18441f353af8bc2089a9d6d1f90f894eae0068092801320bc00453a9a51a10fa9d3c73f0ea94e960548290a74711d422647bb80ae1eea9d0c3890a794e7e33e8448a73b183c219539ba5321daa9ccc19510c603ac8f05397832a07029cac1950e7e3e921d7c3f90aa210ac21481a3075d4e4e1209192a723184c21940df8342037c0e4538fa4ba1d5a9c6d0d90b9a4e341d19381a40a4e040c1538d8a8e142c86c84b50fc24cf61ec8d298602060a1dac3b509dd2ade39e852291631e54458498d8b9a0e7a4c4c81311891e363e688b280cb4cf40328d29131226343c68ab70a0a04fc2a7937b096a43642e683570306061c04281590746)) (q (ReplayFast.packedGroup 6 0x13d49cc932ca9432e9c6278e2b25d6527e8b28862a93b08648f3549ba47612ea418c50f0116516c4188184a9331b4c552428189fa05ec38d80630bd60a02a4bc28706cd4bae2a093e8a57f4bac95f93e8a92b04fca3792050309524e1688ad4a9230b4433583790d42224c40e548f85a2523616b8b62a6230544988548b85a20b5c604548986f2329c3a454878cd64f4aa42cca706f9520e005800d01c5489e2838479244d1f0e0ca87c328f54a36946843aa5e74bcc38d519da33a469aa40c2d905ae026aa3fcca7070151e6075925d28f151f68f58521194951ee0ca92b4a33b42c42bb919ca36b46d486848c78de20dfc95a88170a42231aa3ccd2d0a424c828f7d31b1a5d46ee0a8927f23de1e3a8dad1bb0aee46d2a3bc0eb24ba07042908d2ca817152c27f940aa8eb0654434547386521d1aa28c3f507565142a38c1f50e2202a40105457827a515a8dfc387095213ba103c2070505102680291bf08124712a37cf110a0a1cbca2a546d89a613840c2546b8b1e165c30f546982b2048aa33c4d309c2061a9b7c4d926dd4f86295853b037120c6790850f0116031c41885950b3a0e9c30d93e0a69707dc0f9832c9f13135c7c44f2181164d2c79054598a9e1414a2c546580a600d404a4d29827a3c442a7850528aa17341d192051a5101d603a80a0a8c7066c0fb82f10b4a47ea03ac50f1e2204fc1e7818480e70514a2f400180e6000403a47178e2e12fc38e4ab7832a2adaa08cf1128aa5044397546182be02241a8818aa8bf0d5c9ab545d819606e24a8c88d118a20841bc944f05b2026a4a7c94f12a20082a2dc15d00fe0612a2ccf11027e51542e681b9007a0e8a3dec50b0a9615ec04080770f79515e0479384a8ab04fc64a5453827a0d5c0c34d2588fa3492a28c6f10e7e199c64d544f85ae0de234dc6470be2118c1fa83ab0d35513628384790af5512e36994478a96511aa24c4d70af5484e86c84b10da60e2c38e92130785511e27f814b21b1511633393e788b21a7a9aac49527cd3a3e240857b09ae136c2258539039115a60ef856885b708dc16d488d8a8a4f423c3c4fd0f0d0416082888c9c8707549aa48378eea20da149c1f5052538fe71f8e4287c30f847474d2789fa349a9b1c55126c52d9e27e8b66a7c7157c9f147518a961d421b1c5cd06c5139612e84e4a8131524a045443815e0a32688c5511a21072e0b381ca88f7157c23d4423805e108aa17c54b285d12c627f84b09d6f078475b4f7b83aa3dea434d26303811dbe223846710d21c1644986a28e031c14380929924f21dba050c4a7014110e622d83ab0871510607585590e7a477c0ca84c70a4550be0f1920c9f3f074c7cf542b870a153ca05c14b0969397e1fa8e5ea7c712a41c385110df613ba9d8c4f7147d3fce7f989a31452192c52f534b8b36164c30f82410c354cbe044861c9e9b16842c98f4d0cba49561c283890aa20324247842a9fe73fcc323865313353fce510864913213d362a88f4c9f7f04f48fb4f99a3f21d1a788c54f1e213e1e27f85470d591a061c485a1070e166c240868088530e141c48549091a10a27bfc385070e166c2c9850709260f9c1f4808d0c353cb67968f7f047a09248854f77870a3c427bac7450a793d361c28389019210c27a0c6f127c51a0634084489e7f12242154f3d8d02114279dc26704113cce49b85f112413cbe335866713813cb67dc9167045e4502795c54128153b8e7df8a4c8483125478442359eea3b8c11a910904823e1a790c385070e143c1f64f198eaa3c5e26781be9e2b157c25483871d9b1c1c7664f118a0a3dda784c385070e022c28783e89e0f120c779460d8a1e1832782cff320020a6c7f54ef387120e1c9cf4ee39eea3e64890822f22a13b6e1c2838727613b66134810c9da3144425483870dfe3b360af84ee9d93059c1974ec7859a45c2761c345265d20d622e92f7106a1a8a06bc0d707fe112a760c77526a11d4624081e30afd12c62a384b486c712c41d2436186c614841b046098c124d2a2eec5dd0c6e169a3a4c7490a261d4275bc54b1f4d3ad6289852124e11eee4de89bf0b4d1ea66a8866f1ae10dd6146828f001a0dd231fc3a5085507ae0f5863e8a5f1b2c92a452581fe0b82272c0ff0f75138e0fa82910b4200821bac58f041107ee0fd8ede86e702a414641fb9dce0a5c771410d8b8a03d601f820880df50ac03781af1de501be0fd806f01ea0434a1584e50abe156c26a8f2105460a9c7848f3f1e8a0c1c3bf87810d6a1cca0fdd42b1d9101be761855d0ac201ba07ac3750aba158407a806f86e601bc0fd40f5821a01bc07a81fba8563b4207ac55d0ac207ec07a80e883f750ac27184e50abe156c27384d51e663b1ca228eb701363d142928ed902e61dfc29781fb0e651496a22809b060a14bc141410d80de50ac76882fd2856138c27284e709aa0dd40868ec71e123adc29287a901360aa414e8f3f10a63c623d4c249048208bc79e8f210bae3c52292c55f0ab60d643d44375a8563bca1b9c0fb01d107fe18c837283031784110410d8ab615840c080f503cd01be2af855b0ac23b0c03783750efe1e041ac835b069e1ca40f3868909c613942af84e70ac213541b78ec71e7a0bf478485251e423ad408686bd0d623adc79d8f3f1e8209241e082a903fd149612182a301350dd6766806f1d86) (q (ReplayFast.packedGroup 6 0x2f3c95853778a8a4f22958c8d5027a3a4c69788d3104249a459181df28be359467682d306860de2934cd2f119647e42a293051aad3e662a28f54979f100c5e781951a52077c5918b25250e2b825e7c5050a9e51bc902813f02be0d340c44bb7876e100c57881df14f334a4710492da4d20b1246ac3ff294921ce0688a728c4b08d404d43ffa76e0ffc3128a868fcb065495881c08c4b4edc1ff86250da6511c5ed462587fe4edc20887e517d218941a18b5f17b62fa43128333285e2eec23185f109f2078c2a584030e1a13fc3f094472816052ca75838b2476532c9bb91e716ee224416394d88c4b50bc5dd84630be213e42a58bdb09fe18940a5951117a51f961ff93b70e1a5414a868bda8c9b497469744a39eaa329c1bd43ff894650bc9db8a7f094650bc9db83ff14fa0fd42a2952a87ff128c0a484a7276e50bc46b88d50a0e1514208870d08f222f43268a830efa191c1ff8a750672055ca238a730da63e62326c54b285e15142b9952c8a47217c25544a38a46128c20893b7032a19345be8f4116d119362a293d11182224c32385f108c61a8c321c2d11701148e2518411276e190c312854527a222e4422864d1762148c5be464da89617c427c854527a222fc42f88b901d61c5426791de8c87191c2a28a7908c64f4453c85f11182224c35182d114e518960f1950a894754bc9db8a83176e078c5eb87e108a612045e7944b07ea24bc49695310ca6190c326873d032a0eac1fa84f90a8a15647aa88b9117e20344228ab70986217c1b3843b098a128c31287150fca17b443955318e7a15143a688c3108610341c5940aaa5f4edca978a7f2a0a54c2a97d5330a8a4edca97950514fa0fd4a95d441117254aaa99c54b0ae654bc2a58573276e54c6a98865316dd54c62a281950e7a1d3445c925d1a5e2de47a08b8aaa5f15149db870d2a1a54b654492c5119647e4a95d4472a531b4c7aa54e7a75a4a4a208d3b729ce2dea087c3ab07ea118c45c88c3118221144218839112610ec20892f70d46033405c8063058e043aa73d3b717560654a7355278be2349aa92c6470c962b12a91c4ff25790a561c38294aa430cfc56c54c98efa5322a8fc4ff007a5332a8ec2e523394c0e42f93170e3a4c0c1e1551ba9262ca2a8cc6f128f94ede94093b69f330b441bf92b5103214847cc55178be21a8aa88c3ab24254edea888e270e1a2bdc0f1854b0806511ca0584ff02964f143f0950d0dd61de4a6580650cbe38d4180864b298115ce3bc867d08fe4edc2b98578aa2b459445c55138e0e1daaa88c065032a53e445c80eb26410ffe383854b0ab64ccc1d6847902d2064c2bc91fb07fe14f43af8448aa1f0e2c3698f86aa1b078ca84550b89021f82a84d3c50fc2541e24b877caa0b1de4331550384320cb2a80c6f306721c62a7fc5f125e553f65c994fb86723262a74c33902ae47aaa52d4e916e22f8c0ca94a4a9f315149824d619ac20b4416b8d069ac336a41658d60a9ef052ca7554f585a60e02953c2e9254d53ce65782cb013553c640c8521255953a694094e8a9df03040638192a9db4b1471854eb8dd63252a74ce2f032a360ca73c0651e831cf42a28f408d4317c423186a0a90f106c107452388b20344a4344c387ea211429184c3251552b633e94aca9cb01a40bd54c7a98e3a5aa71c2270762178c228470b8b36169438591bea9c316942d083891ee918662ca859d0c31537e2c9859b0c313cf62cd83870b420e2479e54dd8b2a16740f981f10c3209eaa6dc267297d4cae045932a9ee702647b9530d8de21cfc98654d98c961a8a1d9c3b30041535e1f186209d8f0a1c3258ec6a9ab163c2c88744a9a7052c91654d1876613baa67c21f044201742f254cd89fe4af439784b0a9970f6490283a2a55f02d429e478da3ca1e3494951e7850609e42f091e68e0b1c1446043d787ae4abaa64c65f21fd531e3298d58a98b136426d832aa93b09e4a4e8282842f136c26c832d2696085aa61c6cd0e895306a5e90d09beb1bcc6fa54bf8b9e03d2a5ed04b02e63dbaa5dc7070ee152e626a853c8153157c05a80a90a7a1d0c14854b78b8e172425d4ab78ab22adaa5ac4f91c9552ce22b93faa96321c47425473a8e61c62a57c54f170152b6241844ca957153ca4dd22d2935529639e8545260a22e440694a4a7330a1c9cc54a98a9e14f2a52c367050e2e0aa51c6f12621085e10b8020a943153c25d51d5a3aa0a0a7a0d305050e3d029ccc80d06cd4c1639e93c8a3ab4c1404941638336058a7a0c98906cd033e22b8b0e80eb01d40678e2b027a4b3c2a091d51e82371c37984f50ace219c42f94a30e320ccca528f9ea3ab1184701924f15e522ee721924e819f528403a8e2b1176380c57981d508c227d44f9819908061c3403287851c6a197c3298e23019e475245dce2b174e22ec6e393992943052c7115399867e1bcc71a8e23245a1b4c9fc48bb917638d27a0c4f506d23d0471b48bb80ea38ac27a81992732072c45d8e36a73301d40ea8af29beb1bc46fa4ccb93a6275401040759c6a528471584f50a82100ca5193991b8e057c03a8e0308c2159c71188671e22153c282813f28de0e2c9029377031217dc1a88cca80eb01d471b94a78de213d493a407582be157c3838e2300ea077c57954a3a94652962828e22a9471b4ca2a8e22a73338ac2a08c4f1c56) (ReplayFast.packedGroup 6 0x20346cf94971aad24a649486430c524a04a7e4629873218a2556c48f27dd24a6940892887371bac1cd84ba92532ab41868643125218a627a92bd10de208443291f910c620340758543032a18a2494cbd5021e2f044958929029647fc5da8b831502123c9f78b7116b60b2c1a193c899974af47ad8864955b4a0438686430f0a2ab466584f5257a218c43780eb101a20840ca873d06ce07041be82b12919332e5c18b71050e1924851862d21fd2ab65ef81950e7a13d495e8863101a2e14a4b8b72938f0fdc23b842e8e3b119c9554717824a4eea321c71d0c86142c13b848b0e2d1c76321920b0e3a1c5ca7d8adf29f6190c28585490af6114c94b81450d323ddc25886d307160e7420f841d03720c040ce819b155a061c9bd814f23f6332c8ef89c7282a1f1a38bc6430a1609dc321920b0ac60654a7d8717021e374a38bc50b0a8e051425890d90b9a532c0c28183029e1c5a38ec50b04ee53ec249942527021c742a28dd28c531cf47aa944123be0d9c0e0837d06ca1d3436a862902aa028c15882eb05363d1a6e7d3ad1ea91c7624984812702374c6f08dcf0e3a37629c0c50b0a8e05149c094cc9f0b1524245857a956b1ebc0934aad85ce2ad457194810c9242c20bec17d29022ab268dc6530c8e346a5abc34d1f09190e32188890c864b144698821119648ac39d86f10ea61c345ab94a5032a47b41b3837d05622e025abc6430ea6158c3868b572a1251260878a7a96af15645df464396ae190c24593b50fc21de49408bdca7df032416f934d27de0462321c64316ad39369408a888c874a043218e4d14fd190e9408e4d17ae4b0426b81950c86070406692012891190e07588170c860df2a24cbcb10d22e02970d2e10701393694087e108e612342a4940b0296107c0dc818f150629f44348a7296af2d5c726928117912e3ea848b0c96af39345ab95052a1a0d1453d4b579c9a2d5ca868339068a2e3a5abce4d2a1e0ccc1a1834516ae51245df854b2816511c3f084ff029653aca6584530da60e2c5e1870d175e48eca0a949d10360b1c1be550f9c9a5436654819506f647ac40d885f09561b4ca238bbe8e8f1034a878746aa17498c0df54798ae619f423f85290a561124274876aa6d711549b5486981a20b44434533d89ea1bc40a894791d6a218c99e8970a9ff13d495e4fa78a923e9aa6cc41f0371531e1c98f109f4f3e9c9bc857aa94b1f849e2937989161df214ac5690a0a04fc788819d03360e74010926f26f101ee1c98501052a01ec1f4443f909210faa24d42f14f54a161a29284a7a30b3c9e4c5f70f854ef639e94850e954e362a48473289217ba606c4730af5179e1db84f51036207c452885f1f22133c0a894170bce1c6c49e893908a6116c5f485f717a62a1c6068b5ea5674acc433535787320dec6f288a5154a05445cc452386f6206c29188a4a67b145499652bd8a864cb2958c4f52779492e3bc93b4895713042554f47a4960a2a726c5630ab132e62a2874d0a3a1032291c4c10a4525462f884f910be4c0c2658ebc91ab0ce41a28b98873313d419c8398821f2354204810f0a1604fc0f084031e22152c9c6410f8ab2235420481e10a96142c2bd8e270a8a25446ff84f91972388c32385f115de120470c8065021e53e265cc49715dd25460f0854b241a2bba2acc8d50812142c2a581e10af6100c09e85591e224af499e8d288ab3235420481e10a96482c09e850b0af6114c75b870d26ae124c240849728be188c65c855927921bcc0ab8e4d290225446ae864b25613936201865f1c9a339473f94c709f217dc1d58f4711614f266f289511bc132e61a1833919714d5e46a840924164d5c19c8adea6af326456f471d8c8e13e42f8871ca563393c9588de4a6571bcc97952b18de649a627c94fea00b0b445664f999e2251bc09f803b03051c7608793d08e2f0ccc8f5460d86860ce465d40a1827a028478844a38a9e1414a379205031110263068b150c1a2c8c2a288d50e3a143c57884091e2204fca2a86d309462aac0508ae102ae1bcc1a18f55117222fc462880110be20841898717046e0de2050c55f02be1c1c1a680a1079e47f2251c8d50e3a143ca2a86d3027e1834591854515e22f3c570833909451c763068afd15e22354591900515560d0c2fb8b1515fa13e428294550da63e6438e50058c1a2c8c58a860d15fa13e457888d50806153c282813f28aa51bc36992051f662b8437983390e323e6645491f91f313ece0af8351031120c628781df027e0524a2d8f11070a20c253cc36b0ed9183646a8a791f661834199813d26e5183646a813d11aa18348024fb394f223540ef8fb324d20ccc1a18ce3027a4d5a934c8d5027a2354802c1df1d22517c6ab8ce305a651fca7c4fb3880634a253cc8d503be04f453c850f26e60c04a2a8e2094f3100c53c4e4b85a64c6a416cd2f105a513a5e7c15f011e0d448fe4bb786a24d5a418d1fb0ad110265e78b1511aa2edc5e78e4b0a1e04f4204870d0efe06ec20181df26e6515c95d865f10620bf41b791c5200a44e41548d6724d23592306c50528aa04f4180937288131c343bf88d5176e2f3c7258b15027a143c0dd840303be022c24a888b1f1218341f4804126561ae41b88408979f2354386877f0a0a51543698bcf16462c942a28fb2979f06ec0ef932510992ede46a83b7176e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7618882b10e3a22ac71089290562052c64a86d31c1e371403281950e7a03248f288a711520c1c180880d23f20d9c3a4829f05423f72455c3110e3a13f4158854327d222ac4318865024a03ac8fc89511c1a4d340c7932092a3150ca948c9492530ac465f8e21197e13f415884a70296153ca158c95096a383c4f791ff269a0e746718531033a47ec0c9830105f21c1c91f832c8edf1bcc45643118ede0c441588ba28edf0c44158876e9157150c95f476f997e388238ec2b111561022188c2b102961404278876f12a21c745ce84d90e1a06ec48e891f173e2e3472781950e7a0324379815727c20c4417489290f0a29e238ec15109e214040a5876f12a21364158870d03761c747078e0113de27c46e280c9032a1cf437993e106220ba449487851c563af4453925d14f253b2494c14b269a14e4064854f091e2ab4215835f095e4c8a38ec54f0a864fa4431886701d624a438e84b3252627144e18dbf1b8e2ab465b4929a52636f2451c54511451dbe0a5850109e20ac43b7892919c62e74727c91d123e2e945cf873d175a150c378930d281e17dc5d38aad16a5338e1588ce302960ac47278f4d197e27bc718930d0bee17c46648aad1c55393e0a893271c2d338e4448e088edf052c28084f1056225446718b9d173e03249a68f4d27c2019448e8ba516f6393c2a18ba70c9217c4166876e99c70ac4671814b056201949a6818f197e4a766c192278e7a3e9e143927f1eb74cc41b34e4f8a7203242a784d909ae123c9b1842b0cb2195c1ce84af05de169c8fd9279043a1dac35a85e899c7383c65fc543293e4fa24a8c2b11253151420488ab11472e7423088a30acd22ae97588a390ca47e4a7c8064912312343f080c9285e152c448934d2a0a14e40ce842b085e172432e83a50c5e002c01d938d01da0442448d42f0a965424064848d1d024d343be853926c610ac32c86bd074a00ec08c47f99a461c42349c4f926c115662a8813d06ae060ca4e807d23f606e4a348d22895720c469443ff92a22242158c8ab0ac60ac434983ff0ea612ac38681bb06de228c1ab89290ff21562451c8a30563393c15849298a163e9a158c2b107fe1f0e9528d2e85631f0c1a283ff0de212ac0ca91ed0e7e34bc465922b06ce0ac45c448ab87fe1d4c3868ce28f870ffc3a98693069624a486446938d260ffc25587c3257232fa3e1c7c309560ffc349929d1156142c2b187530e1a06ec1b790df0efa3e1495c85598ab2375a455c7530e1a2a1ca848bda909b4f0c69647c38d260ffc3a981bb0e1a1dfc426469389561a4c1a1834527922d7a349c69323de0ffa349c4ab0d261f0c1a1834524162d7a3e1c69324161a4c1ff84ab264e13040a88cf3261a2d7c96885f717751a4e1ff84ab0d260d0c9e487c28d270ffc38687530efe12ac86a834d0d261f0e676933d16bd1a4e94e8f5a8bcf0b2c1698cb487ff12ac2f393ef0bce22ac285869307fe0df440b80eb23be053ca2943ff87fe12ac3e18de586860ce465f47c38d260ffc0ca85e709561f0c95a8cbf0be617dc6f98dd10ef24f3a349c5e707fe12ac34983391bca4f42349c8ab07fe06542f384ab244e0d5c86a90c90ef21d9c869837b23d6206c26084cf02ae217c3498df2a44f179c45584ab1d6e1de467948ab87fe228a3f2d36508550ffe2f384ab0fca0d141ff920b17e10ffe2f3920b07fd21a61658ad487ff1f941a285e7095622ac5c483ff17d21f941a284ab0bce158c0878bc7032a51d443480cd150e2f4c96084d724010ffe3bc93b507fe2f1a455cb8905a22a1c5f484970fc22f6a3f2c5e709561f9490593808fcb179c90585e7095652c43e1947b0fca17ac0a880cd171203445438bd311562fa42f985f116be2eec046922691571de4a568537115552c62f384ab29620d2c86a8779299a32a416b8be8a99b34341688d6aa96333cc3bc93b529622d7c9db8cdca9630b3c5c493b71b2d529616782d31a1937963bc93c51bc9527604281410305523632590b0a7df1c3459895091d3d4f466f982d11af54ad60ab92b4a6af12343f048998b162262679d48119e60b4c6b545e78956179c9ab94fb1bd94d5e25585e726ae0d0c1a28ced17c604f45db8b22a6af12ac2f38eab0e1a32a45f1834d2576435486484d70f0a1d9c6b28dad059651d459180cd01a252c22f3c5e7114612ac9e884ab0a4713d429186d326ad4f461a18339197e04f4a2f8ae4914712ac46a88a3032a478493f8b988bcf393c2f353ad8efe0dc486f4e4f827a12ac7278343264a4eb49e4d32519d1393e09e932509562d5c2878e4f275b517c58d4e4f9b4a393c9e88ce88bcf12ac2f39381a5022fc27adc2cf1711179e2f384ab1eb60d145ed521b86fa2ddc1658b889eb7179c2558ca917b53d1e44a837a8bcf052c25384ab00de1c342f38343068a2d7c2a78f4716ee2e2414390a305260a3405981b89e8f01bc3c28b89150e0b7c5bb82cb050e42a484787611bbf486c14645e789ea12ac0ca8ca90a460dec3698895245a15045dd85e7178d338e3bf875321be24a60dd83708c87123c21644ab925204f467186291252190c255833306860ce40c18cbb01122b82255c4ab29f6377a255c19506f647ac40d8aa510be1b4c2554ce3925204f449486290c863d1c1a1932519c6517c58a4f4792524c943148643032a1cf41bd88171bb3) (ReplayFast.packedGroup 6 0x1fca089c3ad022647f60ef8af6875b044c0ef83ac881f4c5c42f8505081d0eb639e8f9d0da62a94577439780fe47f2089c39902c613d42b181bb03ce044c99f93290ada3e644f589ed1bfe114c22f8e19252a0fdc1d680db01ae0e5c0105329a652044c20bc8650a8647e420b533f89ea052c8ff93b710c6219407591f92792150c20bc52300c9044e0dd856303ce13d40898417257a389a20bc1bb0ac6079c0898416a653218c07593c8882f218c075927f1745044e95884f502264af42b684532652116c71a84a701922eac4fd8e1f02a2157494a83f72842507c06d932726c61c7471e9299082d4ca60a591ff1c0d044e0a591ff10c6219c075925d262e4eec697811325d749fc5d34113832a052c064855109ea123c9e493290da61a6425d84d7071649fc5d6933f17420eac22d83c50786018c2fb8b5305be4bac08953c9a4fe2eaa9ddc86301d649fc5ce53b7a57a3e647034ec382a23b0a9dacf970e994d963d9882a8a471cf4324874c8733148c9b281df276a2e641cc8baaa76b18a427a92bd10c603ac9498b8ca7530fdc9d1c475085d4d969b28af707322b929cfc42f090e0e929b3c551094e0e3c78853658c5213d495e886301d629f69498ad891ab018c0c4452382da29f446a85231c4d235653e816d029647fc9b2852391aa148a9b2c4f51b96381c94987c701d6217c95488631a4e2d9c1e0856c94fb13d4a4f92bc90e721cc53e43e78a020f9a30ac61507cd4aae1fb93a288e30e7425a41ab87ee11c40d5471789ea17c47cc846710ce1c5c95553619a5e2fc29aac82710f1058e09b8162a68b0fdc238937c835715441c991ff035610aa99fc3f708ea4e7a1d8c3b110e14ace22d92b328314cc69a294189f5b3eb489e822f22c54c8e95a88caa60b0d5ca4e52c389c2057496152ff8cce4bfc94541bd831a06f2980d1f324f14bc609e8182a5d703340e052bf8be64c023b6c159026a0612380c7010ed94ad69158366a56349544fa46198c3247d294ec6d32a010d8e19c8345172501160228362a4e34eec40d524585ae0df2909c2a921614366a478b8505962dca7d3c89506f93e66233856c9d6b17441d248a7896a1cbc86c4891a716207a426c4f5102e207c92e8f9110991dbe0fb81f3066101d616f935480e70ac403980751c4d171e09e945e80eb01d415880731756171c2b194250dd7043c70a45c780ea0ac40398bab1c5e14144fd89fd0a9e0a54a2a8831292a38543698e071f32057c2a0846106661dbc6e543118d0a4402039c0730b8e509418845c780e601d41588ba326ae0c42039c2b100e6171c70646ad86e20cba039c31100ea0ac42e38b9f0fc2124c6fe84811c160eac27c84971c2217c4229854709fe01cc9928145198636fc19e92128b8f0c442b1810e882317242e386ac80eb0ac437580751c5e10447408eb50ef238d496084ff091a4a5c38681bb1b1201944488287059a051c93f93670f92387c3f588a69d6b1bac15894a31c79104615886eb00ea38bc0b684111c2924a622e83ab01a224a24c4c45d25ed214e2e4865c8dd70c4415886eb258213fc0ca873d00ca3e9c6c046eb856201d44c48311248a12042498453056201d44298eb509fe151c93894472816052c37594cb00ca197c32494bca4e3151c27f84fd276e37f470585f10756052c9095245856201d418887e113113ad60878e109313043c706485390a60c4492584970fc22622651c7e11c51262615888891c51214e18882b1111254149db8e1680eb01d4158819500ca49fc75a87c51b121026915949680eb158c03a4311856201d420483111c1e27bc4f882951c4118fe94c853c8c6b165c32e419b819215449a68183033614e404085950c7d12ae0ca873d1311066e651934c80eb01d418882b103763d340cd43298c6a12b20cdc4ab027a4d340cd819d0a720194a2f854309ea27ac663873d24de060c199834d1b861bcc4298e230c9217cc3a683290e35214e064848f26c6044408c88530d7a36041b593ca895704f4a2f8aa5264a0a5436989c312ee1bcc19e93f880eb0c4415884ab027a0194a2f854309ea38346639305118622fc7c8885f0ace119423080751bfe222c28785eb16ae4c046e1476f8de64ac2255caa50da604fc2558d29264a4dcc4e1873d06661dba727c8c31f2253fa700c5510a724bc48fd4989850e19241b389890e99338e7c8941892a3168c32e49298cd64ea2454c6411e0a0a841539168914f034433582c48e3b154429c91fb073a10aa103c08d0c2a4f1c16f820686231c7418882b1114e22a2455c453248922a648e891f174a2e7c39e85431746052c8ff88ab269a2e7441180650a722d4c4548aad0e9a2e9c4618f91088d22ae06485510a86247c48e814b23fe4d349f08b9d00ca14e4454874d11863e449f984472832114c5d38ba1085e507ca1086570b4e1b8c17748a98c8219249b18ba6914f1c74158819500ca3d045bd48a38a8649c238ec2b1197e065494e80648a631b043c2447ba60a0192188c71d06220ac423d8ba50e7a2e8c5cf85510a86247c48e84a70296325425a91ff269a1b4c1ce8b9d0a6206748fd874b115a230c37786f31f222e34a0c819329a22e8223dc71d06220ac45d1873d081213d42a2814b192a1b4c03288a30ca64c14a3988b911864cfc2628f91175a2adc2b383f307ea11945d0847b00e9)) (q (ReplayFast.packedGroup 6 0x5c627d84cd02e20f22441c5610332044a1d9c3b311050f16431886f101a20841b2837b05d20f12441c4f50ad9063639d8757031a4c823e9c4fd068a1c622bcc5090a9615e23d3c5110e6102fe17e85b5081600bc3d386270caa02fc44147a78b6a102c01790290f4e1eac3e9888504061954313910aa0534584814802f0816027c05e511d80a20ad41094237a23a44a411b9104a6c34194834824d20e14c0e0cc81cca5434a84121823f219d4a868578247214d0ed62f283b4a1db18f41474129a5fa04a2680c36d1a013cae38387729d1f037474781dd0a5214b42258d0f89d60722681c1d725a134060ad81db039d33fe0eb91e28047008c2d5840b09270efc1c641919a1a342468085450c8e34143f084ff0a8e114c24084931a0633fc0328f2b07560fd427c85f116c606441a2838b26063e1c45f86d30e9122de45b8d0f092e1f846824d0f9a0234246868647299122de6808d0d04da342432f86471a1e43b4231845919fe340c45b82e3290242c2136c49704d9343e6848d010c8e343c55984812542340a9a9c5090eee15f29a3c6fb0eea4da299fc0db00e54a1602b825d04453cae6828d010c8e1a2432f870d264a33ec79586d3028a548c3c290fe9e571bcc03283390c8e15147958d070a8e4f6c27c8cff241a2aca910c6890a121ddc2be8549268e340290dc15f0dfe0d549a551ed8a86148a747c1dd1d1d435e27a94b49f6703bca324f518a1e516a695c33f1a5510662a7841888df00a4237485390a610aa78bc19524ba03ac39f8f188a43199c2904ec3896e3a5a0d5c1ab0ad52ac60ef8af494fb507401d83a50b9a1cca49cc6130e691486075925d0eae1d642908f1691ab497494848a5902e207c452925d1f224f0c264479787120e14218471d8e761d3238ac33506fd19367c892bc8c7f508c46880d10f2d128e3dc92a901d6219c25146298676221a2aec5431d35128e9f48515264111ee2818698881f01a4910439982a2070a0dfc4f72579036e0df840f0732049406d84f5027a052c23d886710de4aa44108ec3243506fe20784f501b606fc43180eb073204f49e4447ba65a1504733440f8c520e6427a92bd10c603ac93f813d02962e8a1ccc399081e11ec0ef80db25022f1c5c48541032a22541ce8b7688f718a4207447586960a0a207c39903be036c27a81bf10c603ac9e4854309ea036c0df886523f20e640ef949f08f62e7a1ccc0db0ac606ec0f38399081e2b5427a8b0b0a824cb44378821073a2b12207c62907310ff61a192d887332bdc27a81bf10c603ac1fe8a7d07322bba1fed25d258a2be21e2c33306550e661a6815f0142128a0dfd2bd265a150470a41ab88be2c3a089c4a92741036e0d581130732036c0ef81bf0c522c6a06dc0db022613d40ca8629078a18a427a928116ee2fa4922881f1f223e645ed91ff1775036e0d58113073218a406d81df037e2c6a06dc1130c5206540d584f50ac606ec0f380db078b04940a5928517b5036e92a848f0c52154427a80db078a15b494089390abe2f6c1fe84a707ee507ca10863e87fb2f6c5e991ff08b62eea1e2c86310de03ac410927f2435036e92a848f032a13d429c83c50f8a03ac915881710c64cb42b6851301b60d9c1bd8287068a2e2206dc539019235744d091ff0e3a350406d845b1aa50f160ca927f03822e2406680d1295a2f4a1cec2cb06f906fe0af8707069a4d2c09e81630abe15442538aa50a0a3c44a6394eb1eee06241ce8f51012a47ec01083fb0a7a0be4a819298835706fc08981ab03be0f143148b30878b13d4378927516350ece3268862837f06ac0ef8113037e2a9436994c709ea0ecc1e283fd257a3e6475843fda98e2a943698f1107160ecc43383fd0c523ac21fec46728290f16a638aa50da62c041d9c4f50de249d41d98aff1f322ca21d9c4f50de249d4431886724ba217c3ac8715076617c459443b39caa19a46c841bf8356077c1cc84f5037e0ecc95e8b308767044c0d581df298e2a941cc81bf1602129c2a883b3078a103c2ae83f708ea10bc32b94c326a50f16788838b027e0f121d9c867262e044c0d581df298e2a947888385073206fc580839d09ea068c062841f11aa103c2ae936702c61b8c3a285a307660ff2207c6291d150f1643393170a0a13d422d83ab081e0f142fb80631f662ac246acf11071604fc282815f08b60eac1e2834d11a906fe788838b070a2a942e686d3027e14140af84f50de249d48f681bf265a15b428a851308a6116c3aa8905162623441fb94211d76070406692ab0dc6435a0dfc4f50de249d4431886701d64974a3b885f262e34b43ac80cd0e3214843328333037e4aac0c484cd00c60f1422d8b12a3db13d43789275298e2bfa0d5c1ab23da2f74a4f84f5257a4e028f6c4f50de249d49c041ab82264d840d5862917e106ae9b091ed0226154427a8345293e4af42b68eb108be1c5c74581ab267d4d868f684f5267a1bc493a8be926c21d644688f910ada3e6422f933f03562f4a9b0c669171147b627a9361257a47b49c0cbdb267a3a7a8f6c4f526c215b495e81bb0ac6079c08983992702495424780c9267a1bc449c91ed019a058c0a591ff267e116c5e9929507ee036c955839d23f619dc010828f016d4d8643193b724ba03ac93f9360a76f18a4089533f9cb64cf45dd532995d2119c57943ad8a86) (ReplayFast.packedGroup 6 0x22561658abc909b1dc458d47ab90fe1d0476043938f562c0c446839311891eae56f877116321bcc19c81ab0f563af457d929719321caa3d5c39311651e4e3c98ade8ee32b7c3b88793963a4b24469839390420e4a3b8cadf035619642a58a7f26a60cdc654872b83ae2a621c9c1ab15be0dec1c9837d06720cd453f8b191552142c3958b1d25722a640ad81db28a51cae47d88f7106e1a1a0d5cadf162a150c39b8a7f0e5606ac1bd837d06720cd458c8aa90ee22bec279932d10c649747d586dd16391dc6288854311f623dc30b808f157a0b5c58b8837163a4b2409d88d10da63e44212937f0ad506ae39b8a7f0a8623ec47b88171032207c075925d23f23e449498fab1eaa4af4a7f8a99163a1b4c27884f31632056c37d92d50f7e2bec58b842503560cd455447378a8613dc44883928e572c54199837b103e3e4495e94ff09ee2c641ad8a7e8e430b441be41ab8ad606ac223846515f62c0c99993450ece3cc236fcaef0dbb196458a851111f623dc09e883706b63e7c58b8b1b1532150c0ca8895200a0df2343d005162d19663bb8eb684ef142c13b463182b6187e09e861b86b649da1e8cb1516361cec1e845e19632177e06d82b087a30f4494845c189ea261c69745bd902e229444a925d097e49f22dcc36d259d16260b38cfe89d32134922417982a60cfc0bc446b866e4a8a203c6f1068a32921e8d25d079b49cc5664317868a4ada181c6590b4d0a2e27983ab2565098690288a684bf1b9c2df843283d31bec3b841818b72097a05fc5c3074902f620283bd0719017613080bd00ba0bf405f818103d20c0c2f0822109d20a2c2eb85e1062e0c6c7759067202a0f441e680310b6e42f485d84050446004c02b8f65077a0e3420d88290fae21549e4828921221a1c861430385e641fa0f4c1e90605097e107889f0dbd080e107889f0db507a612f828b03d217841018eea851717841018ee883d31cac39485e103d2001a12fc5e104be4304101c31704410606820903b062e060205fc261017a017417e80bf207240ec145904b0406097a145c5d720163b5476b85e10b7a16dc111805700be3d6427780270e560f441e69047208a0ef4202838d10522154144904d0d5e0b8a144c68d08d502fe13080bd00ba0bf420385e1017e177c11084e90bc2170430d86c10d5e175c18683190c3e088c02580570c620094145906b212a04740f793c90f9e1f0417582890b12172a145d0a3051641e2318cf5d1ec23d4c145461f8bc2088c009828c88d710dc23545df817e13a42eb85e1023a07bc2ef8efb20ee406c77e85bd079a00c42db90e707060f448788405286a3dc402683bd071a20942e5809d01460a3485043d18d860f4431045df817e13a42f0811d0b6608841118ef1061a0c6c0098057238e1ff43e0841b0f261f3c2ef861f00620a442c7946b0c360edc360820f1e023bfc1e690e88c3f3d74012812e8bbf177c9e4906a8bbf18c485145bd89b60c6c003428ba79218ac14f87cf246e0a2c051901889d31cac39485e10442088c18d805f1dfe4e1a05fc0bf0bc216a42e185c10b7e439487e9073006604741108223061a015c8e38f6f0ffa1f0420d87930f9e083c9b080690b7502fe2f084e9017e186c36090fe817f3be477b85e1017d13a635c82e28607422418185bf0d7218d439b440784c20174318908c86071ca484642038e5241420f4c317218d017605e8261207e41f402e8181062e42942e285e103d2187c1db8ee71dca0c3418d83cd215600cc08e8303216a471c2dc94870ff907a62f08ee71dca02fe395834f000d017605f8729216d001e003822500ba13ba05fd03f20ca00c483e85e11dce3b9405e8261017e08941af805d02da3d441e6861f0c4216a42df81e905e642920f4d03f215642c408e90b726ce1afc20290ac817f17847738ee5061a0c6c18b83cd214a42ac05f8301216902fe2de811d00621b2c8e387fd0ffe1f0420d85830f9e1fdc10786dd04060edc329861f0b7e42c205ec2610bbe02f418e8220817b098481d907d017a02fc7af80250bbe1c8439b908909d21364310861b076e16a42e285c320c2420c1f4820f08361f5c0f482a91f8604e608382e6817b09842ef872120fa40ec09c9083006602f417040bf8d82423205ec7210bbe04e48418737211203dc07f810b201e3f0c842809f080e02f434486af017e109c1549060817b16d4310861b076e17141c69061105e0aa43d580bc8e6f1ae439b426184e6098483e413987be04e21f8c3f104014f2614f81e8a7873ef49298fc8a783004c0068094a777004c00680908b0b16dc10187cf246e18ac2c251c78d960baa2ddc5bb0062080210ac30f042946f61168200a1bb46f486e8577238d3cae0b38f2b193f14ec0e84393866e0dea0a4c337278104e62e1861e80f712240a491ff0726344409c807b193d4ede02993eaa74307541ed528d83320742747c4811d1d12f606881c1097a4a329c4c1872712060a9c0c1952a154da6282883103be0a54a085253823a1b2c09692530db94d9e096936507214d8608e8126a643007400880caa5ff006c00780caa543116497f4eb989ea3ae2409c813109d45869509360a21753cc16782d31a0d08563ed87c1042a161c1755029a1661d9c85b488583c64f1214ac1df052913362d585d907821a542fe43c98b5e07ac1c688270fb9))) (q (q (ReplayFast.packedGroup 6 0xf4c368875f08864b0c089946c87a704f42758f890227514c9e0402b9d6e1de428581e10a96196413b802b0b0a04f41ab945f28ae514c982847914fe4deca3384eb02b2044c23981a90886517405286d082273c441ab94dd0abe127421080c50042537c0d481130ec21d7c1e98a408b0b00ac75b87790cb216142d8808f010a01f4114854b03c205b4905813d06ae06e4a6e853928c61c442c985a50b420e14a6f86ed0cba0c2c21882571fe6454c8d2905b234246348c8811d0e26188e18787708b63023c042807d03c2142ca15813f0e220d5ca6e45858056078423c45359522043c5754479827a4e12015c1e1005604f423c920b0a1622dc0c2447983c242a2221c55f0ebe476c221853c87a7465c8cd868b233105fe2708113113e476c29e80e58b461002056c55f1d9900ae0f0827707a604940158087015a4a5c75b87790cbe05fa01dc15d119100ae1e9812503c203942a581b90332067413b802b2026014c9e6402b83c20f4c092854b01ca06e40cc802b24160daa015c3d3024a078407293e11d6e196413b877929ae42bc7e3802b08f21dcc2a581b90a6a142c2af803b0dba18ec47b862288f31c1c3b1936f21660bf4a1b906520fa16c411883f081cb078413b8eb70a1600d4080809502ba01642af8ee509de1d9485440ad81f2014c2a58095252e11e405681b9014a5172056c0ad033203921e9c1e1027a40fa0bfc1e104ee196475b877929ae142c2a5920b007604f42af88fb0372040453f858502fe0edc1e9929701964bfc99080ab1532519c9b791dd0e861d043b0875f286e17a42d385a9232a415c019889882ff04049e09389012a032c0bf82fd00b210544c34a9982fe0bf44c3cf030eb922660658019027a05b42af946723ba1d0417890a526c21edc417820e8b0b078409e854b11f606e413b86591d6e1de4a6b920b1132142c2af89871e4641648d080a9006245bc14f8585299e45424c3c8fb0a96078409e81b90a163adc13b86590ef2226490585eb130d29fe20f83d91a520e824c3c1f90abe3b9481f90b1015200c4847829f0b0a188c04d907d00fe4584112817f0bc923ee0f0920b03320dac85448f791ee419236ec13d03c2142c0f882fd0412061c2c988f481770aa42db80ba807704f49028087007600e401a862127c206e4857921f0dba419247cc2a1221d1b7629c85350abe23e421890b105520a7c7f4863b1ff21a2c74b86dd1cc523e619488f68c6b163431a48f7a11e0a747e348f58a9607840ae889f0e2122de0ad836a9157108432f455996ae07cca6785c728a6515c9bd8159044e538c178859b0ab2127244fc1592585110e31c8443080122660f09012912b1b1417246238c46487c85747cd8f9a341a423c4fb02911f360c881e3156506460c88d0526ae2aca3d5c70d0ef906460c887cd0ef21eaa407c54b24051f369e28d0483231f346858191156520263bd8eb68f9b343468492210f57019445b8ab28f27142c0f294608cef19dc9be4771869220248e3474f804a16b41df820f26aa17fa395c84524ba4a2c265875a8dbf152c0f1857a8dbb194c3238d588d0f057c195466d8a923032326c64d11851786963874e8ae706ac40793a68acb033c57743d189e61184a7c8f9727f50f167a194cf22b906ae39e9496823f19bc1fa94132845033e08f8b1511ea23e458d80cf163a2b340d594a7078a2c6453f8355023e2c5458d80cf163a2b3491c86d311f223d41e28a7f07a22c5c2a186ff0a221ccc309861115522bec16784f3087b22441be43cd897e4e2a1e2c73b0a8613dc203932d24ea218c43286f70dea49748fc87570e9a1d2c33685b305bb226436d40cf959a033c58b811f162a2c6c16e8b1929fe21bc410872085bb033c58b8b1b023e2c54390881f1f224af427b86df14fd033e08f8b151636150c47d88f705ba2a641e686fb0e561dd4332867d161e06ac39e816706d21e2c29585370a761d040e581d110fe03349368a7f09ee06bc996886310ca0f1442291f90a3e033c3a6843d11562c0a1e6c2dd15322c6c08f8199079a072c0d543cd85ba2a6458c811f162a2c6c0e994ff14fe21bc1a2882106f50e4e2658440819f10d406793d285bb047c58a85e1023e06ec39587750cfa2b340748b0f01a2407436e81e6823f2c6c16e8b1d023e2a641e6839314fd0f3616e8b1d023e2a640ca88fb11ee4a04654815116320ccca8585090f7e1a1a1c9c6df1632078415842dd823e2a643a987930726152c58c873d241629fc93f87cd11a60b745664393823e2a6494082b103c229fa16ec56528462c5c587847f0729047e08f8b1705ba0e4c58d411f85ba2c6c1e6879303ae4b4457d854b0ef2492c2b9857d0afe2c0c58784db08a60eac1fa811e879b2c6c0eb82dd15be211c42591f9119e4b2458e924b160653e455e42dd85ba2c640cc81d703962b3458e8d2f11a620849058a7f068a22541bc42dd85ba2c6a02fc05f04450b763d58b1d0ee2059c284884d0ef62c5c1e688cb119e47e4425888d1606152c0eb83db0af64a5c066845308e62b3457d8b0f0cd20b72426c5090afb152c0eb857c8f5721341b485888e5723ec47b87ab1d822c6c295889f130e06ac28493530ae60e54245935f161e2c0c19983f50a8a0ddc40b94410e55261e44f877503d223dc47d87ab06d249b454c8a7f114b05449c0489f959a) (ReplayFast.packedGroup 6 0x4282013c2a5053e19041548fc5045e2f240d98b1902e6424c01382f32121009e32082a5053e0aa47e2822f03662c642dd87d50f66009c08e812e845f06cc1174bc9853e0aa47e284230b6e009c5e48200845f0924122822f213601748494bc98faa1ecc0984b9580e200140934b8f963641b25abd069053e424a58ec82710ba0e3432585fc9637439414f90969633500481e4b17a1360a7c87a4b158b860e9e02083a3245a0e9a211c1b3207900be81e9091212600bc3c88422960700e479d4afb860a526a3fec713213516a62d48fc5052e3f022d4c2a30532418a0fdc1fb211e3f1c14e9065060e3f1c14e9065060a2bea0fdc651160607ec2d48b15036e06a492b81b70ff92c5677282971db92c3e9b281308ffb06cca5b85648b532c0c0fd86511dc2423c83181b3036e06a481e80310c6619842d485bf0b92426c84b824304021f543eb87b3083604c4107816d076e0efc6988f608ca32bbc51586510ffa427414b9073160706cc1838afba95615923fec2a50536418c01f81b3207a0c1ca5590a10b660bd484887fd0ca60bf48499349212e00cc92d47fda07a52ac8508b0d2692425a328caef1456423c8588ee71dca0a7c832803f036606dc81f91dd16061ff432882f5060e429485a94ab15f62c36019852f823a14ba3fec1b3007e0bd417e87fd1c2a4294853830f066e0cd483e8bc719ba095c0c14b03836640fc01f86530c9e0bd418382fd0ffa4294a5590a7061e047483e90a9216e1d84a6a8209074e095c8558f63006605cc9b347fda07e0bd418390a5216a52ac08e91c70ffa106c3fb8afba69242aa577caef054e0a848474aefa13a0a648584a2b9f8e3f5414d8fc492e339a409f84b71cf10c560f28072827f39a44b8813f1cde1c340f088990562506c636819928b104fe2ef8c6d062a2f24282813f27063e7a4b8cbc9062b39a418a8a2b1cde036c4b88c6c94570c540f18b0c862b1c345c782b118da0d140b6870d0efe4354586830105fe0c5444f497183aa2c32263c1531a550c5626d83db23c606647bd926b17920c5426385031cd1131e6cc8d4d051a0a1c3bf90a2862b366470b84db145a28ac284854b1cf206e41a280f1266a3534146812305960db4143831522d109de0f08276898b131c26289708993232c3e2873f0992477a571c54f03712b7e25f817a85db0bb4049803503712b360e5853b251d2af60ef807295673c5c98c4833827e14140c4451d8cde20ca1c9c51d07252aa637d92e28fdf1fbc4274a999f6606e253fc33906f527561ed8017003a039a4e9c1990ac2231e25494e088f71ba423d43cb918e205a0b8c3cb024a05d40bb871302e1261e288835b031123ee178830a91eb0ddc44e927e9193074c318403d807a37ca463d25d284522de0a88345118d227e0a58c948ec7077c2e3403d95c600f40ef81d503c62e5461e8cbf1bd100f601e8df1096e378201ec73d0e1a00f45ca88991bd23e743698762807b37846e38345056230f4386806f13a6275401e8de924ce53fa01ec1990a9e052c0dc93f1094e4f1427f940b0fc21df401e841f020a1d848ee48999d6e1dce00c877c823f150422b811e8ecb03242a881991c8606e23b1caa51bc11d66337875887df14341f74711888a1a122d7c1f703e60c9a249c5af09251b7636e9107047a3eb236ec1f904923eb232cc1d307b518ee06d810e8b631cec9528d2c8b0b056409a861a81c3057407043d386b24e42062c3392545006675b80c507a600622acc199039503160628019058e078413b84531d6e1de428580fd02165094a17817f0ab2057c2d8858500e6318c61c83390de601cc63b807318f6315c32392688b0b19640f08eb70ef216c413b8019018a042ca1282c70b0a39c473b93bf0c7635241bc8ca70a4516162c2863b86664bc22d8d42f284a078469445859d2a3a6c163947f1119156609e8184818b006416381e104ee114c75b87790a1619642b1855901fa042ca12942f018a05fe0ad93a0818b04f40c181850666057c0628d291c490316039817f018a311c6298c3309f217c4323932a8ab3006475b83d38ef20b921abc62104e609d40c1417f9bfa043c62240c59c22043c627402b85a22b4a00dcd690562306200cc02b1d6e1de428581e10a9619642af813d003206e49f08199003603140bf835728ae4c149bd94dd0c7647ea062c13d03c25094a17945f1a52520406282d31ab1031667882b11805006e09e81e10ac6019400d942528be031416a8e11189e043c71940c587a62fe200dc13d03c2142c00d835728ae514c98294dd11da23d200cc13d00563adc3bc850b03c2196413b80191ea24dec0ae818502023ecc1ed80c502ff07842c285b1151500660f08eb70ef200ac09e8019284a50bca2f80c728de05fca408d5900563adc3bc82cb05a632c20bfceb70ef204f40f0801928be1964a178621018e5094a3782770902142c2a580c7020204f4a3681850306517c079855f03520c0417982fd02fe47cc29b8cc70ab208d200cc50b03c23adc13b854b0ef200ac00c813d0cb2044c1ab945728a64c147cf94dd02b20084476863b8c760ac4481463ba91625922d8c1e129020ac4678458585b22c9c210c2b115390f4e666810f19850066060801928ae044e0be80c580ca006e55382d515e5006605280c1018a067400e801b0032003409e855f093a)) (q (ReplayFast.packedGroup 6 0xb82096c0270bb204bc0fc8f5d047a04b20fcc02700460a847e080050a4904be013802305423f0403ec03304b9001601182a1004e0014014803305f601f4150829b04ce07e203ec2a1053609ac7b1400580460a6c01380050b0e1764097906520fa095412b8307214e01f47b1412f800a17642c3802703f6084c013802305360a84002820f0bb207ec02685d5045216d47e0906120ea096c5ab8265017a41bc359812e84cb20bc3d2807102e60972107c5d50bb208a42da820f03f609947e0900d20c241d4078805b27d610d4222906f0d2a101405e841b105221f442a860108d21c342b190790d621e12132c5d90b0e084e132825321020c1c017908a841f17642c3906504d641f40fc8255060e429c03ec02f21690016114802305420a6c013807d000a083c8328fc704d641f40fc8255060e429c85a87130e9e06cc81f420f80fa001411485b500460a84107825304063f0c80785ff007e029407888790196209c5e4420f804e01f400281fb045216d401182a11f82403483080f104b62d5c107838d083621f42fe868905c9083e7e085b50c9606cc2fe903910fa05cc3d1800080fb08a403e85b500460a6c0139225042621e4413820e85f73f0412ec1b32071084e11485b50bfe17f4325838d105e1e94109906520fa095418390a70e2642d2109c22927fe07ea101c26504a642043898307211507ee0fd8f5f04a63d720fdc25d04ce418203ec5b50fba2c743ef4005845207ec03e85b500460a8414d802703f209ac133827104063f045ab8403071a06cc412882b083640e43ed87b310fa084c10885ff000a4942135d0651f8e09ac18390a7036642d40c0903e83f708a42da802305420a6c01382bb057a04b40fc82fb0bfa21e4413838d0806101410181fb1f8e040485642fb8d121a5417d82671f8241bc83c80ff11290bee80990b3215242b481487108407099c7e0900d006a03fc97441f99eba3d8c7a782651ece0c1c0d98f711eb206063898044825b013c9eb804f0b6a17f43259427092501f62ec83bf005216d41e481eb0c9644ca022c0330b6a01140c08203083619242c3887d0bf1010e11d8ce6805f1c4c2da802904a200bc1c686530c961b6444d8600805f20ac20d87b510fa1b643248600804700bc84b85b500460edc013804320c50116019820e8087010c1828033207900be01183b7004e418c2e8922904520114849802f1ec2109c58182572136423c83d85ab0d2e17642fe8877060e0bd43ed87c1214242443659230805f0114849802720c600bc18390a0808b009c17e9062805f009c83192290452008c1db802f20f6094c12c908f21361a5c3898601060a21e443e903d0f621e8c0128173172900be0139063245208a401183b7009e00bc81e802502e601c43cf807d023a0852017c027060a418a011c02720c600bc7b0812d004608a4134825304ca426c83d909303f2425c182804521421c4c81e817305ea424408e8622808b011417d903d21220c860128173023a093e9b082150f5d07e6096802720c6008c134909b005e16ac7b083bf0052010e1828307049e40f2011c02f1ec2009c8319229212e16d401480232136171408682091f8a010c183840b207a42840fc87f68047009c8318305005e3d8401390632452425c1df80290b6a40f41908fc5004607e618381f921410c8691490970b6a52fc127d0a1041e07e617a82fd21221e44849412d805e3d8401390630c822bbc8478a2b025a0434914909b212e0c1417e83bf049e40f4849818302e62d52096c64115de28ac0d98229004e418c18390a10b6600bc7b0903d004a0bd417e9091212604743658173025a1ebc3db82150b0641ec36d82590ff901f617a9090805f009c83186410072109c84d85ab005e2bbc8478a2b0d2e0c1c850807d0452095c135907b2126176438985fb10ee21e43ed8827223a404407780530ca2024c55281b308063ad481e87f7212d01f618390a115de28ac213909b2452425c17a830505fa424481e90930d9600cc389879104061fdc1dd840321320404328402f804e418c213909b0b5600e458182670b9e1744850909700fa3f1417a830505fa00ba03ec0ff27820264065816d027a100c81e87f700662c3a013c2a5053e0aa48478fc5004e3d8407f807d014f09c4170407d853e0aa47e2807d0062108a03ec29f05523f1421181f916ae0a7c0138f6105523f14152908f0b6e190409283e50f9e1f543eb87d90fb61ecc20d885d06ae2c5c123807d076e029c58c85fc814f0edc14f80271ec216dc320864b0d2a0e3484c83d9163501f607f80350a4a097483d807d0126012c029805526120f6c186836b212901f612e907b006a05b403e83f1014e0294808805126120c341879091212a0c840e4836a87e34d840939091023600140fb80212612169418682f086af16dc14f82a5211e0aa47e280271ec207e45ab83e50fae106c07f80350c8209d46018b8f012a3ecc9c480572022144483d8357045a0fc4357909e971f0a7c0138f610b6e07e432083b707be0f8c5c79099080a0e32601c03501324eec1db83df01962e3c5e4c40307190f9607f8035040246f4114824720f6426c0fe805709ca057c04a83e5030d2c662e985d9250a41ea117d41d04ea0f7c5528098825f041c1724027853e0aa47e282a50c8208bc5e481b3163205cc84980270602) (q (ReplayFast.packedGroup 6 0xc34178811b025500be30085fb0782174c2ec8f5d03f600bc83040038082041c20f83d7019641c40db81b30156029481c805d201a0edc1ec8f5d02e60094128804d00e21e843d8813080030024002802305420a6c00090ab1f9e432c18390e71db2438c389800321c2041c0d9904505ea42ec08e803f21d21b14173822904ce1dc40b98f68807f0c3c841825305c1000e1508fcf03660a6c85582a11f9e3b648718695007e0c1c87390cb0e2616cc822800304120bd42c690bb0d9604740228f69005e420c2ec823b00950116128804680070a847e7829b21563b64871822904ce094c7b4804521050006004802305420a6c0139229060a0c1c11482f500063f1c85390b5207e42942d986cb023a000485680a3215e09bc12c8f6320fa05cc012824e8147047436585b304521a5438980471ec6095c83e85d900970c3c2fd82eb246621e2023c7130145000602392290452107c1eb923b0fe242bc1db8f630e261b6c0b980010f462282001c5d105ea48a41148307060a0a84581826904a6012c00180a71e9e3f2c7e98fd71f7a3f240698fc2800743ac86690bd21e2000c823908501a70c3c3898173023a1dc2053c41f074d012e914825304d2174458182f504520c140259049217e3db48678321210d012e91482530ba22c0c17a8229060e0c1434a804b03f6080c81d907f2102028e1e0860102e6009403ec11d10f21ec4093404b8d2a16ac11485d9008a3d9c7b88f650e26010e021935c808b133443b87db050e07aa004c00500460a8414d802705fa00242d58edd20ca3f04836804100fa012c837841f019606dc0d481b3015602948068045042608a412d90610bb20aec0f587df10ba01741db85fd0bfe1a24345870d20f241d4221877c80bb0e843979523114e128424d84d70d661142025c07d0096029c7ae404b8d2a01f42d583c10096403405180d320c204a483a805d05c904a62ea85fd10ee1f6c15e81ea81a7096c09740a3845204ba025c063019a028c026804a80fb16ac07f80f1020e3d74806906f0146013434a804b809641d415f843723d204a4069404b9eba40341e0804b20c2096c171805d8d6241e2025c5d9047a17f479a9224801318ac00482fd20ca3f048388273009641bc17f805d009e01f4078900d01460aec09c82e2825b1a3409641398d121abc83a812d8bb610dc0698673025320543d6407d82520b9a019c041071e4772002c0230536009c002803305fa4194838827302520b8a025c6c3027100ce03e8063000a008c013812d16ae41c40258183207205cc14d906500520e0c01982f920ce047455a8181830240342eb906104720852019c38b207205cc1508fc100660a6c8328bdb0c9204a45eb404b804e04b401182a1009506060f680a3009a172a096c07d000a008c150812d1fa606cc18390f9219e00a4824817303020bd485f41818b6a0602096c07d005216d401182a105360c140fc8fcb1f7a05cc18382f51fae3f249e1811d025907e618280290b6a0434183826905ea429c81f90b5214a05cc0c0c11d24a604b6329936680fb001401182a10536009c004812d00fa3d8c7a78ed91ed901f621390cf060e43e418282f5209201f485f412d804e3d74013800520e2008c14d906505423f0413a80ff05ce0014013907100460a6c83281298d8241e2004c2fd20ca3f047ae82710a49001601182a10536009c00283bf077604a4004804585fa41947e08f5d008a029a094c305009706cc7e04009800a0efc1db802305420a6c013800920723d648218fbd207e099c01c94db01fe026404a938905ea413c9b7805702ba1444820871320760cb411d830f1979010e3ed822903f617641878287042100260138023001200141dd83bf05423f04837829b20ca011444a9078806706dc25d4009806600141df83b70706008c150829b03da0c1c17a8009216a3dc48628fd704ce00e407f80951f66047404c804b203605b405192fd26c1002617a8033000a0efc1db838300460a8414d81ed00123d9c8538fcb2172099c01c80ff012a3ecc08e80990096405c0b680a30251002617a8033000a0eec1df83b70b6a008c150800900863d3c7e88fc904ce042c3c88099072205b432993c280871c4c01f804500fa3d94133809501324e2402b815d24ee1414021907e80fb00cc2da87910722194c586404581fe041c7b54009806600141dd83bf0b6a008c150829b0c823f1c7b190ad214a04043c8865108060e42002c0230536009c0029065060e0c1417e90b5207e06048534005800a008c004807c805f03fc02b84e5044a02540af924c80130a840048305060e0bf47de8fd703023f2a004c5eb0b6a0e2c1c181ed297e0c1417a82fd05c203fc0788107030604b41f5802f01463d9c8669043217200a402680bd023a0022017c02f209e3dc40b9825116a900be38980451eb24104365802e825b406c8058181202d01f600285eb0716008c15080271f8204b4830812f201a07e403e82bf20d641d4a1d82e1063203fc0838b571eba41bc1f5825119a501f62f5820f0446178c03e420f8716002c00980570196041c83783eb080a362a03ec07d025e403483a820f080a41bc083821385ce1b1483c420f8b6a0e342ea868b0c56209420d885b10fa19c48f485f920f21d4c21b870d0efa1b1483741f98046009c00282a11f820324170412f81e2) (ReplayFast.packedGroup 6 0x21341758275148e28fc9d886fb0e6e4af44e6886302ce096c3c58369108a143429d94bb14060744332845b07510bae13a87750eee291c5208a3f27624af415ec86f10421c844d8429586824bb213ac503285509ce37f826284d728bc1c2940b04d509be347871c84d728bc1378a3b04d62494518827312b64cf425b8a3484e701bc1378a3b147209ac4928a3109ee4af4431925d2592272c39d816704e634b451a42738a061bfc8df426f946209ac49289e9003a005c137895b14721cdc4e5816706d209c63f180e7251909be1358925032a228c51c426b870a3c44517426980de3b42133c6e903f109962a38f7683f314140fc42638ab614248df425d81ce196212dc56102ce46fa12cc25905460a748b542599fea0a5c7f642579fba3fac14f9000825b189c09642558a121ddc396424f8cbe18bc32e858d0b924a5434142438a9615fa11cc145169908be95e84bf21e508a63339100844b08fc8aa421584f24ebc141421385a201f2101c8cf10964daa0dbc33706722dd209cc22d231d04c629e841523b904be37f83530261002603281391aca04bc6b781b716ee0d1400492b71ae500263a98213027235941018d1f183a00242c44213827235940978d6f158a08460f18072827306dc5bb82031a3e0194109809b068204e46b78211042a52948f74211827208446b742159ae61f8c5624213827235bc109821184223072109c065036e2ddc6b783450ac6080c68f8ac503aa1f8c3bf929e8423036c0398ac48407080c09c8d6e840706dc5bb82111aca13dc1018c1d067e4a4c3c6929b0f8e03ac25186d3024a217c4318b671aba48b4693856d07823502108c211040630740978ac500e635ba108cac503c6080c60e8d650272036c6b7420f82a61bcc69383b916cd080e56289a31342080c6ae81d51ef6066499b814b15c60bcc060933510d6048a101cac503aa04e410181b716ee35bc19f90d50f0a1dfc03286f302a643243b38d0d21a6083c1bf90a7102e206c29882df10024aa4867809b062608f45b3420f85720acc80b94432125080e09c8d6f0de6019456281d5036e2ddc19f8eed1dde13f40a98e8f00e2354c1d58857247907ee3bc9478836f06dc56241f9828a12e20fbd453005d07b61d5845505a219ac35087f5251507ae0a2847a836f268c4d08d5d03be060641882951a51059606e93a0827312dc6ae412f825e078c56241318a121dec49c412f958a01c4284826d258235ac6a5854b0dbe4d4c2408d731aa604ae33392431096233c094c73f0ead029e374952280e3029c0388019285e2b1c03880a7285e506c94b8129285e506c00c8eb70efa18c4546412995762b0478b88b9111a2b12036c06d1519049e22c86470e761c7433381218e5622e2036c06d1575046e0ad865881a7506c44c40a780e209dc0538d3d092e2ae2055c2e5216d01c603880ab1a7a034ca828ab881a701c46a1806500e22da406983171a7d034e03880ab101e34f2055c071014f2ae403880a71a6a4d5c69c40a780e201942b18d410c8e029c0558c0f1d1e34dc22c87cd0cd60b4434f888f017f47e444640ab814e01c46a086470a8a1a24201865f00e634fc87f87771a8602ac2408d370a4222e438e40ab80e201cc69f85090dbd029e55c807180e2141c2a5857b08a650bc34492970cbe2aec0328563014e0b443e640a7aa4a1a24a8e40a382ce344a03ed2a50ead01c6968942f158101b60878ac280d70774136405d86d252ea026c1f303e209ea025d23f0769011e1319434808b421c123906080871bf430287348083054c314403f802e007c0b591be80674564121914c805f056c0e983db03322a640c2402784423c3410f859b00160592011c063237500266b9836918390016002845b261d001669d84571a69000ea6187450d9e0c2a000c02700460a840008fc1000a41b40048b5705364194001906f005e03fc0788f5d201a01340d980c9207205cc012803300d601b412883b720e2170c97a4033836640e401281730f421e943d8885d26c2419c17c9077162a41c434a871307820944300402f804e008c15080011f820014836800916ae0a6c832802f0e1a000c76f8edd036e06a40d98033007e41c42e180410d9a1bb43f0853120f101063868041162a41e429892972a4602fa01fc70d0e2641dc83c85cd0d9a1bb43f0877f0ec241aa017c001004e008c14d906505423f040048b57000a41b4001906f1dbe3b740179067007e41c42d58695036e06a40d9803320720c2c366804520ea175402183c102e6009403e85f8808b3b7c76e86390e8a1d7c83c40438baa0b841148042807f009c011800900022d5c002906d053641941508fc1005e419c02081b3061600fc7ae83df04ea507404c84af271100fe81c811d05423f04020829b20ca018c0b9802503064d843d78181127624d432486e90e461c7c4979261017d00be001906f00820e1476f8edd03ee0bdc17c9039005e41c42e181b7035208bc0198f5d03061b3c0b985dd20ea1a3483c86c105ce2f9c30b84b7017d00be001906f0d2a0be483b85b305ee40e40fb8041070a3b7c76e81b7035200cc29b86cf008a00bc01f887702da05cc3ed8f5d09ca41842ec9225201a029402980cb0042024c090929707ba0f3c83c875d0f021d1433b93ea808b08a4170403f8d2a16cc81c802f10f221ec3d8880b0692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c9f9886523f21d2c92a86d3070a286c134c14b2941098e1348263143d09a601f826b03ba09a447e42bb89520e1c28280ac84d311541fa8a510756043c4b182692742033421d89b5109e20841ce899684d3136ca158a3e84cb11541fa83ab26d60eec21d409181220fa20eec8ed057600fc13489f1062607744aa821113f107764bc89f904d6077418a877913ea3dfc1dc85f313c2271427c845d0d2622bc90892f700d2247c13289ec862b07741c84313807e27e413489f113fe0c4c2d085a506410c4e3788955062a4c4448f4269807e27e41358313076a0e0c13483c8876b117c22b83b484d315044f2819904d10f264fc89ff0de21cfc27a93b2862700fc15d831304d50ee62d0859b0d062b32189c31312aa4cfc4fc4313862627844f683a98a0250aa189c97913f2116c4fe93f310ce217c34987e313890aee01f89f904d623b415d891f075227c41dc831287770b0415c82bf22890ee61c293c713c2116c1dc895503b2171a1dcc4f50ada218c07589ab01a24e5a189c26b007e23b415d891f075227c44fa845f13fa27d44fc84f506250ea64fc855b0a161e4c18a895502b600643854391a78a27b215dc8ed007e0aec4fa8391075227c21dad2b113c90ea624b89f9075225540ee87e113d90ea624b8151264e27fc3bc88bd13d90e464fa92b113ca0e149e389e113fa0f44032438f892e07743f042bb8b42007414888ed007e27e427e838f07222714379833f0752054c4d589f9138a1bcc344826b0b42166c00b82270d060aea1d4c689007e27e41358f7f13e2117c75c854313f90aee33586890aaa537c4f0918922ce3d241d5845d0576134421f4391871e1a2401f826b0b4200742cd8391076e537c4d582910d0619ac8c4828700c90e9e0ca892887231a2401f89f909fa23b44f08f7f13e20e9c1c88382874f09ac01f86891efe27c422f85a113f2166c4ff867f0f061cfc3338ed323ae23442448f9127f627921c8c7e311d90e3e476803f13f20e141c385eb0be2278404683ed0a0227b21c6c3691e550e0e99f895486af13fca154353870a0e1c28384910c290d261b4878b02ce327a01fc03f096e27b2189c543082e159a139c3850712154479f42698ac212a42a894e084bb0db494142598a563b020b5c259223e444c14c8fde82af056c00e801704b904be1069406819f0774960403f819e04bc49e803f025e055c2ad8ed113b500fe097815706920c4c067803f00324ae4536403f861a14242ad803f0df64ae449f412f82ae14242ad834906260654067826b04d204bc48d803f0df64a1c49f412f8a1204bc491830f11ad04be2d0859308060fd42a2812f1262196c093888d0c8e24fc45c87771e962ada097c8d7032a09cc0a78011002e1dec0b5812f092e2484487809708aa4e048f5824b1f6909a60ab82690ab63b441c28f11139909a60ab855b1da20d24189819504d616842cd82691d6e00643bd836f0cfe0d5c943835286af12a42ad854b0032538475b877b0b42164c1ab86490cba470c0d486670f2e28b21abc8dd284a26421a9c7770ef6298a134c3851d6e1ddc3bd8f110a8a292c0938a4084c7495447e415784c6033c4958349062609a44e88157032a47ac19a897f0ec623f21a4c263019e0d2449585090ac212a42a581990afa1ddca7043498ac23b4417d85b886431d142a58882862709ac1318963019e243440489650ab63b442d0859b04ee0064229896f0cfe0dbc33390dc84c709ac131831306420e147888a4686431c3439e854306a60d240ca8fa50642055c13489dc86930d4c008801f003a005c1a4896f10c649747d58269129d0d4e9f1814f0a861c341c28321069221948fc8f550da607e44af43498a8650642b5895708a63c2446c43218a861cf40ca91df27021f14075922b23f2218c948836506ce1d347aa856b0d9618ac14d85b308ae1b6c44086548627098c067826b121a0c842a1834928320c4c2b54349832a218c07581c101a2245a190c0cf1279098e067826305f612dc49343139242114c22f8edb1261098e067826b0b421694131873d0e8a232449f88830aa2248c08f891684c7158406785a10b4a29b449e87451da2276c7d588d11f22098c29f888284c709aca0c8a110ad6114c22f82631e122ca217dc15b27c50bc60b389d485d7039c1ed426384d6116c2298edb142105ae2488eda819f033c13582eb05e20bec39e846b02d60c4c1318151032a18fc45189b484c71cf44b184f704c64af2189c4a905d6033c2ad826b0a9653840c7850905e20bec39e855506260fd42a28127064225943bd886d11b10c8626484c510b10c4e25482eb019e156c135854b29c2063c28482f105f60e14189895f034e12d2189cca9031a0d043338313096e2902189c12f062625ea0b5c011003e007400b816b129e1bbc98843138a121dec924430f83c64b0217dc4b714950bc62d280cf0b421d14441854f149609ac06785a50b420bac3a288830a9e152c51f85a50b421d14441854f0a964ec439e92bd10c64974a1189b084c7218c92e94231299096e39f86670ead033e175825b032a228c06784b7147d033e284877710da12dc067425b84b612dc4af416b82da004400f801d002e05ac13182f1129e1cdc4b142f1832a32a4451833713a10bae25b8a4684eb240444688f284e30da400e801702ce09c212dc26b05d6) (ReplayFast.packedGroup 6 0xa8c7f382b7200d08a606881c083bb16842c981dc83f31bcc0a9885683bb197421440cf8a12033a0d1c917136e09044d6402f9f3e0d7401741578bea4bda01fc385071212342a4842a804708341649144803f09d40ab801f03f2068c0ee803f04d616842cd8271004609e44b188fd0fc6075433f8a590f0608a213ccf7f11b2075c1784023870a0e1c08782790a0e3dfc4799297090a07841f4802311ad09d60ab801f03f2068c0ee803f04ea043c13c8f7f29f6239213cc8fd04e6287a13ac157003e068c01f827513a23dfc472427582ae007c0fc81a303ba00fc138827512c63dfc46c427594fe20648fc827911fa075c94b8275120d09e67bf8273143e223452a427192023dfc5264157803e07e40d181dd04d613d4138829104f20af40ab856d10c62364075929311c90a4613881dd034600fc14882bd875227344938737148d0a4604581df08f23c82138c01f03f2068c01f826b04e2143c78a829103be0af2148c27907662422138c29111ae07e427a81dd04d6007c13c856d10c603ac1d9834524fe09c213cc45f120109c613c801f14be07e427a81dd04d6117c2b6886f104249ec4a681dd03f213d4135845f0ada21bc410927b04e22702148c27903f213d40ee801f03464cfc49e834504e60a440ea896512b24fdc437882106290a4613581dd034607e41398291068a4cfc27a8563003e00fc175845f0ada21bc41083130fc60c5693d894c86270bac13585a10b3619fc3c18f2f22010bae4b2855914c509ce064827284f307e40ee827903450af628794611e4109e62ef85430e7a0e147ce85c10da609e44af8a4b01231f8c2b2401f84d607740d181f9003e024415e8385120e1cf47ce86d304f2159215ec38524aa09049e38291057a1f8c99f890d12b213d4a59886f1042218c075834524fe0dfc4a182cf12990af692a84f5027e2614a59886f10420ff44e0429189ea1bc41d9927508ae28a2048c01f03f2068c0ee8291012224ac15e8385278e25fc92a8a1f05d629643f1810f12c50bae1a291ef059e26d215ec2910346024447e4291857a068a00fc1f90346077400f8291057b506c12088fc852302444e8892b09fa0e1453f881b10be54043698279147d0246a178090803f07e40d181dd04d613d400f82910ada21948fc89db0e7a150c3a586d306290a4622b88e524aa272213cc50127e9007e00f83a90ac9007e19c86f309ea0e14008801f070e007400b9255092a29fc40d881f10be3e4438d94b30bd60f9c7234091870a00441c380170a0e0d4c248809084c707640ad860283f300fc0d183a91485068e131803f03460774135878503f2290413c8a51141a1574533845f05224fca13cc263007e07740d1878503f228fc131803f03ba068c3c281f9148e09ac01f81dd0346098c3c281f91482117c86b8543057a159a0fcc03f04d60e1413c8a0914ba293452f845b0a864fcc432886f23f220847aa86d303f24b4c4984279807e09ac13c8a51141a299c22f93f30a860a4643291f90a46267a13cc54f04f200fca6f826b1eee24ac4908f3308b6474c24c8f4d093d09e601f94df070a0d142a782790e7a052c25d86d305220c048dc42919f3a3b8a13cc34514aa1c5c50842638ab612a42a5826304f20664a70427984c6158c0d1803f04f2259452e8a631a5e043c4688a211d7649fc4989425120109e6131803f04d609e45068a6912d2096c46788d110963aec921927f144a24dca12890284f316840d1859b04c619fc01f94df04d609e44ab896f08ba17c4333945123a2256424688d884f307742d081a30b36098c33f803f29be09e427c85f104220a441a2930d12110a4613588d70be2078487b8667121109e62b1810f1426280469788d11d7649fc490942511dd098e01f81a329be077413181e304f20d5c189427983c6152c2d0801d0b36164c00b87e311060bac148822706421d842bf8e8101fa03cc07c865b27c20c1417f8279046a026c4ba89811d8e25ea190c54b1106078c67f84db0dbe03f407980f927c20c1417f827902d61892131c54b003a005c131888301ce0bae0eb83db2606136c3b0857c84c7006401f83828347077401f82630642068c17580190707235c481928111b10bae3bc801d002e075c17541a38a9600fc2d085a506ae1d1444181a312060e0c2a585a50b421d14441895f0ac6043c15881e11245068e2a585a50b421d1444184a90ab653841ab83850712122c215827703460e3449b82b112190e364818383a502257a190d505092e156c254854b03c653843f081990627290c039895e85d715f426d82ea84c7098c503803f141a284439e83851f3a1b4c1348a0284c7098c189826b09e652cc43188451cbe0334075854107ea116c0ee803f07060c841c689d707224a4c4b4439182fe24dc39b8a66871b0e344b4816727410e360ca84bd13750c8627994b310c6211472f80cd0b4a164c19093a102fe136c0b3942b0dda291c18a8737124d0c8627994b310c64974697884526d6199472f80cd10de208443291f9071a01cc190438d8c760c864b7896b0a821cf43a58a7f0da60c821c1c263062609ac27994b310ca47e42a089070e7a1d2c369838504d21592190c385062a0e34134895e862b0e1413489cc862709ac131831304d6116c27981dd11ba15b44378821073a238a189c45b0626495451443138e7a)) (q (ReplayFast.packedGroup 6 0x399416884f90be21bcc22144bd82fe39a42668c630aca1f8c6e98d931cce12f495e886f10420dec985833719b21d8c5df44bd9436285c27984f71c8222ec5df417f8aca1cfc2668c6309be390425e84c31cc2131472e80dd02ca05fc0b38bbf08d6374a262c73f08b6505c431925d2846364a261c4cd18c607542618e63092e399c13b84c5177d12f626f8e41099a318c0ea84bd1cc213346318e8f1cba1cfc1be807d102e199c92e8e631a5e01ac73244bd8e7e133463184f306fa01f440f86651f220bac2b68e6308b612f226fc4cd18c6286c50a8a19142e50bc45d8e61177e0b7473344cd9cce133473084df1cd2150c9ca44df9cce133473084df1cc6364c168827889bf139473284df177e2af42b244e589be2efc50b8a1b106d137e2668e6109ee49fc0758863257a399a266c4cd1cc6137c732877b0cc61592266c4e5099a3992272c5191cd213942b245199cce1cec6c982138cd2084a272c5090eee21b226fc4cd1cc2036c0398564899b08442b244c58e76285450c84071cca0b74730856504da398c261c2d11b250b7639d84070a8613dc91c92bd24ea218c43286f50dee49748fc87570e3a16cc31382dc897f0cdc98d44bd8466397225acf91037d0c96957845e86470c8c192804a895f43b495744ad81a21472254cc9b0a32155a225c6670e76151432383f50e5620f445c874682af13ec0348156887f10fc745866b1b7510fe334943c876319ac34d41db8a16076c0ad818484af19ec1d8424b84560b7c9f68116847f10fc8bc8257053a44aa119c0dd0906113443885391a1d013e02785d927b108ae1c4844a844b08cc11f81fd044a464c115915a844b08b41124233a25e449412582331f0207f4886423f89523e8c11f8f9a895309149c94387870e0e24224801e8923181c2d34005800a353c6a284611a6d112e1c3801f0906112a152c2a50921128e000909c846f128c11b907305463f52251d06524263f1a22fc3b508bd07261469443016607221ddc73f050e4c8c9d343b987760ee214bc29705463fc224dc49b2249117e22f84a189420aa447c44a19fb60a7c7f444918922447a24fc73f032a4f7493f449ba2e60a747fd4493a34e0aa47fd4491a3320a7c8b542999fc6449414c911a891306547ad9292854b0a9489a829722f90a9614d93de8477138426f832a84630b1c8a182a505464022022c231008a4202118c231219e08b48384231846208ec8344485959a3c740e7447d8b32167a1cbc15d072d11e60ea81991ef649ac65081b888ef15ec2bf85090ef911c62a1888d08ca4dd20dec4490896199406681bd0eb511a69648fb126ed119e0cc933688bf0ed48919171053a3fda222c37d102e207c117d25d1f2208ba221c339242d10ee25692ae854310ec221911305423f7a221c2a9053e3fb221dd003226a0a748be43df88462d4421d41b787be06dc68e443f84ae0a84154911088770d0419a8b96886b06547a344298a1a1bec3ba9338805f1444017417ba5c205ea211c42316a62d445ae4423884632dc19f8ccc88470cdc5a88cbc883f498428683010e59106e0008fd5213a0a7483944178e821d0c93c8c9c882b486c4e7401d870e007c18a801d0cfa1142205c45b081d100e90d89d887e313d474d43eda90a1d321f4c8530cbd0f9e4068816879b191c382888c873f1cfc1bd8ca5079a207a138c3a104e20e7a1f2c3590c1d0f7e1a281b716c9027e04f802c87bb09ec019809a87af1ffc8e343cf8b7e1adc30e43c989a652e2091c1b3004206a409140bd880a02f21ddc8a91e0a0a648bc43b9915246421dac3b505460a9c14c9116876b0ecc7f082971fdd0ece14d82a51fb10ea615182a71e1d0e4609f8e16871b0d0c19c8bf68707129ca54401d802e007407142898aa21f9209fc13f1cf104b682a8f9502e645ea028c051025902f605e83bd10522154144412d8582027c096437f959e0b4458f43218ada150c9da41a38b5223da05fc54b0f3902ee00f80bb017e120c47140bf8b4216942cd8593017e238c0d187ba817f16842d2859b0b261eec05d8321138202fc4da801f070e0e2422486650e760dfc4dd8edb135a4fcc9c7886286ff150c27a925f1de9068e05d80bf136a068c4dd8edb135a118492a89ae834702fc4da80bb064227042a1801f07120e1c22486650d120e1477a88d11f224fa40d1929508c226ba05dc0bb017f0d5c4d840bb937e238c4db89b5003e0e241c380bb129a03748cf844b135a114c23b93f3017e26ba05dc8e3003e0e1405d9295135d02ee4db89b5137e238c05d89ad08ce4fcc05fc0bf10c902ee2a1801f071211f46928f09019a245c9f4886301d64e5a016c02d017509ce1ad92cc82f313f40bc40bd8b6a02f203dc27300f5095637d825481c3074c070435d9e7a007a1a9c681003d0c86779801e862b3c1c00f43138b5e1c22178c555098507960f287bc85d713cc7cc408d811a4b7215ec5472a3d0a468099443211d09e60ca85431f4d09d614382c9211d0936154829d22e1091e07880f7009108de15282a71f8104e62a68470806700cc09c8237046608ec8904033849a00cc11f824722a109368829103049a442209cc22b046204e2138c58f27710686a2181a084d71c8c47d41cd89c214f20d0c1cd03420a32120c241054a0aa47f28ff905823eea120c24122a6468c160902c8483) (ReplayFast.packedGroup 6 0x8243bd855b0636407c810850b06be0c6481142098d8a0b1c3448563086e11b4428885b0c2a078c038811101720aac3f3881906f1040e36286c10d7a1de43bd863f02060c1c18295230aca48a41f58305060e548c3448563063a08246c0840520660afc1609185248e458a202d229060e13bc81a9037206216cc20244efa4520afc1ba8029a30e00a48c1431d83c613ba104d229047a09446ff85f700d20f041df8ba922be46cc1a68208820718fc03286c50d821af435887790ef60b8434881030fc213bc18e8d810d1e0afc330837323091a3e8139035053e0dcc81546619b020afc1b98437230e00a4a17918326e24aac70c44ef999a32b466880730cde2fe47478cc4863b092418e902506e650bc88a82bf1b0e17dc6be431d8fc21a5218dcecf203e4084a67831d063613ba31fc0650d8a1af435882e10cc21a3c07a81030b1e4e9431f466185c21b1436086bd0d621a4408187e1198e1a5c1b986608d2f019434b91d9053e450234bc7e1049244fc34ac3c1285e37fa348c2e10d8a1a3e0f181108cc3462412491188b1b16342cb86608d1b03bc9db468b974a0cfc6e2401380264eaa296c52d26d91a1e049827e8d0715444e342098442087c2c6800b04111a06876876a8cff004c00680968cf71bfc1a792608cef21ac1ed467583260cb2339c1e31d0119c63a19299193a08641b545e989ae13642f4939a8cd31424436465b9b8a360c1068cc88cb30cdc654413f82a2043c1a29519027d03465488acb01a22bb232bcafd00d22aaa32ad2b7154518f65cf810f1751174ea248a848adf2dfc0878b868a7b174c6d54351aa2a22320acc74106a102be2a2871c8077142c2ad946726de060c0c3803b02b2156c22f80b509c602bc05981150ade14f431e80028ca30c1c57d441d883a3e1a258c4b1083b10743f0463f800243ea216ce3900e6314a086d229021a10b219ecbf9067a30ca31ccf171171012e025832c8bab3eac6978d1c885710b421585390ba9104620885d48c6318c4324864b1c2918c671a86531c2118ae45c925d24462b2a254caa700d22ba222cc4fb0df212a2225c459089512a633383ab095118a660482d118310ece0b383690e0e0eca313c6f306721c6a312cc8b05ae307a1aec01f01ba08ac1ae4623873a32aa2ffc39d15ad11be1658ad0880b101423745f38a9a324a2d0c81306cd0ade15b93d28b3f4afc90492ee89431174a8b43e587f61f921d9c5a10b3d0a9e3798339242a1c62114c22901a217cc3e441278a8a049a061c0c30bfd0a8e37383e4817b0a8c2504029805202f2151c2a707650936151824c8c2b1a4430a446783aa119a0a1c505028513e633c86750cfa007c2d3420f89fa083a0b8c4f902e1066e0ef819a878b3d141e2461d8eea2aa230bd255155907e627e81f8804f07cc0134615857e3afa307c0630db9182e0e9876483db375c6e88ddd03da35ea304cbd303da2e22303c2b114dd012e2ad92970cda012a11ccc93060208e2302c5af123117ce42583c6852b0d142f9927105290bc640b880d108a0bc41b382bf078d180617b82f92a45080e33782030eb1053617f86008273053409c46018602548a2ffc48f245d17f699883c787ea0f1a2fdcbed066e37da2fcc73f11aa3eaa2e9c2871ac510ce00f8483070d0fbe28186e50c161cb21e3c455078d022e0458611269e0fba0a2c35b0dd205120a1c1430271051696b814484cf174c56a41eb85f2171a0a2c6e9028a099c1ad81eb130e4be421944138716104a2f2c66f0406508a2f1c34129e9118637f834f0e65103e230840e8bbb0d0496c45db9b2e375c1068cdc8bb30cdc1a08cba86431cf419045d79b5e0a1c6b345d58c6619722e9c73f0425173e14d871c87df022c24a83ee8b6f22742db45cd866a3e0a2e5cdef19de08346d743938cde1d641c994228b931bfc34345c789de0cb22e2c2e92859062e0ae80770315130e19b84c289df13bc02fc5e500bd170e39f82131b5912163698dcf23bd073e32f82d7291901860af834d0e0e4d2c1b4859f03b2073c24280dd003e01822dfc66b27cd022639e80888b6f0b4c38a45b5859616ae1698cb28b532b4c1658ac28b4b11cc9a04149866e4b840a445a185e60cc22cfc70706d23b221cac55f24363b4441b42598d6e1a9412c8394803b0e2400e4599869e1dd421986050c1621fc94c82ee8b27483c95e427b802a07cc00781f123ea09ec16f80928b134a649a8458789821f2a1a8c7430c110c7e3c5853b0395085e2918ca7248904d601e80d9866e4c540a4408985a2191c1f6406183b2518426b8bb706a202240af926b260a04d40b0821700420c7c06c80608b07206c267931e82af055c034879b107515b62c1856d1cfe19a46cd45839b4e3a622b6c66f0cce36822aec67d046506f60ca873f0379155e0d08000882f105c3804547a1da4d421aac4f50a861cf41bc88191036207c8fc885f1f221d3438d86950acd011e28883550e660624023832e8a834e2c40845318df20eea292c001255914865258a4900411476045932e8a330a1c25144e5a452117a26fc369082e1e2a1f3c1ab07ce0e72266c22500650c0e32b8302898b13b426d83590c261cca261c4f706f611ac289889082ff05fc70644bd8a96075c2bf417f899a318c0bf8e690aca07543f18dd31b2612f4730854b2a0a50bc9a98e631c82))) (q (q (ReplayFast.packedGroup 6 0x2fb46468eb30a9615ec26c84db1952127c19985c50bf5031e0f18b2c809303a402481db0092066407492d100521de407a82bd030a031c24b8564818f152c2bd81c309b615947bd811901aa097406381630a410af624587e12512159207ac0f50092066407492d10a9600a43bc855b118e0af42458497058315940c2c54b03090af639d854b0fc215ec26d92c5119647e42b28f7b02320974064816302fe4cd49bb899284e306cc15e40f580921de407a8a6b14da2cc424b8f7b0dbe091499a84db0407058c12e40f58092066407492d10a9600a43bc855b0de2231c07a84971d1e3dec36f811909b6032412e8163266a28dc4de8a0f0406289a07ac0e9057e15c407a418582960af40dc40f58de22a1c69788cd10be159479c87d2809303a496880290ef203d413b850b027a4aec3b6848b08fe1aec0c2818328da0dbc694801f02ba0bf402482a505623052024c55b052609c4024947081eb03a4014877901ea0ac4160849702321f84064831798fa1cec69788cb182a05fc8fc9376858303a43bc82b1154603a414f42ab8e76101c5a0429f8de2181c6978565119a13fc44f885f0da61f4a07ac00901ea07fc0398b49068a34bc469882106f20b2c61741ff81f6071e18b8b4881f74a0454340f5992201cc59840f18a8a05fa074c57704ee075c07481e30ef203c407a9281154503d639d840681e3078c54481e314de29c407a82cb14e503a63bc81e3150e0d145508b3102a25462014c7790ef61ac4362802903fe03a407d827713ee0e1c5d481c715ea03c4122c54b08f2136c36f41c795ea0b7c6668d8700ca4b44702944306e201a416040fb8ef607fc074802901f62bd2074c1ff00521b1436086bd0ef209dc2a580e903ae06643f08ba3038e0b7c07880d50372019414682ff060a08fc1a38cc6838f09dc0eb87e101a22e8c0e3824505c1092614382c2848b01942a5857b09b2091412440e98d8a07fc01480e901f61f8411ec073189503a60ff80290d7a1ac4074823d04ff158c29a425398aa043c70b42518c7a2cea11ec54b271a06bc2d241db8a16076c17f934283ff00a435886c5070e1b0435e87790ef6158c13b854b03fe08f468181d7033203442bd81c709b2094416f80f11d1e03540dc828d060a0bfc129827f07be4d2c23c427f847e026c3e68d3f0f5201a47d04253926611e2128cb2f047a075c1288b2c848b0ccc1b69443048a000412994bd0366106a128c0cd058e0df440c91f9102e4974422873b15a62b0c1c9937716224e345844245865a0bd413f423d84ee0334163824505be50bc36f84d909b613c411e8bef053e323a11ec0f1019a0b1c128823d0e760aaa160c2871f1d0aae1be8817103603ac92e92a907321d546028c5d099e0d04a72423d991a396467a8069047909465c38bed16ba2dd4128837906660f7c1b8943f1ef1094639d8817103249748fc942326ee2f443418bc4848b0b1c12841ff8a961b1413b80290d821af4163877903fe075c0cc87e1048a0b7c07880d503720a3418282ff05560b041a2823f1abd0b065b08b79068608fa155c2ab258a234c410837906860d145ac42ab80120aac1a2823e85572d7c1a191ee848b091413b81d70fc203445ee834505c209261b69443069643348678f6721a20f040008070848b0b1c3e141ff8d8a0b1c3bc81ff05be09220ffc6c500521de40ff82e101f61f840398c7c83ff0b1c37882e101f650bc36f87e109e209141a181ff242d03462a581d719fe136c2bd40298d8a1ac43bc877b00520b7c1558af5038609dc2b18af715f2034453b41c38a96075c67e857a81a32a440878151258a2bac46892ab1d7603440e142ab80520b7c36282ab057f1f842b242ab8d8a00a416f82c70ef21dec0eb8251049309dc12480f51c9909461288a9e853f498c1cc425195662cba124caa30b622a820bdc4fd068a05440bd40f5916e16c454340298d8a1b0435e86b10ef21dec01480f4847b0d040a8837d10364aa456f947c81eb03d417041038206113a104caf715f22a444448a7681eb03d42b181e302220304146823d0412026c0008f6e848b01cc5ff423d9f6e3df47dc8f571f260afc14f87cc84131b7c0f1811101820a34a1787e109b64e840ff83711ea6368a0ffc0730bee315a081c44d09ae14a42bd40298d8a1ac43bc802905c203d62ad854b03c61b7c08884d309ae03d406080c90352113c2c7859108023dd2014c02905c1017e2e98a6e8053017c36286c10d7a00a404d81e302221f84a1780c7018203240ff83a1051a040c1de90ea8207473489d829f230500a602f86c10d621de43bd80291e5a450412291b702064702014d42f00be1b1436086bd0d621dec13b81e30dbe04443f084d709b6031c06080c9089e4e841d0828d005240cc8e78209227900a6060828d0192078c2b180290d1e40c41de8070805310dc01482bf1b1a3094034856e8413461414f82bf0321017e36286bd00be0b8404d81e30222152c060828d241a04443f080c9018e07fc1e083bf20de0e848c0829f239507fe0f187e119a9017e170824904a21b0435887790ef6017c796912d226e040e18c81ff1a020d7a02fc24904a21b14360877b0206183c7859025224e017c11e814d041108f615f911522620c6443042099b1e17dc0348277170d017e2ad850727aa13ac02f41038492094411e81030782) (ReplayFast.packedGroup 6 0xe1ca1781e3014606640e58185007a0cdc0bf94f9118a20842b68378814700a4024838703c601f43be865f0ea6113432994f90b9e22e4075927f18ed01f61c381e30a96012401487770a124c741a98477061e120432f807d0c1201c4051843716f1028e39e84b7031a028c323888d0b4a22e492e8d5f024e496468a40a388a635344c78d45020a11640518478831b06341a88405183d06366a68c11031a3512304c07d0a96078c23b84810a120c3c1a9931d096e182430cc17f17ba049c5e546098c920b5c32f84b70c12169485880fd06da4c0a304c17f06a231f40938c6e80fb12dc03e8d588b4b0d3c0b386ff29824d2c0d9847880fb12dc2a581e308ee120439e807d0adb0b2c6d0407d9d3215b403e42bf98ee49fc15f87c4870f152c02480290ac6148444c85a5070e15dc0d781d7034a1824538805f14de0b5c1d0887328e918260d681d70c12185616b86490ba60d141c0881923f21d24369860faa4615922e9c8a5153d10664528c1a870f169402480290a4222643be85d314e22a1426e82d70c9206640e58a7506725224a25856486af06642a5855b06ae13fc0a58419070e06e22f7c1470371174e2d28049005217bc0cc85d300e20edc2b283e90309174e2e9865f07d215922e9c6490ba517be2d28521009200a42f7860995864a0454645ef8bde181e3248565029612c42e745ef8cbe16fc2e9c5650b9f052ca238301298116fe323864918220ac46a445a58052148444c8a83005214843be855b120223fc5939281153a075c0cc856509fe052c20c876127e1164660c92811ad10fa62a5814b281653643f043a18ab60fdc2d283e90c5e0e84319418d832a199c0c6457186a22a32294c2d71565148625b856489df0e2c41f91f9197113763038a84897f2dd41588b3488db059c1b6444f968a0ac45f3444d9cea319c3bb82b11ce110de5b6812716d51016608812718250fae25f92c8815f191c05743bd95ba049c56d439383e2117a1a3cd2f187d012602481e100524c7444c404987260d1c02483eb077a1ddc200c1d70ab217ec6fb819906f6205c40d884525522cb4a178e8f1cb23a246db88470cd604949b5934d1ced0ef62a581990ab6231c01481d708ee099ca178e8f077a29ac72d810509f606e409280d91bf6059c1ed8dbb0e2210fc07e82d121650ef62008405102e0ef41be4405a4ba096a200c73f04263672133c26716610fae1c9804900523ab43bb8eb107331cfc7568db3165250bc74780cf1caa3a1c2f28e7287270d1c024839307321ddc1e0c3bf19190b0632582c0874313742f7439980920d1c1c98399077e32421ccc0290efa142402483470726152c1d08477073250bc187848102570efc62f8c6b025631ca1dfc15127020ef616b8008874300a41a381e30733546c4528aa0872700a46448ead0eee3ac439f8195099248ac1b38009050e36ca1a3c04900522fb43bb81ec8583490c3fa944483db2fc42848be9150e50bc18786df17762f1c240812b17a50126024870d00521df40048347072650bc10882c105ae076c27e8345063a156474781ed06f2206c40e885f1126549c7228e491b22192c2df431d98d6317c32585f108c61a8c9798897099620e41e1838b281631ea0edd42f0ac62f1c18e81da858350bc2b182c10332061474b4393805201241a3870d0efa156c07d81990aca0d5c27f814b08322b8c1c3c76125fe4fc21a3c1e303ae03ea18ece8f0c122eea160cc89021e39ca0edcbc7021e2d22024c00900921c3401481db03ae066494b82c1019212340ee934d048a046418dc2e305fe1862160c559150e2ca415ec34515fe2b94a9388b31042513a0edc02903b64a5c07d807319122d2462f83450be2093c639845d292230ba127c0c90a92271c127938c83b7078c07dc0fb154101263d58029809200a43bd82bd005201243bd81db18a2075c3f08e24857b125c57a41db8ef601243bc80291c7638e40ed8e1304ff019431c94f883b7122c71284ff0dbe2bd2014c0490ef200a42b181db04a6075c6818199030a38a20edc48b03b631540eb8ca283b7084457c4029809200a413b81e10916125c0ed827e822f1bac6294029809200a43bc8117092e078c08c87e10192019411e8f7b1d1e034400f836d02c60c6c4fd9334822f045c15e81991a06075c160431b83ae1f8496288cb057f47e4a7c817e857b075c24582be822f01243bc8208818f4ddc165948480931de43bd8049018e045c59784970fc23a7208bc7790ef6078c59740c7818e01243bd811704ee122c24b847f04ee114c138c73b16222c2456183f50a8a4ddc32988c3108610341c58f110ac9045e15e92d1018e1cec02480290ef21dec08b8271092e3a3c7bd86df0232007c26d80c904ba058c99a8a23141628cc2f289b885232ee45e88b870bca2f12138c117057a4b44138848b03320b02138c1c3019a0af402480290ef62b0c56985a9050e0a4208bc2bd25a2031c02480290ef6045c3f0848b092e1aec138854b0ca208dc56141178aca125c36f8119022e134c06480cd17b231e49df855b07321f148fc871d052600046ad42bd80921dec0eb81e3153e16a455940f5a45647e42e78366818f01243bd80c701ea09da063c0490ef61de47598029018e0af407a92d11cb22cb474781191d1203246db8e7706331cfc2f242bd81d203d624b8b2c81d3)) (q (ReplayFast.packedGroup 6 0x19041768703085e02641fc849123a90bb6386805e80b3015402c9206846b1c3410ac753039507de0eb870d0a96006c00992d10ef9004e0cc8013002e0bb20e5c19903ae152c00d855b0efa231c96881b30026142c0ad813d03ed06ce0cc854b0ab6231c0eb801b092e1b7c0e184d909b603bc0b9c25d08f206e417f934a80270664176801300160054029867681a34c4c0684105974e1dec5d440d186f6160c65240a78e764ddc0bf404786b6172417c804680974c0c07c80d080530c1c152401b8052006c082804b014e05cc3bb80191c66084425687e3189d05ce00d8029014e15bc25b8e22815f2eb45d58b9f1742112c5d140a78096078c2a5801b0052029c0578777096e11dc22984811c4e048639e8e2902fe048470c40af8036019401481050096029c318865f03c6152c199855b11321df405781b3297a173c18283a71ef61f8c2508423042a05cc3b080d101fa4c0a0b9c0b908c504e61088e24815f50bc0f1856304a206640c28ba2814f078c187942503ba4d5c28481cb046a0d5c194404b8096006c0148af28097012c0eb801b014e1ddc0578563098d02be02585750aee041400d8029035a06940d781e10a96156c03283a114ee2bdc57686490aca1c0c2088ae908ba3ebc0b9905e814f00a43be804b035a029c2b2404b820a006c09c804b0eee0ccc1c3855914ee548457a404b8096006c0148af915e62bac0578af68367019419986310cbe53040d98fd48273006c0148af30096006c2b181390eee131a09cc04b00362bdc57c8aeb015f18ac05741218cce0484057404b80961ddc01481388327000438e4139896e152c258847680970414199801b00521df42d287070aca129c27f942b0c0204e41f4804b033a23a40c945a58052006c2d2810511321752256c4ad174d1756a908a768b4b006c57a44ad867e00f2250c16d10460cec6e44459967601cc5d443ff9f562e321c3c50b268508fe95c8c88820f17546b84105803600a40828777020e078ca17823f1c66084462781991c464d5c0c2423f820e50bc0f181050eee006c014823f26ae0e1c0cc8184870f078c9ab8019085a08d42b68647070e173a11fc107020a1ddc00d802903c600642a5855b00ca0e9c0cc8e8f003e072c32f8631047e06cc00f8f7b17465304179819f13d64cd211fc1b905fe3cdc257823e874f0d5c7124329a85e078c127832886af0844625432998a2381470e8151074e361a11acba904222cea083c107020a055e2b281198332075c1f48356820f006c0148af3020a00643bb801b023206bc0834119820a1ddc00d8029046a15dc2ba81ad034a00642a5856300ca2bdc5488af514ee131c324815107422bb40ab8ae90232117416384a107fe15920abd1ff0ac9046657a84fd15d211740ab8aa70aca0464a234235820a1ddc00d823484fb0e9c56542358032041e032856315ee29dc30384c6820b006c0828029046a041c7478e1b285e380c71b877d019e384418c8d84846b006c01481051c6e313c71a873b0efa1424083942f0dbe380c22984811c360eac2568d84820f00a4082801b15e504162a5801b0052116419481d70ade1ca423b860906a61694083810503e607c413e82348c1300a4194856f08b2006c2d282e503ae152c23b88ab069e0bf4032837306da0a922d2c459065206640eb854b05fe06e211ac23512ed15be014877c88c7106c77b8dde84a7094c71d432988b200a43be87270652078c0d6860e8653006c22c80290efa0ca42a5847711560194231856f21b50ca601484590efa006c19443a99e4e0ea4765432980ca152c23b856f06b20bf417f84630372436c32f8329091a0b9c0b5456f869e0dba231c6310c92118a22cc56f08b2006c014877d03ae14249a1854b08ee274c0cc80650c1216940d98633019e041431894c1123918ce57b8a770c925302304c5090ab6197c20880cf0ac916960eb81990a96019411f944308da0f6a2b7c37108b115b67098211188d131e29a8af4896312342b24463891a2bda11fc1b9060a08fa22cc0290efa12dc86481e30ac910462538410883b2e7c3818b9c870f197c258830908390466180830723cd0446263881b14fd0226379933a80fb0bfc17b832a8093192416b92452a161454a78401b809200a41c381e300fa226400d811101121234064935703ba072c08c84bf058e118c20c408983c604440388899285e197c22c8199030a064404482d185a206340bf4089a77e02246a4445983c616fc25f85cf08b2118e1088c1488b3306c1a88d48822322640f1845926ae077412781cb02222f641088b408223078c24680c9022203349ab942f08c608441a28c6f18ae11742f89491184d118e16b947518f11166a1781e3014606640c2843782fe151410b40a385ae2264a17856301460c6c21b8211089b063459e4437a9f222e4406873d168e0654a4b856e879b08445ec431b978a084459f40a38cbe19240f185cf014506362f884630799028e0bf94f906a223144108c79068a513a00dc02900fa0e1ca1781e30146266c00d8199039606146ac40a3805201f444c838703c6028c24680c926ae077408c81cb031a113a0e5c0c903c6123408c942f0332091418d934c831b0b1c4528c7681470124014807d11321df41c381e301462f9c2278bc30332072ca7c803d21b2231419c92ca81470124014807d0efa) (q (ReplayFast.packedGroup 6 0x40e1658db081ff006c028806b0efa03b40358211285e078c028854b003631dc06fc4ff0296037a076d42f03c6152c0cc8e8f01261f8c00f8a5b1ca600f445a84fb26b20362069c06b03c60144001854b0036034c07687770a1211dc960810b1cf6073c00440ed81fe03b400d800300a201ac1e080d281ff01aca1781e300a2000c2a5801b033203fc3bb84771cb6040407c84fb03724e84092816701b237ea07fc01b00d603b4001805101a605b420081ca81db006c001805100d6034c1a284fd012601ac108942f03c6014400d806318be00242f882d7063a0e04127881b18e64c5c4c440dfa6ae0982069c0d31d5a1ddc75840d384223224049c34503c6152c031819906f6206c95481750f1e04940a781b901de0f6a035c54b0036158c03587770032034c0498a8509ba017c5378575035a0654a748a750e0e01642b2409381be034c0358777012600ae01585d28127006c031806b0eee034c06f809301d34a04546861502961592049cb2d1542524c0bd4059a40a47fc02c809281bf0144069806b00321ddc06bca83153a4a0459340d382ae01aa062c587117100be967802f24360db2052d2cf1f7e0db2017c15b093a00bc06f8132813f482c1b7813d026101ae06980518ef21dec001805103c2071c0e58e9d056231f2028c06b092e078c3f080510ef21dec00181cb18fa08446b8819507ce36e203cc54b03ae340c009406b80061dec3bc81cb15462cbc3bc8e4c80a31de43bd80031d662fc49408c91036607da01acc5f18e631ac64482d70581000e3a98003006a0d4c0f1854b00361df423b810b0202123432f8051010204f41ad81e50b2a16740f981f10a3a00ec1ee405180d600d400187530a96078c23b8481091a197c00d810b0efa12dc03c836f013e1cec05280c500a2436c2358d1b1a25031613392b90079029663b82670809027e03c8003006a1d4c2a581e308ee1234240877d00d650bc0f6812b047e00f203cc06b006a000c3a9854b03c611dc246801b01f204043be85090dfe0d3c06583710cbe436c7e69019013e41aa028cb6b16da049c5b940358006078c3bd80c500d6125c13b875301d21cec36f942f0a96006c01a82c70d621af407b82df01fe040c33f8371051a01e41af83df286e46bc7fe91ab22ae40bc02891ac80f3136c26c807d037214b4148841905420bf417a94c4806b0314035877b0006125c36f84db09ae078c13b875301d21f84a17854b0036156c052836f020e035c14680ed006a03bc11581030cca1a9c355812924820ccc0db83df054a01e413d82f5024503b606b828d0ea6045402980ed006e069c09b8305118e00840b5899c820f1d4c03580a506de03143bd8003092e1b7c26981e304ee03a439d87e1285e152c00d855b215205f40648293277e041c465924123f2064c0db41078ea6041c92c81a9859635e20bec01f0e7605f46f19259119649048fc81b7066e4ddc5e2417d822a014c071817d006e503409b899d033b0f949f6417d822a014c0718037026e0c141f284e302d50296062806b0ef6000c24b86df09b6136426b81e304ee1d4c074873b0fc250bc2a5801b02c6029406b837100fa1dbc07680ef0206095c125866528721d5c1978333248103b639d8115037203340c78539089219943ab88d11d76070463c40a582c6136c26c8753003e029401a80c102fa4d2c01080570d5902963a9811500a602940dc819d01d905f6179834b012e015c1b8833081c74d3429c8e01014f003c14440a585ee0bfca16406b8006078c2a5801b042a1d4c0358477009603e423693a0810b09dc07c811a80ab1cfc1b340038ea6029c0ff82350352156c00d854b0a1607843be944d25760dbc33682770c3e04f42c2835b0cbe138427584ed00aa000c0dc8539033a032c042889501c61144a71847d04d60f72042c2a109c6021417380a481970c1c13840a5812a05f401c8ff523320aa488f4003806a032c8ee80a50da218dca61800304e3109c39941a9814e04f40538277003608d40d4849d07c601fc043808f076e007c3a9877d03fe07848fb802986de0784285861f0b0a0d6c32f807105ce13b4a3880290e6506a6053813d03fe1d4c053823506e2007c098c77d03c247dc94b82770a16152c00d88950c3e12dc2c2835b09c213b402a8a7d026214e40d4819d08620a3431a822704e24e243fc82a312a109c601c808502d60f3c1ee41318a96156c0dc803502621fe40f885a30005099e16b8649233108d6053827708a603143bd848b08fe09c459641ff814e1d4c0ff87530ef6072a0ffc8c90ef906960d781a50741029e3a980a701a714843be40a7814e1dec0628a85018a1dec2d485d2814f034c00d854b03ae004c283857b07c64b44a269297076e01c43a9877d03fe4b2425b88cb23f2029a0ffc7530efa197c0ff83bd007907fe0b3846107b622543468307046d034e0eb854b0036004c96880c50ea6099c1cc40c58ea61c3406282772a0e034a0e3c2770a16152c00d8aa51e2248141ec93790e5d034e06281e10a161c343a9877d01a63e146948564818b031410881e3046a1c343a9877d092e1f8415580c5042208d40e340c5818a08d414f40c58ea6152c2ad81a5118e06bc2ba85770e1a1df411a801b0ac607fc39d80c50aca511ca7b9205029a1b4c18386e306e24b142d8840711960b1c30291f90e92) (ReplayFast.packedGroup 6 0x2a7c5978565158622f4a0586530992114c277403b80063adc5968c8d17da38e433183bf1d5900d62a5855b097a15f40eb819909b613fc46383db28861594079803f133a11e2015c02b0026000c2b180351d6e012c442803b00be0d1409f86548097004c2b281e300e60c5a01ac02b0026000c75b8009006a03ec01d40358cc61d44a1785630422045c01a8c908057000c01580030ab6152c25e857d03ae066446384d909b60f6c2b280f302e500fe0eb857d09b60f6c25e854b0cc603f4079865f072611e2015c1d72789004e0018eb7000619cc0158a77000600dc0098aed152205448778ae9007e09f4579403f8006012a01dcaf5006e0822015c52100562a1c01d8a6f032a29c41f38a72805700ec01f80030096035c074802a8097122c45e8564807f03ec596403b800600de2be84ff0ac900be33885e880531bec284800304aa0c0439a401b875e169a00cc003029a1f42009c0032812135c9008473117a15242bf83f721de520c0d787e48007006c0018013005200dc0178277092e042c080803f0102006428581e3027a187c1ad80650cbe13b4065803a807f00a40098003006e00bc13b84970ee500be0f1854b005e1c341368777020a11dc24080ae805f50bc5ce8b9f0ac609445d48e8f17420eac0178779174e2eac1d88b7a805f3a3c5d08bad0de24a845d3838f174500a601b8003009600fc13b81e10a16004c001854b0ab601443bd8029005e4aec1b780650cbe18c486d402f893a066407088c7005d00a600d8013007e09dc0f080510ef6023c043854b289a0f8c052801f00fe0edc905813d005101ae96292c91b91016670b8d2f1c25014600980030ac6072c263403f806e000c53b4013806e000c2a5801303c6509418780c9007e247426d850908f21162009c0370006004c025c01914ed004e00981bb0096000c01b877d0a12014400f809f14ed004e01b80030036004c00c80588027004c59d40598096000c00d877d15222324009404b8006019401b877b0ef2122c0e5827717522eac59d8bad0de206542b98b7a806f000c035877700b200dc108801b01be389201bc0590006006c06f8c4b00d61de401b865f0006019402c81e30a96006c2ad819900961d84067403780d61ddc02c81e300064d5c09c805901921234a1781e326ae006c01f800b006e0a241fc85370a960f9417b830f09b61364269806b0eee1de4001855b026e0bfc18280ed0876038c2ca824527da314419e80e480d702143be84b700b201ac2a581e3010a11dc240845300f2000c0908e22810b01e402c81e300d6000c2b1877b092e1f84049856d04a609fc042409383660162042c23d18a101e602c81e300060c3c9ab85090272152c02c81e3091a11dc9ab80030366312a02cc05900f2000c2b18565096e1df408c84c680b3148402c405180a219b202cc00300f205b42a5801b00c61df42b284ff0296511c02c86d30e0e2bd43c38ad880f31de4001801b02da01e43bd8af502da0822035c00300d6006c06f8e2680d7000c57b405188e6152c0d240138a96075c94b80128007024c03581e300a2000c2a5801b01be034c3bb850906a611dc960810b0902197c09180ef010a1864905813d06de079413389a4810b078c28492c101be021430c40ef97e229ac077412386a62fac53080ef827a0792069c01b00d6037c049942f03c6014444c80ef01fe048c069831b097e0b5c1e6844d168d034e091805100d6024c44c80ef01fe006c06f81e301a62d8c5ba82d100e1048e0288899012601ac0f1844f01a62dca07fcbe903b62fb2077c0511132006c03580df012650bc0f1854b00c6156c18780c9091a077407f800b049e134c26c84db09e2113c01b813705fe0c1417b828907ca03b407180b50b2a4fb4a4083df01de12fc32480e504222ee45e88b5d0bea20d2077cb4904222fb2076c3a5085503963108c5b22ee3ffc894829d1829038e9a594290ce9037ea1781e30a96037a069c0510efa01ac0f1854b0036156c0cc804b01fe1d8432f80cf819e042c08080f903724e8418284e10649033e747801f0332152c36f81c309b60f2407780b101ca11e2049c01b00d601440f1854b01a6033c3bb84770216114c28492c1012603b400184b70246197c63686250c8e4672067c0d300a2024c076806b285e152c00d80cf01c6049427f814b04c1049663c812386a205fa071d42f03c6152c031830f019212340ee9357049e13c40058125006e04dc1f280e302a205dc8b287b881c731744b38c7127da11743108c5b21d5033e04980ed01a601aca1781e300a2006c1088345019e197c2df90d1029a305462b817f05ae0632067d42f03c6152c064848d03ba4d5c0058125006e04dc14a83e517fe25749f6400b81924d34071853900160a22049c01b00d6078c06787770126066407680d302da50bc07f8185086e356a07fc06b1d1e007c7bd8199285e078c028801b019212349a681c3048a503417f80f729b9033e00d806b03c6066402880030a961df423b80cf020203e44b881b92742059c07680d30c8e014403581e30a9611dc229877d000612dc17f865f1bce0cdc8da40ed81a601aca1781e300a2000c2a5801b01da1ddc2848e5708ee4b0427d810101f203fc25b82bf1ad903fe0f1854b03324e840dc8167024a04d2076c06b00a2006c3be80ed01fe041e6438591114a))))) (q (q (q (ReplayFast.packedGroup 6 0x28740cf8066819f06649a68f7b017626cc6bb8d9500ce1bcc0a994f9033e4a9c45c40b78e7a000c05b82cb06f2205c40c880d23f2525ca7c8515147a05fc51f8523010a3a3205bc0031b3d02a639e80030ab2066405b85651032129c2a7814b15c647e405480010e9a14541f38ace809f018c0ea8003150206c403181d5035e0664009855f000613f41a280cf0d12034440b881b0fd2200442f92a901a62b8456780d923ca349c5b3808907ce1b5c012820d009e145c28d820e81a707540cc800306d2059c1d981d10416033456782cb049103461ce8ace819f000c3c282e506fe3ca48c982fd095e126a05bca7f15c1018e00980630bbe53fc4378821073a4b4c59b40a3a3da0e74615406380c6004c00180a305622d0c614873d068a0b2c1438379102e206440691f906ce53e40c78c6518ea052c9a640a380c6004c00181ad016e00740678961168630a439e834501460a1c1bd83e71802031c40b88190a2a0b7c632880d23f21d347aa848f06c219043698c7505d24d8c01491f326020fe424886c8819f000c058c195250202c205bc003016e30a463f80bf87ce145410b40b78006358400188a5032a02c61f38b8281474a041a2800305a60e0440c881b23f2217c95494f925f631d4632870318b1018e009800303ce018c00c8421013f02fc05140638562000c54d40138006018c00981990fc6075404f8f4d269a052c17f89eb010a1e140528d811746370c143833f22f50296a0181c909da1a0204fc0630026075404f80a3a9fe21948fc8863101a150c39e94f9005605fc000854f0149004e031809f014602c424780c90aa21cf427a85430aa653fc05f802b1f3a219c0d680db0c821b4c62593170d3212ec59d8c21138e1c0c009838b050e312462283ab08b60a2c1e190531e3605bc38784d081631cf42a194ff0056218c432864901d647e4057c0af189d019e99a85ef0041018e04f80b7019e1cf40688551033213d42a1855329fe00ac7ce80bf10c6219c320864f0c8a1b4c36a81ad035e217c98b92a9275223ac4738a771596159457682870e0600a444f826915d2004c1c584b30756116c0b883c300c6019c2f6858b0f9e1ebc10080b100b62b640bc84a5041d02c609682fd2235016e26d84d927521e5c1b483b30ede074402d80e70162486421792990d8a086427240d18e7a150c015865315d5033e39e85430056192457940b7813e150c00181e729fe218c43280eb23f202dc05180bf8aa253fc431880d0a861cf40158641000202d4146828f06e60294218800d0b1e4e7a05bca91015f148c97540a5850a157c253814b052606e40c78366814753fc43291f910c603aca7c8b9f24fe311a04fc00313de27c45d284fd010e360c01d8c4d03321f8c0ea8dc50d161bcc04f80851c1e388432994f90a8a3d042a7814b27b6230c28f81b90da6210c05c841304d1027e0018d83050e1e147158649013e4d340a58e20813f383c32f810f23163134a2194030d0213b49d04093974a00ec626408780062bc2042c1990aa203249a68479028e21ac06a80c307f618b405b40799ef607540cc814b15c64cd41b9819f05e6424a038c6d3154a3882036c6d30be6312a02fd4e723d9014614382c927fa45a41169144807f47b42a18f9727d100ee0ca9226806f1924015d3b529fd00a62a6839a8033393c8f64013851a43b490e40038026000c0288019110a19a401480651ab6078c44282b1182a078c03880090ea2007c43684db0486198c442854b07b6064407982d1133211e2014c0290006004c0f186630cbe19a444292e71d3500a60018013005222142b1805f0006004c01481e30486198c32f886d09e21d442c08669110a3adc0158653006e028c16b810b234d00de1588c76805703fc1a2802b04220b5c18e402b991239547438195045236ca014c751003e21b426d81e3039200fa00cc0031d6e014401d801900122b0453880370ae1006601d8051000600a403680130056158c0eb853515ea00642b2405f821e312a014c00300da00a40018eb703ae017c29080d7153e0d44542405f835a075c0018eb70026158c38680d70c2a017a014caf70a9600ac0149353000602fc75b8563165a2ca4543810f15420c7c15e402995ee075c0018eb7005601e45508905120e2cb45948a87005215e4a9282d724fe17ac22987c901d6224c40b869d06ee19941a0935102b22aba03cc1d70ac6043c550403b80a2000c01d806da78a159201dc02b03f6007c00181af00761424014857900f2096436181f103ea117c46d403b83ae004c2b1806d010e021401581fb0006194c2b288bd288e502c22986d3071618ec588873d07ea00ea043c08503ae000c01581fb0aca22f4a23940b08a61b4c1c58a8d0ca6021c42088c10e91021e3298545081a0fd454b408583ae000c2a58973005607ec5508085162606541148ad4810b18ec72c407f869a057c0a08087031101460288003278a004c0bf405183c600ac009800300a201fc284802900322bac55d88f311e22c2c03c80f1042e2c1a03fceb715d62c249408a7a80f31efc43f830105e647ca028c01303ae2a5201acccf0676372a015c02b0a12000c4368034809701a4068403b8a8a178420640358a4200ae015801300063adc01a803b0096198c0f188850cbe38945ec90ff0b7e0afc6b4404b8006004c01a803b1612) (ReplayFast.packedGroup 6 0x53fc437882100ca01e43f194ff10de20841bd834514e101e638681b706f501d692782ff04c501863698aa51829015e0018c168053000c9408b708027000c00980251c723a9c5328a670052015c7bd87e303aa36dc6fb82cb050e01843b1815b0c1633d410f8165039239dc10680231d12038422b914b0d8a4522030ca6714ca17ec03c8e9a80af009400980031d4e38e46468db70596027c2609380805300940098b2c804b004c0148075004a031c27a813d03be1d8c55e805702b6018408d8199249e0594066934d0bce379427a8379102e206c40f87e9108a217c7c880df01ca0a1c161820d0bb652cc67040e5996a1a4c6c840df9ba237741e38dd680af301c617828706860ff440b881b101a217c1b082e900ae31042cf86270d2632242f5888b18bd015e603870702be0d34196860303061e2402b943318be0a3c2fb9176818f009403a80290026000c5298a551b5a1d8c1658ced050e031c0ad80610236182c45d81651bda03347368e511d0a083416187ef078d031e55e8c82804b01d40148013018e13d406f81d5004a0b5c1658db3171226f405d80850aba0d146cb8d9d06f64994a594025802600a403a80c701be1f8c27a809f09ea2e246bd843d0a2a144c01240df89ea4cfc61780d78596027a063c0750052004c0018be31b5a0d14165828711ea320c0ea87e31bda1bcc0a98379102e206c400885f25520224105820d19da00a41a280750006037c16f80c680eb00a400980d700e9038e4348da5050e033a06bc4f510d22b5404fc39d087a205c28a8513273101d60098003164500961a2838110364aa440b880d0de6052422182a716ce0d9401285ad0a5d00a600989fb13fa027c0cc802900ea15a471340758026027c0148d89050e1f8c6e581d5000638bc27a89fd13f6157c5d5833f01ae15740428e1f1c2a115c1fa94b310c6200442280890416083466782df01ca038c03a82b681cb066405a90ed0706389a071c26522da125470340dfa11e0a04316837305fa08da06bc0131b120a1c00180c78f0a02948514075867e033415a82b900ea022470388070f3210e2054c0030f0a0b9479490b722e606c4257409f8026000c7178c5301b610b4014caf7002700a4063809f02b60724031813d033202a4009873d01ae1d8c9a680f10b6a037a070c78505c645ca06bc73d0052031c04f815b039202a400985a901ae150c06fc00107d9035e0ad81c9000614f46d580cf8a32423c85186bd05c9031e014809f0ab202a400980cf01a6150c39e821701ae24dc4998be7170e02140638bc481af150c27b8737035210f2069c00314a2293c6f58be11b560cdc1658379102e206440691f9035653e428a8e6b0a46021475040cf8152004c00185a90142150c21e93bd09ee13cc1f086d329a62ee2054c0290026000c71689f713f2034c05488bb0c1638141e88e128153004c39e8029013e06640018e2d0a86157c5d484f7265a21948fc94f90e9a384c0008551016a43b40e681c880b704f44b4896725760d34287818318ba01dc04083d1131631a2014c0cf00b61d8c01480a90026037c60282d30a86035c9de40df819e016c3b180a90052004c0ca827907ce16aa02dc05b019f02a40678029802631440ca80a90a86027c06c8dc900524aec6c384f10a8206aa06cc73d252612243e282850a4902a600180131902065471683e71b55027e009809f03a6075406c80a90a862a1427b85a9087902a604f81d50151036604f81d501a7004c57a409f8026027c0ef80d31561035e3698aa518f1034e05480cf802616a413c8a9e8153004c050c0031641027e001805b03cd01ce5a38737187d016e009805b0a86000c03992bd09e2130427b83e1113e12145a3407390de208443291f910c603ac009802900b6150c39e839d0a4653e43a6864100e6027c9b183f3288230b204fc10717cd01ce634927f1789016e001804f97c2320401d8daa805331445d4803b1b0d004e02d804f0026056c1ed9443019e00a2036d4f517fd016e027806d0052004c158854329fe219443791f91042016a036c04f0052000c036836b21be027c3c2406d8026013c992802929fe21948fc809f23da388a027c01303a600a4a7f886f104221948fc85430026036c027805b9eaa0e743698aa5184d013ea7c8f5500da311a014c013000600a4027815b0ab2016c03185650ec6183405b40638a9e08e202dc15b000627bc4f8808726d23882027c0290026000c09e804f056230a402d876318020ff440b8819101a47e40d594f9031e4d34632405b8006013c1588a9a809f000c626807315e100a600981d3002606bc0ef81b100062bc40688817103203ac8fc94f9160a159455286d305f23d543a485150c8219241f38da9005230a48f08d768053050c28284a70abe1c1c0b1815f069a0aec050883301c61fec19683fb27460c8a009c73d0026018c02780290006027c0548785014900a6a7f886f104221948fc81b103aa06bc0d685430e7a47b4a7c8f55073a29fc01586d30c822b2405d81990e0e0da40b3876f03a2510c069834516fe2e045c28029113e09a402d84de81a70e0416383b505fa0ee2067c73d0153150c000802a809f018c009804f000615641b18199015202dc2a7814b15c6030406980cf1705034e0cc934d1ef6000c165828706f2205c40c880d23f20d84a7c82e9143e)) (q (ReplayFast.packedGroup 6 0x1c02884b711920244056803d0e6e2f5a056c0ad0a86085c68b40ad8a861cdc10b8b6e80ff150c21a8279032a1cf494882d901d620348ef929306ca13040aa877101cd005e3098016802b0d6c37d8775002a0c243d340798eea0d641e987bf0da601e2028c007004a004c028800900fe306c13c85a90ec6026c1678d0a80ff056c0e980631ab5017e08d80cd02b626744cf81650c1601d46a88d490bfa34fa028c007002600945ba800909ee1cdc95e8d1d10c603ac93f8c1b0fc62b0a011c0e70011001e02f8023000e0e5406f400780be008c2af8065002614449a3835b0df623243ba935f008629e43d38533060e001c00e80f306d620dc0f4897713521abc02840158df60d6c3ba9261268e14440ad82fb030e062441b81d9002a003c04a407989e2039a02fc023004a000c02f815f00f238b430f81df15e101e6011805f02be009403c8e3923fa187a03cc02300be057c1a6870700f2157c09e80650026144476893e50c3e261c0ef81af0196312c06382e7022601fc39982f9065a171ca1c87891e063b1431a828f049901fe173941d0202019409e816302be0d34383934b00fe0e5c1f183d500423444056865f0c620ea2080c2e700ca4f04080828d01790406a1893290641031e0328543179e50c4994856710c6219440691f923da03a46c2405f804a000c06380df096e389c03280df096e01e46258e2300be370a02ec51106b61ccc183805d00661384a6740a586b60c241838723030641e486a81fd045a4232049c511060a032c0c140798046232406f405d86b614443998309060e261ca1b8032804701e40128003004602947168e2f174a01743ba80351b06313401d806480bb000c0528e2f00ba360c049806480bb008c03c805d00c902960328013096e02945d140ed8a86164a052c02300ca004c05280790eea00d400e80af0dce1b8407689fb18a6362427c8195050e49fca8987c50e724ad2076c4b700ca03b401d8d8081db1dd401a84b71895039e2a18cca815f1dd41a787070b324b5c9a540a580f2008c032805d01ce01e4011806500ba004c25b8e2709ee02ba02ec013069e0da40b383b30fc61564699928d05ce06bc17a944308be18d47d440358766017478e8348804701e400180df006a008c03280ed0eea0dac6c1865b01e602940f440ed800601946648e2f1c56192416a836b1b060b8c8cc82870c5a45aa011c03501be008c07680e580063882011c079000600d47178e2b00ca19245788e2b1992019416a8dc51ef60b8c6c1865b043e454c143862d0045029e10680a5850e50ec8a3403581be12dc5d1807901be1bec25b80a501ca1dd407784f7014e00d46678dcb18a6381c0a98100814f029403280a7186600ec6ba40a781be1bec03c84b7014a03943ba8a790e8214dc0778065020a043c18a836b03d219e433e80a7020e311401d8d7c814f123c0649363014e0c0a087c0030952079c7b941078a86103c2058e0a820b2fe401d8cac81cb389c0728064820347c494940f38eea500c2a340a581be01e407986fb0eea03bc25b80a51c4d03fe10f8106814b01940528cb7138627146de8d7500d20f441648dbf010a02641708f9a814b03fc08280ff067601947bd81d50202087c05281071afe0f446be4107841a0a1c8a5410580ca12a4565809905c20b247cd410183320c547bd808503aa4d344ef82ff281a4b9207fc06512f225dc66083d119862a9c042c1d5010903ce032855f01e600d46678dcb1c6a0b5457b8f7b1b120b8c10f820d050e45348a78f1322aa008c17e8767052618b4a218241220503ee01f803c81e712dc032803f1c4503be308841e81db1dd437d86e90a060fbc3e8842905fe0bcc23d84b9070a0e8c007861c81d306540d5401786961c1c3ba83d324c209ec9af86e10dce007427c8016815f150c95e886310ca03ac8fc91ed015d039e5d58b3b174e2dec2a184aa81cb00fc627803b1b09037e0098064802f00bc9a84011802e166c0088315044e1a1a03cc079004a000c063ce2d096e388203cc065002601e4044c4b71c4d01e60328013096e2e8c03280130a8613dc03c84f70df60d642af842500c24af4032803f1c060f447088cbf189e3614143873d0a8621948fc874d0c8227cc4fa806515e615440cc81d50192128c23c80b521da073203cc6d3199501863ba83d2804b157c001870d004a018404480c700f21c1c1a6815f1aae129c28281eb154901e606380890e1a009403c8061000618343e68d192216026c1bc820d102e206c6ab880110be2a9496f929c818f0224386802500c2000c3b18abe81131c34012807900c2000c0448b71068a32a402b87e3157d022603c800300c20d8c38680250f9a2dc40048d191952355c02b814b000606646ab854f06f6044440d8abf09b6140442f81d5269a059469d8d471a9e549c1d585550e7a1bcc0a984fd0a8a031c28d88b103f213443ca88171092201c1e3837905b60222063c455018e0bc41bc40c7818e022415a82af0b420f1a063c803100e48ac3cc836705664daa03cc70d004a0192030c70d004a0184004400582b6018c08d8199027a150c27a80030ec601d49a680dd013600142b3886f10420ff468240618a8601942ef94ff10ca21bc8fc882100f23d541bd8061068a2cd203cd4ff10de20840328079259e074c0ad836900c60dec19c8d1680f3) (ReplayFast.packedGroup 6 0x13d41a292db2579004e00380130a8600749ca803f007a1cdc01a84b718ee12dc4648bd6806b00f47d588d31042150c09d86d30e6e4e5401a8c87168a306454e8339154a1d8c0364035807a150c09d86d30e6e01440ad8aa5006901462a185c117cd00fe0098007003a150c9ca873d007e01a425b85f900d6302c5478051167101ae4648b9080d3150c27b92bd087a4a44432925d23f209bc3ab403f8a864e5401f85f9068e01a4605403f8bf200fc2dc8b9b16ca43cc034cfb123d900fe39e8543080e085c68e401d803a00fc030c4b71d3100fe2a1803f00c21cdc10b8d2080c31c3403f8aa3183e2d2c028c1df06b6023c98e403f896e23246f3873717b9007639e801d007a3abc6fa873706722fac45694991d31007600e803723da0b5c46282791042323c1bc8339188500de60f85df1ae1007639e8543003a348401b8df8803b16e400e403584ba159200ec73717de2de419c86f305ae0d52009c013000e000c3c0801d06de00fc25b8e2300ca150c01a91ed0c920d6c45c88c3238a49747c8865f04be19747d5825b088e18bc6e093451b7900fe62a8cbf175a0514714401d800e004c25b88c900ca00747118035a3da22e492e803f07fd007671b803f1759004e009800700ca007403588cb23f247b4017d4a71c65007671d8c55267e2be200ac64d0e39004e003801500ca004c01e8dcd23da22e492e806a80270194009801d174e074c0ad80631c4500768f688b9117e497442f8fab1c760074668401380261cf42a1802f1c6e2e9c71986f903a61d8ca2b84f526524eca017c54323da111c45c925d1f562eb470481d328ad007627a92be802b019407d806509ee001c95e801390c6219492e91f91f5647b471b4007800600bc0038013096e3a42008c1b1255d003e28a8513292d001e009802f000e000c02884b7001e005400e80f300220e545ea401180221dd437d800306d607a4a1d803506b61e9c79283070d5e1a94152403596b62e4c0978b82803b2dc44ca8997106d00560088775000605b400e80f3221600540b1834f015e19ec37086e70612005c01a8341018a258462c8c2910fe1efc27c858900d20a1c2f48ec1043a3e348b4852b0a76026499a8109037100d6600803b195d005e00188a5182d0056001910b0bb2028c1b588f503d230ec60080a7185100469a3801d002d003e00984b700a200bc00380150022003c012c00317a9003e00a87750df603bc001910b01e612dc012800f05c2026404882870cae3e2a007cf7b03aa00543ba86fb01de03cc0018035001e26cc502897d012e0a1c0348f60806b00d47bd821f0eea0c540ea80f3096e000c03087bf1b3e0a1c28c908f0d52097c35c85e880c30c547bd81d505fa0bfc179819f266a106c9f081a30d523b02008c007005e004c0288035002a12dc3ba86fb06b20184309807924c24d7c36986e106120be4183827b002213e42c484db0bd2067c760821b0a56019c0528003150102963ba861300061cf4052837d277a205c28a8dd8814b000c16386c70c821d24462882106f60cdc57040a3982e196468c409180062b3a03cc3590dce4e72028c013096e00bc0018e8d000e004c25b802f0006367c05f8013096e00bc012c0031aad004e01780250006004c6b1402f800e014404880a300f2002425b802f014a2f6c9a38a47106e260c20185b72525029600380510122028c03c8009005e12dc93f80eb102e0292062c2d3068223d200bc7750df60d64309801724c209ea052c5e3148a291c00b8ce8805f001c0288091014601e40874017906e1dd437d8359002e0184309802e80f3150c3ba84b70df603fc0528435066601e43d386d31eaa0314073407984f201e45b740a581fe0444089811705a61dd425b86fb01be0d6c3d38f25072a0c1c052822503be0b8208bcb331282250c41b41138eea1bec1ac9347002e0184309890d121600be53c86e726be105c3b4802e8223251c59a894b106d03fe2a184f70e6e4cb4073886310de1b4c075882100c249fc07f839d0bc62fd207fc9471296166460540a381fe028c0048051096e001c08893810982027e04f8da48223028c0488051021f12dc63d40ff8146002400382d7059636ca023c15f008d028e003809100a2009405180fe811f04f42a191ed118623147c88821088e023c08392ef151e4dcc61a410795164dcc5fd408f8ec6023c54940ff896e03fc13c8543042e31da07fc279019712dc60a40a38146032c25b82d705960b4c6728b850ec62b42065c0a3096e032c07f87632902356207fd0051ab1032e59a807f16e5028e2a184f7087a150c27b932d10c603ac93f886f104221948fc80a30c5102460038051096e2324048877501e600d406580ff0011019e0cc81d524d6019a07fc10517122e6414382cb22e62a1c7bd82df01fe2d7a082c4f701ae369205dc0bb122a29cc5be808507a22dfa080c8c9096e0b2c16980bb122a29cc5a7808506b2081c5bf83d116f9032e46484b7019500d63ba834f1a6600d417c80608197032c5b7807901bf150c21e93bd09e61b4c2148bb280f30b2c16980bb122a01e45a740cb8eea13dc39b92bd01ce21bc369882100c200d406585e30c45032e67d85dd0135024602884b701223a5c0488051119212dc5ed80910012001c02884b7018f13dc056c2d7248a10f440b85150a262034a4b8da48123))) (q (q (ReplayFast.packedGroup 6 0x2e2c165843d277a13c4369889f17b9000639e8543001e000400a939500aa13dc95e886310ca49748fc8fab0e3a53e46198c37068e11142a88757151e0b1c332848f0192007202ac543272a2ceca538073096e2d0200ec641085e1b2405a8613021a02f200ac0010e7a150c007800706da005427b92bd10c62194437925d23f220847d5871d29f219042ab81b103aa06bc00e839d159100767d58d751b7e4ea47d594231b810056000800706da150c007800d0e3a155c0ea854300c201aa006c8b9045e230a000c54300aa4e5427b801502c61cf4007800700060dc495e80ed10ca1b4c8fc871d29f2190400e8551001a00040d781e70f2e4d8c06186430a6e0fe417782a105fa17449148205062500362a880b521da0a341b9828f001a163c2178431243a121c44f83a4803b311c00e8c2280ab00542a1939516762cdc00ec2cb0889005600e806909ee1cf42a1800f000e00540d881af257a218c432886f24ba47e4410871d29f2190402a806d0032508c1ce805927523872036c73d1596101c56940558a8613dc95e886523f21c74322873d01da16cca7c886f1042218c92e880d02ce0c3437f834f00aa0a1c0d59423274e0e743ab8361032e1bd437b866505d207bc8e3832b0ffe071443a89e72556278a02ac54309ee4af443291f90e3a191439e80ed0b66218c406830d159610f493a88df11c20a6c37a86f700aa0d8443a819707ad005600e84f7002901a627b81d5002b150c01e8014803b150c0038003003a1dfc034806b8b822a12034c16702c607541ae81c9280a3dec48a94af00cd0076007801d00c329dc0808444807f19bc4969422803b0d3c0b386ff269612dc2b08163001e001c1ae8f7b02ca02140338527003a081c28681eb26b5007639e854301760074a11811f11a2338c5d7401d977a0f445d840139566320a007c00f0006004c0038e2f1d46170c755400f800e000c009801d001e00fc7548061190a074c0ad80631d2501860018abd1649003e0038003002600747528be51c6200fc7548003068a359c16b8381102e206440691f90a46003c6d7403f800612dc749401d8026000c01f801d18fe38ac0348ea125020ac45ef81df163d01260ca873b24fe1f1407a8ab2803b004c01f8003000e1e040248061003a01ac6b18abd157d01ae0248013007e000c003878100c2007429480031c5a01940388d2f0c923ec43a440618006313402b82d700c21f0c6404061828a31d2024c003007e004c03580610092358c01480648093000c03681512946000c0248e2c80db2f845d282d70b6101860018c4d19022d0c030805680d7004c00184b71aae004c01f800300d612dc03688d11d7649fc5ea406d802600fc001806b096e1cec3aa84cf00923882035c003096e31d201fc013000601ac0ad803f03a6018c746406b8e76004c001803f1c562f7c03484071d4101a600184b71d1900fe00e80030e76004c01f8d6104261f0c6d5403f800606642b0801300ca360c01f82cd050e07540544061868a20b201fc00300ca360c7108649050e0b34939814b15c6232c05c87e70559007600984b70e76000c71082131b3d004e0038013003a00fc5358eb114da324471e800905ae22949c08bf1029e2cc49b48e9e807f007400180070f02004c01f800900c201a46448ab319e61d8c594406985ae2acc2748c8d028a31ea030caf703be10b40a28e2680a30df440b85bd01d6497428a85131e3100fe00e8013007e32245f4933d00a100fe00e8013001200fc16b87c31566043c646403f9756314ca5180891c71007600180070f02004c00e8eb11c7a002416b806117e2074c01f80aa80c3004c003801d1c7a3ac400482d714d613dc0308eb3068a0e0440f8f9127ee0bac5988e7b1d3e01ec72d40618026001c00e84b71d3d0076009801d1c6a1cfc0308be902b6074c0318e9680c3101c028cec31d590076009801d02b623240e9800900c60fc40568e26807f04f40e9819902b6000c0038781002601d40b2934d087e1a1471f849923ad00760098007003a00240cc856100061e0401f8051050e0b3405440519b1213a46db403f83aa00bc06e843f06210076009873f096e002400e82131c4d00be0ea93a108da4c0a00ecb89018e362200cc6f1077614542e040138006001c3c08013003a006401f802f0a8617046b48103088900fe2a186ff069e00fc028844524721b4c39892d709e24af44318865101a47e438e939518320a6c2e2836080a34e54627403f869e12dc71186ff0e76150c22292390da61cc427892bd10c6219492e91f90eae1c7401f81d508de2b0201fc167007a072468482b3214500f60b380358392000200ec019002600742a19395006a111491c94810da61d8c5528564806b04f41a6806523da230c7c892bd09e24aec7cf81df152100ae935835d24dd007639d801d00d24364222401d8a8601948f688c31f22111c95e856b09ee119420e8ba28033001c00c8061000e006471b80031ada3abc2ef8c8b005600745f5811b288636d41438b2b0ec60382015c2cb1b6900660098007003200ac25b870d006a05b4464807f18f900d66af91ed118612d45ee402b8a8611c41c8855100560d3410b80371abe074c5f9402b8e7a150c01a91ed0c92230c0158f91037e2fba01acd7116f2357c1a287030e2e350a00cc065003238ec25b8e28803b) (ReplayFast.packedGroup 6 0x1600280010006003425b8015004a005c0518064802f000c00b801b257200ec6bb401b800630ec61482cb07d5005e0018d83189a37140ca8530802b003c16f83590c260134003836d06ba09740ea84c502c20c1c0418282801b000c0038001000a12dc012800d002e005400d910b07d6229461d401b999231346e28041246a03a2006c00306da075401781a1004e037400d800d00c9006e39d8003221617641f583791aee0f2c6ed400d9b06196ca0340058006001c000800d000a0c1c17c83090dce1b8436984b7069e1bfc0078371004a16bca62832b04760c9c64b84e70046184c16f808d04320a0c53e801b01e200c43f98639182d006e92a848f0036185a018c00301e200c43f988b9101a03a463a402382d20d3c2d786ff0006005c00a943304461cd42cb859b051e53bc01186bd054100160078001096e00340038025069e0dc42d786ff26b6058c002861305be1314a1682e905ea11d40418037006a49542a880c9091e067201ac0f1006a00c201bc003093e305a01ac003050e0d8440688b929f2383c0248c648063000c3e68d83009230a2002c34f0dfe4d6c39d8003002a005c01d8c4d18b20014600401780060194885801680470a1c8b582cb0592332200ac0030f9a360c65780c5185100360b184b7069e1bfc000800f000615840b381d51ef60f6c9a5926b02ca007c04280670042149c0da801d001a0be4183832d0b8e50cc1118f1d0a1a1c942c6898d048e1b1a006d35b001a1cec00a401d8c260b7c9f68030802b510c6cf8015050e007413a80f7025a1af401a909c803b335c66d831919bd00566a78d470bca34ea006c73b179a2e0c5e085e5176900161a0804a8003001c000800d003a00540028036803b00340008007096e357a006c0010a86001400693950b82306a006c0050a864e5400080ca800b0014006815b03a6018c2b24005801a076400e80150002150c002805e803b2324006401580020192006c001000e0194006801516f232fc60f40158a864e5459a894512920b72006c00100ca001c0068b7909ee1cdc95e8d2110c621bc4228821002a4b4c6b8401589ee008c369800f000e1bfc1a7935b1a862b1c0b38007134e26940078165274202146aa80cd078e3532006c00100ca150c00680150b8216a42224015800e003400080650e7a005427b840708d64af468e886302ce497468581650f521d5a00ac0010e7a150c0078007002a2d9412e813b09b61b4c44f8b6e801b12dc00681d50ac9003625b85650002019439e8543001e001c7bd801d09ee10f401192bd073e003416386d310c60ccc1a0871d24ba026c32087570c260134262866507b649ac12e84330d92058c07c80210063081423a401d8002019439e8543001e001c00a825d16ca053c7d5813b119a1b4c40284c501360cd44438b62802b244c488816702ca2d8c0428b6d023e2daa000c73d000e000400a801d03a6077c0188b2f01b63e74a4c8c7c8063150c9ca85c1153d00760038003002a1dfc0008031003a16e402c401d827a0d3499292bb0306143c00e80391c5231f41588b2e807304f43b180770102011499f8e3b19ee0b4c13c401d869a057c09e936f26964aec28784d50306058c08d81990066014c00e930500720e441e88b0080630054018804300b3001c1b780030efe437a021c031000e16e4000403180024c940188564807315440dc88c71a4500760298fb305c2025401c801c8063001c00180150efe00042a1804300aa0dbc9ca8763027a05b402d905d00b20ccc17e82f3060244e48d491c9006204749b087af0f661f043ea91c70b76392c7d54059830646c403b838d00b20cd461f405b92aa254c0c08c4a80ab056c12e4043827a150c1a6815f02c64dbc0c1934b00664e5409e834d030601dc992876300b6016411e8d2f0686392a019c15f0055005600084b7002a077c2b24015800214444648007257600cc00a8aa30a86036457340158066000409e861b02ba001c464835b030612dc00780810116011400a82c701ee042c115819b04f201747044015800e000409e803306b6003c288936f096e1d8c04992bb002a010c02a8cea802b001c00080330ec612dc6758007000204f4464861b06b6060c007876309ce4dbc28892bb06de005202ec3d11c2d01164b6896f18c2262c1e88c6c806700041ad813d26de024c00388c90a224aec1b78543001e00cc0229395151d011609e835b26de14442a18fab119648ac8fc83ad0e3a1b4c32082730e660c2c17483610d820a1415240338a864e54000813d06b6003c3b1861b02ba4dbc04980071192144495d836f03060164019943700ba1b04022405da3620f141169138806704f4464835b0c3605743b1805926de024c28892bb00ba0894019405d919204f41ad861b02ba1d8c02c818309ce4dbc28892bb002b50dc00a405983060204083894112860f444c58bfc802b0d6c049805d002a1afca2183730229015611084cc80673c94983830926dd007600e862d0462124c8a1401d89360a5c14c4015854a1ad40194001800e000400e801509ee4af4431886f01d6208493f8c55073a30c201ec1a121290076003803d06da000439e8543002a13dc95e886510de47e4410874d003a155a01ec001002a13dc39e8543000e4af4432886f23f220843a6803d003b07542ff8af8802b00042a18007175a)) (q (ReplayFast.packedGroup 5 0x59c37f934b02c607547bd835d24d6019c010853f003a179c21e400b800200245c4801917da12dc5ed4005800200246c4800500020222002c0191c7100060068005000e000c000800b164a077c3b18cef002e37bc02a836d0b960cd464282b11d520d6c98e943722ad005e0ef813d14ae47dc0af834d02c63aa40c182b100563212006c0050006001c000800b17ca00349408c85068a1cf46b38a5714b2003c6d782cb06f220648fc93771cde0214592400d800a000c00380011d522c940028003000e00045f28005000e000c0008d671b5e175c01d8c851ef600bca21800d06b20d3c2e5836d043e451a006c005000e000c000800b1ace36bc01d8c85005e510c2eb800d1bde0db419b9174801b001400180070002002c6b38daf0076321401780d528863dec0ea85d714ae296400781630042007467783412125002e0028001000e000c71840058002003c0038003000a1dfc005800d0036007c55f80030002001c002800b001a005c007877f0036007c96288d31042034200fcabd03be258c4b0818118e9006e5908c81032a358c1b8853d1b5645fc7a080b50c5a4d8c73540178016000c00280011c5a019462686f1032a15cc6c1400d8002002c002800d002e006c0018029182d006e39d80030162101c5a140178006013c6b1400d800638b462688891749002e001873b0002002c0ad81d300c600349628d57147a28fc46591f926ee05fc3058564801b000400280070006002c0e9815b00c6039439d8b21003e0152005c001000a002c00680a10e76000c2038a80801b005c005c199000e000c002800103aa002c01186f100360d8c12e84db258a233442f80250296227c9a686d30fa60032012c1d5000602dc6ab401b9ef607540cc873b0006059c0b1816527420d7406692c5119647e400d814b0a9e4d34033899529f2287200dcd571b3e39f4143801a8047075439d80031ac6034c00fcd6302ce05949d0853d1b563a0c066801b859600fa005cf7b03aa066400189ef13e238840a5846715c6030499a886b040500160028001000e000c005801f06e2006c04380232592234c41080d12572015a011c00315c1007e464800480170014288835b0002001c00188c906e2006c00581df0ec601943e68d190316026c10f85cc801700140038003000223241b8801b0a220d6c007813d096e077c9b9861b263a062c0a784eb0102008c37c801f004a123c00540259f56232c91591f929f236540748c64803f0e2400f8963090606f2011c1df082a27446bb8c3b131606547a08dd48037057c37f807d008d005e0008086800b0014290401582ce0724067400d8e762dc45c984691781) (q (ReplayFast.packedGroup 4 0xc0028001000e3aac0048be31b5a003c641800b164500460048dad050e38bc165803d002a0db2007c73f24fe065420487c4801707540008003000e00147558e2f00122954529800f1b5a00bc04282cb050e033406e8e6d1d0a19bc1fa82c50fda1fac3cc88cf0882132c39f875b0eb219941198e84800b001c00080051662001c00280010016324400b800900de003c6dd8371050e00445f881df0ec642541ba862d051a0dcc83590db013a00b47e64011801236ec14382cb032a49fc06287c519f248ac16f949722d63c7c8548739051a02cc0084017800e00140008e3c8017001400080071662000400380051c7a07540048a6d14d6003c6dd802f010a0b2c143944301ba39ec8478e8b01fa115c84c40058002002c00b80050aca12dc2828aa1165a4ae406d92bb15c9001600b80050002002400580070006077c9d6876303be0d6c7df931d06de179ca1b8051180e31042e68c2e802f001400080090016001c0ad811b03a6018ca21800d03a6038a006c1d302b604f402a834d02c6060c9b7934b0065002e0068005001600040048019096e005a00ccc7b1b4a0b2c452400d800a002c26180010012003439f84071bee12dc082400d800a002c0008009001e001c27b800d002f13dc39f840701ae36da006c4b7001a21a404f400d869e) (ReplayFast.packedGroup 0 0x580010006001c0028eab1c5e00246d682cb002600340e980108017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33211 : (runProg 6 (evenMask 217) (s33211,get4 s33211 0) p33211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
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
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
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
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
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
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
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
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h29 h31 h42 h64 h78 h87 h90 h94
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z6997,(R u1 Z3 1)⟩,⟨(R Z907 u26 26),Z4592,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1939,Z5203,Z1939,Z1939⟩,⟨Z2653,(R Z5756 u96 96),Z2653,Z2653⟩⟩,⟨⟨Z178,Z3813,(R Z7310 u16 16),Z178⟩,⟨Z1040,(R Z4746 u8 8),Z1040,Z1040⟩,⟨Z2084,Z5304,Z2084,Z2084⟩,⟨(R Z2835 u87 87),(R Z5842 u42 42),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z392,(R Z4036 u8 8),(R (R Z7396 u16 16) u64 64),Z392⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z4875 u8 8),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u107 Z2270 107),(R (R Z5423 u86 86) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),(R (R Z6292 u16 16) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z608,Z4300,Z7612,Z608⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z4973 u42 42) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2486,(R (R (R Z5545 u42 42) u87 87) u96 96),Z2486,Z2486⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z6792 u64 64),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7072,(R u65 Z34 65)⟩,⟨(R Z984 u87 87),Z4636,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1985,(R (R Z5225 u87 87) u96 96),Z1985,Z1985⟩,⟨Z2679,(R (R Z5774 u42 42) u96 96),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z200 1),Z3848,(R Z7330 u16 16),(R u1 Z200 1)⟩,⟨Z1105,(R (R Z4782 u8 8) u126 126),Z1105,Z1105⟩,⟨Z2101,(R Z5322 u86 86),Z2101,Z2101⟩,⟨(R Z2865 u64 64),Z5863,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4088,Z7429,(R u65 Z446 65)⟩,⟨Z1398,(R Z4895 u8 8),Z1398,Z1398⟩,⟨(R u45 Z2311 45),(R Z5453 u86 86),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3087,(R Z6464 u31 31),Z3087,Z3087⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4362 u86 86) u126 126),Z7678,(R u109 Z659 109)⟩,⟨Z1779,(R Z5014 u96 96),Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R (R Z5573 u42 42) u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,Z6845,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z7177 u16 16),(R u65 Z68 65)⟩,⟨Z1001,(R Z4680 u42 42),Z1001,Z1001⟩,⟨Z2022,(R Z5256 u126 126),Z2022,Z2022⟩,⟨Z2734,(R Z5790 u42 42),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z275 78),Z3877,(R Z7349 u16 16),(R u78 Z275 78)⟩,⟨Z1167,(R (R Z4809 u8 8) u86 86),Z1167,Z1167⟩,⟨(R u43 Z2214 43),(R Z5373 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2884,(R Z6028 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u90 Z499 90),Z4190,Z7480,(R u90 Z499 90)⟩,⟨Z1430,(R Z4931 u42 42),Z1430,Z1430⟩,⟨(R u45 Z2331 45),(R (R Z5479 u86 86) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3143 109),(R Z6620 u31 31),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z4420 u87 87),(R Z7809 u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1856,Z5031,Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R Z5665 u96 96),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3439,(R Z6917 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R Z7293 u16 16),Z139⟩,⟨Z1024,Z4718,Z1024,Z1024⟩,⟨Z2060,Z5284,Z2060,Z2060⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z5823 u42 42),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z344,(R (R Z3995 u8 8) u87 87),(R Z7377 u16 16),Z344⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R Z4844 u8 8),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨(R u107 Z2234 107),(R Z5401 u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2976 90),(R Z6242 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4234,Z7549,(R u107 Z551 107)⟩,⟨(R (R (R u29 Z1487 29) u30 30) u31 31),Z4951,(R (R (R u29 Z1487 29) u30 30) u31 31),(R (R (R u29 Z1487 29) u30 30) u31 31)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5499 u86 86),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3241,(R Z6766 u16 16),Z3241,Z3241⟩⟩,⟨⟨(R u78 Z816 78),(R Z4556 u96 96),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1880,Z5048,Z1880,Z1880⟩,⟨(R u113 Z2605 113),(R Z5694 u42 42),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3517,Z6942,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R Z7033 u64 64),(R u1 Z18 1)⟩,⟨(R Z932 u86 86),Z4608,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1959,(R (R Z5208 u86 86) u87 87),Z1959,Z1959⟩,⟨Z2663,(R Z5760 u96 96),Z2663,Z2663⟩⟩,⟨⟨Z184,Z3823,(R Z7316 u16 16),Z184⟩,⟨(R u29 Z1056 29),(R Z4750 u8 8),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2088,(R Z5308 u126 126),Z2088,Z2088⟩,⟨Z2840,(R Z5850 u126 126),Z2840,Z2840⟩⟩,⟨⟨Z396,(R Z4048 u8 8),Z7406,Z396⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z4880 u8 8),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u107 Z2274 107),(R (R Z5427 u86 86) u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3045 107),(R Z6320 u31 31),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z615,(R (R Z4330 u86 86) u96 96),Z7624,Z615⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z4977 u87 87) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2502 49),(R (R (R Z5549 u87 87) u96 96) u126 126),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,Z6803,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7092,(R u1 Z39 1)⟩,⟨Z989,(R Z4644 u126 126),Z989,Z989⟩,⟨Z1990,(R Z5230 u87 87),Z1990,Z1990⟩,⟨(R u49 Z2687 49),(R (R Z5778 u42 42) u96 96),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R (R Z7335 u16 16) u31 31),(R u65 Z226 65)⟩,⟨Z1114,(R (R Z4793 u8 8) u42 42),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5326 u86 86),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2870,Z5867,Z2870,Z2870⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4102,Z7448,(R (R Z481 u14 14) u42 42)⟩,⟨Z1408,(R (R Z4899 u8 8) u126 126),Z1408,Z1408⟩,⟨(R u109 Z2315 109),(R (R (R Z5467 u42 42) u86 86) u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3096,(R Z6490 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R (R Z4382 u87 87) u96 96),(R (R Z7711 u31 31) u64 64),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1784,(R Z5018 u96 96),Z1784,Z1784⟩,⟨Z2522,(R Z5577 u87 87),Z2522,Z2522⟩,⟨Z3378,(R Z6860 u31 31),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3683,(R Z7183 u16 16),Z87⟩,⟨Z1005,(R Z4690 u42 42),Z1005,Z1005⟩,⟨Z2043,(R Z5270 u96 96),Z2043,Z2043⟩,⟨Z2749,(R Z5800 u126 126),Z2749,Z2749⟩⟩,⟨⟨(R u78 Z288 78),Z3881,(R (R Z7354 u16 16) u31 31),(R u78 Z288 78)⟩,⟨Z1202,(R (R Z4814 u8 8) u87 87),Z1202,Z1202⟩,⟨(R u43 Z2221 43),(R Z5377 u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2889,(R Z6072 u31 31),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z503 78),(R Z4195 u86 86),Z7495,(R u78 Z503 78)⟩,⟨(R Z1437 u26 26),(R Z4935 u126 126),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2357 109),(R Z5485 u86 86),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6677,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z772,Z4484,(R (R Z7817 u31 31) u64 64),Z772⟩,⟨Z1862,Z5035,Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R Z5669 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3464,(R Z6921 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z161,Z3761,(R Z7297 u16 16),Z161⟩,⟨Z1028,Z4728,Z1028,Z1028⟩,⟨Z2070,Z5289,Z2070,Z2070⟩,⟨Z2796,(R Z5827 u42 42),Z2796,Z2796⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4010 u8 8) u96 96),(R (R Z7382 u16 16) u64 64),(R Z350 u87 87)⟩,⟨Z1254,(R (R Z4859 u8 8) u96 96),Z1254,Z1254⟩,⟨(R u107 Z2238 107),(R (R Z5406 u42 42) u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2988 90),(R Z6250 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u107 Z558 107),Z4244,Z7568,(R u107 Z558 107)⟩,⟨Z1617,(R Z4957 u86 86),Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5503 u86 86),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3252,(R Z6772 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4564 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1885,(R Z5052 u126 126),Z1885,Z1885⟩,⟨Z2626,Z5698,Z2626,Z2626⟩,⟨Z3536,Z6959,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7055 u16 16),(R u65 Z23 65)⟩,⟨Z958,(R Z4616 u126 126),Z958,Z958⟩,⟨Z1967,(R Z5214 u86 86),Z1967,Z1967⟩,⟨Z2671,(R Z5764 u96 96),Z2671,Z2671⟩⟩,⟨⟨Z188,Z3828,(R Z7321 u16 16),Z188⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z4774 u8 8) u96 96),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2092,(R Z5312 u126 126),Z2092,Z2092⟩,⟨Z2846,(R (R Z5855 u42 42) u126 126),Z2846,Z2846⟩⟩,⟨⟨Z401,(R Z4062 u86 86),Z7413,Z401⟩,⟨(R Z1383 u31 31),(R Z4886 u8 8),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2278 107),(R (R Z5444 u86 86) u96 96),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3061,(R Z6348 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u45 Z631 45),(R Z4340 u86 86),Z7648,(R u45 Z631 45)⟩,⟨(R Z1756 u42 42),(R Z4996 u42 42),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2508 113),(R (R Z5557 u87 87) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3324,Z6812,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,Z7153,(R u1 Z43 1)⟩,⟨Z993,Z4656,Z993,Z993⟩,⟨Z1994,(R Z5234 u87 87),Z1994,Z1994⟩,⟨(R u113 Z2712 113),(R Z5782 u96 96),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R Z7339 u16 16),(R u65 Z233 65)⟩,⟨Z1151,(R Z4798 u8 8),Z1151,Z1151⟩,⟨Z2201,(R Z5336 u87 87),Z2201,Z2201⟩,⟨Z2875,(R Z5871 u126 126),Z2875,Z2875⟩⟩,⟨⟨(R (R (R Z485 u14 14) u26 26) u42 42),Z4108,(R Z7462 u31 31),(R (R (R Z485 u14 14) u26 26) u42 42)⟩,⟨Z1412,(R (R Z4903 u8 8) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R (R (R Z5471 u86 86) u96 96) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3101,(R Z6538 u31 31),Z3101,Z3101⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R (R Z4400 u42 42) u87 87),(R (R Z7747 u31 31) u64 64),(R u94 (R u78 Z713 78) 94)⟩,⟨(R u107 Z1827 107),Z5022,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R Z5581 u87 87),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3413,Z6871,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R (R Z7187 u16 16) u64 64),(R u1 Z100 1)⟩,⟨Z1009,Z4700,Z1009,Z1009⟩,⟨Z2048,(R Z5274 u96 96),Z2048,Z2048⟩,⟨Z2753,(R Z5809 u126 126),Z2753,Z2753⟩⟩,⟨⟨Z320,Z3885,(R Z7358 u16 16),Z320⟩,⟨Z1210,(R (R Z4822 u8 8) u87 87),Z1210,Z1210⟩,⟨(R u43 Z2225 43),(R Z5381 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2942,(R Z6140 u31 31),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z519 43),Z4208,Z7507,(R u43 Z519 43)⟩,⟨Z1447,Z4940,Z1447,Z1447⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5491 u86 86),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R Z3184 u30 30) u64 64),Z6725,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z776,Z4496,Z7834,Z776⟩,⟨Z1869,Z5039,Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R Z5678 u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3489,(R Z6926 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z165,Z3765,(R Z7302 u16 16),Z165⟩,⟨Z1032,(R (R Z4736 u8 8) u86 86),Z1032,Z1032⟩,⟨Z2076,Z5295,Z2076,Z2076⟩,⟨Z2809,Z5832,Z2809,Z2809⟩⟩,⟨⟨Z382,(R Z4018 u8 8),(R Z7386 u16 16),Z382⟩,⟨(R Z1306 u93 93),(R (R Z4863 u8 8) u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2242,Z5412,Z2242,Z2242⟩,⟨(R u43 Z3005 43),(R Z6256 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z573,(R Z4254 u86 86),Z7574,Z573⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R Z4961 u86 86),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨Z2478,(R Z5507 u86 86),Z2478,Z2478⟩,⟨Z3262,(R Z6777 u16 16),Z3262,Z3262⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4572 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1889,(R Z5056 u126 126),Z1889,Z1889⟩,⟨Z2645,Z5702,Z2645,Z2645⟩,⟨Z3545,(R Z6970 u64 64),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R (R Z7060 u16 16) u31 31),(R u65 Z28 65)⟩,⟨Z971,(R Z4627 u42 42),Z971,Z971⟩,⟨Z1976,(R Z5218 u86 86),Z1976,Z1976⟩,⟨Z2675,(R (R Z5768 u42 42) u96 96),Z2675,Z2675⟩⟩,⟨⟨Z192,Z3842,(R Z7326 u16 16),Z192⟩,⟨Z1098,(R (R Z4778 u8 8) u42 42),Z1098,Z1098⟩,⟨Z2096,(R Z5318 u86 86),Z2096,Z2096⟩,⟨Z2856,(R Z5859 u42 42),Z2856,Z2856⟩⟩,⟨⟨Z405,Z4074,Z7420,Z405⟩,⟨Z1391,(R (R Z4891 u8 8) u42 42),Z1391,Z1391⟩,⟨(R u45 Z2306 45),(R Z5449 u86 86),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3075 u64 64),(R Z6420 u31 31),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4354 u86 86),(R Z7663 u31 31),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1772,(R Z5000 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R Z5565 u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,Z6824,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3658,(R Z7173 u16 16),(R u65 Z64 65)⟩,⟨Z997,(R Z4668 u126 126),Z997,Z997⟩,⟨Z2017,(R Z5252 u42 42),Z2017,Z2017⟩,⟨(R u113 Z2719 113),(R (R Z5786 u96 96) u126 126),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z3873,(R Z7343 u16 16),Z247⟩,⟨Z1158,(R (R Z4804 u8 8) u86 86),Z1158,Z1158⟩,⟨Z2205,(R Z5357 u42 42),Z2205,Z2205⟩,⟨Z2879,Z6006,Z2879,Z2879⟩⟩,⟨⟨(R u78 Z492 78),(R Z4114 u126 126),(R (R Z7467 u31 31) u64 64),(R u78 Z492 78)⟩,⟨Z1420,Z4925,Z1420,Z1420⟩,⟨(R u109 Z2326 109),(R (R Z5475 u42 42) u86 86),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,(R Z6566 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z719 78),(R Z4410 u87 87),(R Z7762 u64 64),(R u78 Z719 78)⟩,⟨Z1847,Z5026,Z1847,Z1847⟩,⟨(R u49 Z2530 49),(R Z5585 u87 87),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3432,Z6875,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z7233,(R u65 Z118 65)⟩,⟨Z1019,Z4708,Z1019,Z1019⟩,⟨Z2052,Z5280,Z2052,Z2052⟩,⟨Z2772,(R Z5814 u126 126),Z2772,Z2772⟩⟩,⟨⟨Z331,(R Z3984 u8 8),(R (R Z7372 u16 16) u31 31),Z331⟩,⟨Z1219,(R (R Z4839 u8 8) u96 96),Z1219,Z1219⟩,⟨(R u107 Z2229 107),(R Z5391 u42 42),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2968 u26 26),(R Z6204 u31 31),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z542 107),Z4224,Z7526,(R u107 Z542 107)⟩,⟨(R u90 Z1454 90),(R Z4946 u42 42),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5495 u42 42) u86 86),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3236 u31 31) u64 64),(R Z6748 u16 16),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨Z808,(R Z4506 u126 126),Z7843,Z808⟩,⟨Z1876,(R Z5044 u42 42),Z1876,Z1876⟩,⟨(R u49 Z2579 49),(R Z5687 u42 42),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,Z6933,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z173,Z3794,(R (R Z7306 u16 16) u64 64),Z173⟩,⟨Z1036,(R Z4742 u8 8),Z1036,Z1036⟩,⟨Z2080,(R Z5300 u42 42),Z2080,Z2080⟩,⟨Z2818,Z5836,Z2818,Z2818⟩⟩,⟨⟨Z386,(R (R Z4027 u8 8) u42 42),(R Z7390 u16 16),Z386⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (R Z4867 u8 8) u96 96),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u43 Z2250 43),(R Z5417 u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3018 43),(R Z6280 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4276 u96 96),Z7593,(R Z588 u16 16)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R Z4965 u86 86),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨Z2482,(R Z5529 u87 87),Z2482,Z2482⟩,⟨Z3298,(R Z6785 u31 31),Z3298,Z3298⟩⟩,⟨⟨Z883,(R Z4580 u96 96),Z883,Z883⟩,⟨(R u109 Z1924 109),(R Z5198 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2649,Z5706,Z2649,Z2649⟩,⟨Z3555,Z6979,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R Z7012 u31 31),(R u1 Z8 1)⟩,⟨(R Z908 u26 26),(R Z4600 u42 42),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1943,Z5204,Z1943,Z1943⟩,⟨Z2654,(R Z5757 u96 96),Z2654,Z2654⟩⟩,⟨⟨Z179,Z3816,(R Z7313 u16 16),Z179⟩,⟨Z1041,(R Z4747 u8 8),Z1041,Z1041⟩,⟨Z2085,(R Z5305 u126 126),Z2085,Z2085⟩,⟨(R Z2836 u87 87),Z5844,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z393,(R Z4040 u8 8),Z7399,Z393⟩,⟨(R u90 Z1348 90),(R (R Z4877 u8 8) u42 42),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2271 107),(R (R Z5424 u86 86) u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3041 107),Z6302,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z612,(R Z4306 u126 126),Z7613,Z612⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4974 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5546 u87 87) u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3315 u96 96),Z6794,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R Z7074 u31 31),(R u1 Z36 1)⟩,⟨(R Z985 u87 87),Z4638,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1986,(R Z5227 u87 87),Z1986,Z1986⟩,⟨Z2680,(R (R Z5775 u42 42) u96 96),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z206 1),Z3849,(R (R Z7331 u16 16) u64 64),(R u1 Z206 1)⟩,⟨Z1107,(R Z4783 u8 8),Z1107,Z1107⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5323 u86 86),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2866 u64 64),(R Z5864 u126 126),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z455,Z4092,Z7430,Z455⟩,⟨Z1403,(R (R Z4896 u8 8) u126 126),Z1403,Z1403⟩,⟨(R u45 Z2312 45),(R (R Z5464 u86 86) u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3089,Z6474,Z3089,Z3089⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4364 u86 86) u126 126),Z7682,(R u78 Z699 78)⟩,⟨Z1780,(R (R Z5015 u42 42) u96 96),Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R (R Z5574 u42 42) u87 87),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,(R Z6847 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R Z7178 u16 16),(R u65 Z69 65)⟩,⟨Z1002,(R Z4684 u42 42),Z1002,Z1002⟩,⟨Z2025,Z5257,Z2025,Z2025⟩,⟨Z2742,Z5792,Z2742,Z2742⟩⟩,⟨⟨Z277,Z3878,(R Z7350 u16 16),Z277⟩,⟨(R Z1169 u31 31),(R (R Z4810 u8 8) u86 86),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u43 Z2216 43),(R Z5374 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2885,(R Z6040 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z500,Z4192,(R Z7485 u64 64),Z500⟩,⟨Z1431,Z4932,Z1431,Z1431⟩,⟨(R u45 Z2332 45),(R Z5480 u86 86),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3145 109),(R (R Z6626 u31 31) u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4474 u96 96),(R Z7812 u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1858,Z5032,Z1858,Z1858⟩,⟨(R u113 Z2551 113),(R (R Z5666 u42 42) u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3460,(R Z6918 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z7294 u16 16),Z141⟩,⟨Z1025,Z4720,Z1025,Z1025⟩,⟨Z2061,(R Z5286 u42 42),Z2061,Z2061⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z5824 u42 42),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z3996 u8 8) u87 87),(R Z7378 u16 16),(R Z347 u87 87)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R Z4845 u8 8),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨(R u107 Z2235 107),(R Z5403 u42 42),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u90 Z2982 90),(R Z6244 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u107 Z554 107),Z4236,Z7552,(R u107 Z554 107)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u31 31),(R (R Z4952 u86 86) u87 87),(R (R (R u29 Z1488 29) u30 30) u31 31),(R (R (R u29 Z1488 29) u30 30) u31 31)⟩,⟨Z2435,(R Z5500 u86 86),Z2435,Z2435⟩,⟨Z3242,(R Z6767 u16 16),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z818 78),(R Z4559 u96 96),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1882,(R Z5049 u126 126),Z1882,Z1882⟩,⟨(R u113 Z2614 113),(R Z5695 u42 42),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3519,(R Z6945 u64 64),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R Z7037 u16 16),(R u65 Z19 65)⟩,⟨Z936,Z4610,Z936,Z936⟩,⟨Z1962,(R Z5210 u86 86),Z1962,Z1962⟩,⟨Z2665,(R Z5761 u96 96),Z2665,Z2665⟩⟩,⟨⟨Z185,Z3825,(R Z7318 u16 16),Z185⟩,⟨Z1065,(R Z4768 u8 8),Z1065,Z1065⟩,⟨Z2089,Z5309,Z2089,Z2089⟩,⟨Z2841,(R Z5852 u126 126),Z2841,Z2841⟩⟩,⟨⟨Z398,Z4054,Z7408,Z398⟩,⟨(R u90 Z1357 90),(R (R Z4881 u8 8) u126 126),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2275 107),(R (R Z5428 u86 86) u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3047,Z6326,Z3047,Z3047⟩⟩,⟨⟨Z616,(R (R Z4331 u86 86) u96 96),(R Z7629 u64 64),Z616⟩,⟨Z1731,(R Z4978 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R Z5551 u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3320,Z6806,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z7102,(R u1 Z40 1)⟩,⟨Z990,Z4646,Z990,Z990⟩,⟨Z1991,(R Z5231 u87 87),Z1991,Z1991⟩,⟨(R u49 Z2688 49),(R Z5779 u96 96),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R Z7336 u16 16),(R u65 Z227 65)⟩,⟨(R Z1116 u30 30),(R Z4794 u8 8),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5328 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2871,(R Z5868 u126 126),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z482 u14 14) u26 26) u42 42),Z4104,Z7449,(R (R (R Z482 u14 14) u26 26) u42 42)⟩,⟨Z1409,(R Z4900 u8 8),Z1409,Z1409⟩,⟨(R u109 Z2316 109),(R (R Z5468 u86 86) u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3098,(R Z6492 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4384 u87 87) u96 96),(R Z7742 u31 31),(R u78 Z708 78)⟩,⟨(R u43 Z1789 43),(R (R Z5019 u96 96) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),(R Z5578 u87 87),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3380,Z6863,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R Z7184 u16 16),Z88⟩,⟨Z1006,(R Z4692 u42 42),Z1006,Z1006⟩,⟨Z2044,(R (R Z5271 u42 42) u96 96),Z2044,Z2044⟩,⟨Z2750,(R Z5802 u42 42),Z2750,Z2750⟩⟩,⟨⟨(R Z296 u86 86),Z3882,(R Z7355 u16 16),(R Z296 u86 86)⟩,⟨Z1203,(R (R (R Z4816 u8 8) u87 87) u96 96),Z1203,Z1203⟩,⟨(R u43 Z2222 43),(R Z5378 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),Z6086,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4196 u86 86),(R Z7500 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1441 90),Z4936,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5486 u86 86) u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6697 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z773,Z4488,Z7819,Z773⟩,⟨Z1863,(R Z5036 u42 42),Z1863,Z1863⟩,⟨(R u113 Z2555 113),(R (R Z5670 u96 96) u126 126),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,(R Z6922 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3762,(R (R Z7299 u16 16) u31 31),(R Z162 u8 8)⟩,⟨Z1029,(R Z4730 u126 126),Z1029,Z1029⟩,⟨(R Z2072 u8 8),(R Z5290 u126 126),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2797,Z5829,Z2797,Z2797⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4011 u8 8) u96 96),(R Z7383 u16 16),(R Z351 u87 87)⟩,⟨(R Z1278 u26 26),(R (R Z4860 u8 8) u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2239 107),(R Z5407 u42 42),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2992 90),(R Z6252 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z559,(R Z4248 u126 126),(R Z7570 u31 31),Z559⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R Z4958 u86 86),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5504 u86 86) u126 126),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3258,(R Z6773 u16 16),Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4566 u42 42) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1886,Z5053,Z1886,Z1886⟩,⟨Z2628,Z5699,Z2628,Z2628⟩,⟨Z3540,Z6961,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R Z7056 u16 16),(R u65 Z24 65)⟩,⟨Z959,Z4620,Z959,Z959⟩,⟨Z1968,(R Z5215 u86 86),Z1968,Z1968⟩,⟨Z2672,(R Z5765 u96 96),Z2672,Z2672⟩⟩,⟨⟨Z189,Z3829,(R Z7322 u16 16),Z189⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4775 u8 8),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2093,(R (R Z5313 u86 86) u87 87),Z2093,Z2093⟩,⟨Z2847,(R Z5856 u42 42),Z2847,Z2847⟩⟩,⟨⟨Z402,(R Z4064 u86 86),(R Z7415 u31 31),Z402⟩,⟨(R Z1385 u31 31),(R (R Z4887 u8 8) u126 126),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u45 Z2300 45),(R Z5446 u86 86),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3067,Z6354,Z3067,Z3067⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4346 u42 42) u86 86),(R Z7651 u64 64),(R u45 Z633 45)⟩,⟨Z1768,Z4997,Z1768,Z1768⟩,⟨(R u113 Z2509 113),(R (R Z5560 u42 42) u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3326,Z6813,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,Z7158,(R u1 Z44 1)⟩,⟨Z994,Z4662,Z994,Z994⟩,⟨Z1995,(R Z5248 u96 96),Z1995,Z1995⟩,⟨(R u113 Z2713 113),(R Z5783 u96 96),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R Z7340 u16 16),(R u65 Z237 65)⟩,⟨Z1152,(R (R (R Z4799 u8 8) u86 86) u87 87),Z1152,Z1152⟩,⟨Z2202,(R Z5337 u87 87),Z2202,Z2202⟩,⟨Z2876,(R Z5872 u126 126),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z486 78),Z4110,(R Z7463 u31 31),(R u78 Z486 78)⟩,⟨Z1413,Z4921,Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R (R Z5472 u86 86) u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3102,(R Z6540 u31 31),Z3102,Z3102⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R Z4402 u87 87),Z7748,(R u94 (R u78 Z714 78) 94)⟩,⟨(R u107 Z1828 107),(R Z5023 u42 42),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),(R (R Z5582 u87 87) u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3417,Z6872,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,Z7221,(R u65 Z115 65)⟩,⟨Z1016,(R Z4702 u126 126),Z1016,Z1016⟩,⟨Z2049,(R (R Z5275 u96 96) u126 126),Z2049,Z2049⟩,⟨Z2754,Z5811,Z2754,Z2754⟩⟩,⟨⟨(R Z323 u8 8),Z3886,(R Z7359 u16 16),(R Z323 u8 8)⟩,⟨Z1212,(R (R Z4823 u8 8) u87 87),Z1212,Z1212⟩,⟨(R u107 Z2226 107),Z5382,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,(R Z6169 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),(R Z4214 u96 96),Z7508,(R u43 Z522 43)⟩,⟨Z1448,(R Z4942 u96 96),Z1448,Z1448⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5492 u86 86) u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3211,(R Z6740 u31 31),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z804 78),Z4498,(R Z7836 u64 64),(R u78 Z804 78)⟩,⟨Z1870,(R Z5040 u126 126),Z1870,Z1870⟩,⟨Z2575,(R Z5681 u42 42),Z2575,Z2575⟩,⟨Z3491,(R Z6927 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3769,(R Z7303 u16 16),(R Z166 u8 8)⟩,⟨Z1033,(R (R Z4737 u8 8) u87 87),Z1033,Z1033⟩,⟨Z2077,(R Z5296 u126 126),Z2077,Z2077⟩,⟨Z2810,(R Z5833 u126 126),Z2810,Z2810⟩⟩,⟨⟨Z383,(R Z4020 u8 8),(R (R Z7387 u16 16) u64 64),Z383⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (R Z4864 u8 8) u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u43 Z2247 43),(R Z5413 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3009 43),(R (R Z6264 u16 16) u31 31),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z579,(R Z4256 u86 86),(R Z7577 u64 64),Z579⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z4962 u86 86),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨Z2479,(R (R Z5508 u86 86) u126 126),Z2479,Z2479⟩,⟨Z3263,(R (R Z6778 u16 16) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4574 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1890,(R Z5193 u86 86),Z1890,Z1890⟩,⟨Z2646,(R Z5703 u126 126),Z2646,Z2646⟩,⟨Z3546,Z6972,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R Z7066 u16 16),(R u65 Z29 65)⟩,⟨Z972,(R Z4628 u42 42),Z972,Z972⟩,⟨Z1979,(R Z5219 u86 86),Z1979,Z1979⟩,⟨Z2676,(R Z5770 u96 96),Z2676,Z2676⟩⟩,⟨⟨Z193,Z3843,(R Z7327 u16 16),Z193⟩,⟨Z1099,(R Z4779 u8 8),Z1099,Z1099⟩,⟨Z2097,(R Z5319 u86 86),Z2097,Z2097⟩,⟨(R Z2861 u64 64),(R (R Z5860 u42 42) u126 126),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z406,Z4076,(R Z7422 u64 64),Z406⟩,⟨Z1394,(R (R (R Z4892 u8 8) u42 42) u126 126),Z1394,Z1394⟩,⟨(R u45 Z2308 45),(R Z5450 u86 86),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3077 u64 64),Z6425,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4356 u86 86),(R Z7664 u31 31),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1774,Z5001,Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R (R Z5566 u42 42) u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,(R Z6828 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,(R Z7174 u16 16),(R u65 Z65 65)⟩,⟨Z998,Z4672,Z998,Z998⟩,⟨Z2018,Z5253,Z2018,Z2018⟩,⟨(R u113 Z2720 113),(R Z5787 u96 96),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3874,(R Z7346 u16 16),(R (R Z268 u8 8) u14 14)⟩,⟨Z1160,(R (R Z4805 u8 8) u86 86),Z1160,Z1160⟩,⟨Z2206,Z5358,Z2206,Z2206⟩,⟨Z2880,Z6007,Z2880,Z2880⟩⟩,⟨⟨(R u78 Z496 78),(R Z4115 u126 126),Z7469,(R u78 Z496 78)⟩,⟨Z1421,(R Z4927 u96 96),Z1421,Z1421⟩,⟨(R u109 Z2327 109),(R Z5476 u86 86),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3108 45),(R Z6608 u31 31),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z724,(R Z4412 u87 87),(R Z7765 u64 64),Z724⟩,⟨Z1849,(R Z5027 u126 126),Z1849,Z1849⟩,⟨(R u49 Z2531 49),(R (R Z5586 u87 87) u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3434,Z6889,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7234,(R u65 Z126 65)⟩,⟨Z1020,Z4710,Z1020,Z1020⟩,⟨Z2054,Z5281,Z2054,Z2054⟩,⟨(R Z2781 u126 126),(R Z5816 u126 126),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z333,(R (R Z3990 u8 8) u86 86),(R (R Z7373 u16 16) u31 31),Z333⟩,⟨(R Z1224 u8 8),(R Z4841 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u107 Z2230 107),Z5392,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2970 u26 26) u42 42),(R Z6232 u64 64),(R (R Z2970 u26 26) u42 42),(R (R Z2970 u26 26) u42 42)⟩⟩,⟨⟨(R u107 Z545 107),Z4228,(R Z7530 u64 64),(R u107 Z545 107)⟩,⟨(R u90 Z1455 90),Z4947,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5496 u42 42) u86 86),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3237 u31 31),Z6758,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z810,(R Z4508 u126 126),Z810,Z810⟩,⟨Z1877,(R (R Z5045 u42 42) u126 126),Z1877,Z1877⟩,⟨(R u49 Z2588 49),Z5688,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,Z6934,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z174,Z3797,(R Z7307 u16 16),Z174⟩,⟨Z1037,(R Z4743 u8 8),Z1037,Z1037⟩,⟨Z2081,(R (R Z5301 u42 42) u126 126),Z2081,Z2081⟩,⟨Z2819,(R Z5837 u126 126),Z2819,Z2819⟩⟩,⟨⟨Z387,(R (R Z4028 u8 8) u42 42),(R Z7392 u16 16),Z387⟩,⟨(R u90 Z1342 90),(R (R Z4870 u8 8) u42 42),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2251 43),(R (R Z5419 u86 86) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3031 107),(R Z6286 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4284,(R Z7596 u64 64),(R Z590 u16 16)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R Z4969 u87 87) u96 96),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨Z2483,(R (R Z5530 u87 87) u126 126),Z2483,Z2483⟩,⟨Z3307,Z6787,Z3307,Z3307⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4582 u96 96) u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u109 Z1925 109),Z5199,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2650,(R Z5707 u126 126),Z2650,Z2650⟩,⟨Z3557,(R Z6981 u64 64),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R (R Z7015 u31 31) u64 64),(R u1 Z9 1)⟩,⟨(R u90 Z923 90),Z4602,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1955,Z5205,Z1955,Z1955⟩,⟨Z2659,(R Z5758 u96 96),Z2659,Z2659⟩⟩,⟨⟨Z181,Z3817,(R Z7314 u16 16),Z181⟩,⟨Z1042,(R Z4748 u8 8),Z1042,Z1042⟩,⟨Z2086,Z5306,Z2086,Z2086⟩,⟨(R Z2837 u87 87),(R Z5845 u126 126),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z394,(R (R Z4042 u8 8) u126 126),Z7401,Z394⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z4878 u8 8),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u107 Z2272 107),(R (R (R Z5425 u42 42) u86 86) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3042 107),Z6304,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z613,Z4312,Z7618,Z613⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4975 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z5547 u87 87) u96 96),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3316 u96 96) u126 126),Z6800,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z7076,(R u1 Z37 1)⟩,⟨Z986,Z4640,Z986,Z986⟩,⟨Z1988,(R Z5228 u87 87),Z1988,Z1988⟩,⟨Z2681,(R (R Z5776 u42 42) u96 96),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R Z7332 u16 16),(R u65 Z221 65)⟩,⟨Z1108,(R (R Z4784 u8 8) u86 86),Z1108,Z1108⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5324 u86 86),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2867,Z5865,Z2867,Z2867⟩⟩,⟨⟨Z459,Z4096,(R Z7433 u64 64),Z459⟩,⟨Z1404,(R Z4897 u8 8),Z1404,Z1404⟩,⟨(R u109 Z2313 109),(R (R Z5465 u86 86) u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3090,Z6476,Z3090,Z3090⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R Z4366 u86 86),Z7683,(R u94 (R u78 Z700 78) 94)⟩,⟨Z1781,(R Z5016 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R (R (R Z5575 u42 42) u87 87) u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,(R Z6857 u31 31),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z7181 u16 16),(R u65 Z70 65)⟩,⟨Z1003,(R (R Z4686 u42 42) u126 126),Z1003,Z1003⟩,⟨Z2032,(R Z5268 u96 96),Z2032,Z2032⟩,⟨Z2743,(R Z5794 u126 126),Z2743,Z2743⟩⟩,⟨⟨(R u78 Z282 78),Z3879,(R Z7351 u16 16),(R u78 Z282 78)⟩,⟨(R Z1172 u31 31),(R (R (R Z4811 u8 8) u86 86) u126 126),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u43 Z2217 43),(R Z5375 u96 96),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2886,Z6054,Z2886,Z2886⟩⟩,⟨⟨(R u90 Z501 90),(R Z4193 u86 86),Z7489,(R u90 Z501 90)⟩,⟨Z1432,Z4933,Z1432,Z1432⟩,⟨(R u45 Z2337 45),(R Z5481 u86 86),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R Z6628 u31 31) u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z758,(R Z4476 u96 96),(R (R Z7814 u31 31) u64 64),Z758⟩,⟨Z1859,Z5033,Z1859,Z1859⟩,⟨(R u113 Z2552 113),(R Z5667 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3462,(R Z6919 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z150,Z3759,(R Z7295 u16 16),Z150⟩,⟨Z1026,(R Z4722 u126 126),Z1026,Z1026⟩,⟨Z2063,Z5287,Z2063,Z2063⟩,⟨Z2787,(R Z5825 u42 42),Z2787,Z2787⟩⟩,⟨⟨Z348,(R Z4004 u8 8),(R Z7379 u16 16),Z348⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R Z4847 u8 8) u126 126),(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,⟨(R u107 Z2236 107),(R Z5404 u42 42),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2986,(R Z6246 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z556 107),Z4240,(R Z7556 u64 64),(R u107 Z556 107)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u31 31),(R Z4954 u86 86),(R (R (R u29 Z1489 29) u30 30) u31 31),(R (R (R u29 Z1489 29) u30 30) u31 31)⟩,⟨(R Z2456 u64 64),(R (R Z5501 u86 86) u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3244,(R Z6768 u16 16),Z3244,Z3244⟩⟩,⟨⟨Z821,(R Z4560 u96 96),Z821,Z821⟩,⟨Z1883,Z5050,Z1883,Z1883⟩,⟨(R u113 Z2616 113),(R (R Z5696 u42 42) u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3521,Z6947,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7053 u16 16),(R u65 Z20 65)⟩,⟨Z941,Z4612,Z941,Z941⟩,⟨Z1964,(R (R Z5212 u86 86) u96 96),Z1964,Z1964⟩,⟨Z2666,(R (R Z5762 u42 42) u96 96),Z2666,Z2666⟩⟩,⟨⟨Z186,Z3826,(R (R Z7319 u16 16) u64 64),Z186⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R Z4769 u8 8) u86 86),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2090,(R Z5310 u126 126),Z2090,Z2090⟩,⟨Z2843,(R Z5853 u42 42),Z2843,Z2843⟩⟩,⟨⟨Z399,Z4056,(R Z7410 u64 64),Z399⟩,⟨Z1360,(R Z4882 u8 8),Z1360,Z1360⟩,⟨(R u107 Z2276 107),(R (R (R Z5429 u86 86) u87 87) u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3052,Z6332,Z3052,Z3052⟩⟩,⟨⟨Z617,(R (R Z4332 u86 86) u96 96),Z7639,Z617⟩,⟨Z1754,(R Z4992 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z5552 u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,Z6808,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z7114,(R u1 Z41 1)⟩,⟨Z991,Z4648,Z991,Z991⟩,⟨Z1992,(R Z5232 u87 87),Z1992,Z1992⟩,⟨(R u49 Z2694 49),(R Z5780 u96 96),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3861,(R Z7337 u16 16),(R u65 Z231 65)⟩,⟨(R Z1119 u30 30),(R Z4795 u8 8),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5330 u87 87) u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2872,(R Z5869 u126 126),Z2872,Z2872⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4105,Z7450,(R (R Z483 u26 26) u42 42)⟩,⟨Z1410,(R (R Z4901 u8 8) u126 126),Z1410,Z1410⟩,⟨(R u109 Z2317 109),(R (R Z5469 u86 86) u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3099,(R Z6504 u31 31),Z3099,Z3099⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R Z4388 u87 87),(R Z7744 u31 31),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u107 Z1815 107),(R Z5020 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R (R Z5579 u87 87) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3390,Z6869,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R Z7185 u16 16),(R u1 Z89 1)⟩,⟨Z1007,Z4696,Z1007,Z1007⟩,⟨Z2046,(R Z5272 u96 96),Z2046,Z2046⟩,⟨Z2751,(R Z5803 u42 42),Z2751,Z2751⟩⟩,⟨⟨Z300,Z3883,(R Z7356 u16 16),Z300⟩,⟨Z1205,(R (R (R Z4820 u8 8) u42 42) u87 87),Z1205,Z1205⟩,⟨(R u43 Z2223 43),(R Z5379 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),(R Z6100 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4200 u87 87),Z7502,(R u90 Z505 90)⟩,⟨(R u90 Z1442 90),(R Z4937 u86 86),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2360 109),(R Z5487 u86 86),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6712 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z774,(R Z4492 u42 42),Z7823,Z774⟩,⟨Z1866,Z5037,Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z5671 u96 96),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3467,(R (R Z6924 u16 16) u31 31),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3763,(R Z7300 u16 16),(R Z163 u8 8)⟩,⟨Z1030,(R Z4732 u126 126),Z1030,Z1030⟩,⟨(R Z2074 u8 8),Z5291,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2802,(R Z5830 u126 126),Z2802,Z2802⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4012 u8 8) u96 96),(R Z7384 u16 16),(R Z352 u87 87)⟩,⟨(R u90 Z1283 90),(R (R Z4861 u8 8) u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2240 107),(R Z5410 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2993 u126 126),(R Z6253 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z565,Z4250,Z7572,Z565⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R Z4959 u86 86),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5505 u86 86),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3260,(R Z6774 u16 16),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4568 u42 42) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1887,(R Z5054 u126 126),Z1887,Z1887⟩,⟨Z2636,(R Z5700 u126 126),Z2636,Z2636⟩,⟨Z3542,(R Z6963 u31 31),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7057 u16 16),(R u65 Z26 65)⟩,⟨Z960,(R Z4625 u42 42),Z960,Z960⟩,⟨Z1973,(R (R Z5216 u42 42) u86 86),Z1973,Z1973⟩,⟨Z2673,(R (R Z5766 u96 96) u126 126),Z2673,Z2673⟩⟩,⟨⟨Z190,Z3830,(R (R Z7324 u16 16) u31 31),Z190⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4776 u8 8),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2094,(R Z5315 u86 86),Z2094,Z2094⟩,⟨Z2852,(R Z5857 u42 42),Z2852,Z2852⟩⟩,⟨⟨Z403,(R Z4066 u87 87),Z7417,Z403⟩,⟨Z1387,(R (R Z4889 u8 8) u42 42),Z1387,Z1387⟩,⟨(R u45 Z2301 45),(R Z5447 u86 86),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3073 u64 64),(R Z6372 u31 31),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4350 u86 86),(R Z7660 u31 31),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1769,Z4998,Z1769,Z1769⟩,⟨(R u113 Z2510 113),(R Z5561 u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3327,(R Z6817 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,Z7163,(R u65 Z62 65)⟩,⟨Z995,Z4664,Z995,Z995⟩,⟨Z1996,Z5249,Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R (R Z5784 u96 96) u126 126),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R Z7341 u16 16),(R u65 Z239 65)⟩,⟨Z1154,(R (R Z4801 u8 8) u86 86),Z1154,Z1154⟩,⟨Z2203,(R (R Z5338 u87 87) u126 126),Z2203,Z2203⟩,⟨Z2877,Z5972,Z2877,Z2877⟩⟩,⟨⟨(R u90 Z488 90),Z4111,(R Z7464 u31 31),(R u90 Z488 90)⟩,⟨Z1418,(R Z4922 u86 86),Z1418,Z1418⟩,⟨(R u109 Z2324 109),(R Z5473 u86 86),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3103,Z6552,Z3103,Z3103⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R Z4404 u87 87),Z7755,(R u94 (R u78 Z716 78) 94)⟩,⟨Z1833,Z5024,Z1833,Z1833⟩,⟨(R u49 Z2528 49),(R Z5583 u87 87),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3418,(R Z6873 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R Z7226 u64 64),(R u65 Z116 65)⟩,⟨Z1017,(R Z4704 u126 126),Z1017,Z1017⟩,⟨Z2050,(R Z5276 u96 96),Z2050,Z2050⟩,⟨Z2757,(R Z5812 u126 126),Z2757,Z2757⟩⟩,⟨⟨Z328,(R Z3974 u8 8),(R (R Z7361 u16 16) u64 64),Z328⟩,⟨Z1214,(R (R (R Z4824 u8 8) u87 87) u126 126),Z1214,Z1214⟩,⟨(R u107 Z2227 107),(R Z5384 u42 42),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2947,(R Z6170 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u43 Z525 43),(R Z4216 u96 96),(R Z7511 u64 64),(R u43 Z525 43)⟩,⟨Z1449,Z4943,Z1449,Z1449⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5493 u86 86),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6742,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z805 78),Z4500,(R Z7839 u64 64),(R u78 Z805 78)⟩,⟨Z1873,(R Z5042 u42 42),Z1873,Z1873⟩,⟨(R u49 Z2576 49),Z5682,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3493,(R Z6928 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3774,(R Z7304 u16 16),(R Z167 u8 8)⟩,⟨Z1034,(R Z4739 u8 8),Z1034,Z1034⟩,⟨Z2078,(R Z5298 u42 42),Z2078,Z2078⟩,⟨Z2815,Z5834,Z2815,Z2815⟩⟩,⟨⟨Z384,(R (R Z4025 u8 8) u42 42),(R Z7388 u16 16),Z384⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (R Z4865 u8 8) u96 96),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u43 Z2248 43),(R Z5415 u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3011 43),(R Z6269 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4260 u87 87),(R Z7589 u31 31),(R Z586 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z4963 u86 86),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2480,(R (R Z5522 u87 87) u96 96),Z2480,Z2480⟩,⟨Z3295,Z6779,Z3295,Z3295⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4576 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1892 45),(R Z5194 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,Z5704,Z2647,Z2647⟩,⟨Z3547,(R Z6974 u31 31),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3617,(R (R Z7067 u16 16) u64 64),(R u65 Z30 65)⟩,⟨Z982,Z4630,Z982,Z982⟩,⟨Z1981,(R (R Z5220 u86 86) u126 126),Z1981,Z1981⟩,⟨Z2677,(R Z5771 u96 96),Z2677,Z2677⟩⟩,⟨⟨Z194,Z3845,(R Z7328 u16 16),Z194⟩,⟨Z1101,(R Z4780 u8 8),Z1101,Z1101⟩,⟨Z2098,(R Z5320 u86 86),Z2098,Z2098⟩,⟨Z2863,(R Z5861 u42 42),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z414 1),(R Z4082 u96 96),Z7424,(R u1 Z414 1)⟩,⟨Z1395,(R (R Z4893 u8 8) u42 42),Z1395,Z1395⟩,⟨(R u45 Z2309 45),(R Z5451 u86 86),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3078 u64 64),Z6456,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4358 u86 86),Z7674,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1775,(R Z5012 u96 96),Z1775,Z1775⟩,⟨(R u113 Z2514 113),(R (R Z5570 u87 87) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3341,Z6833,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R Z7175 u16 16),(R u65 Z66 65)⟩,⟨Z999,(R Z4674 u42 42),Z999,Z999⟩,⟨Z2020,Z5254,Z2020,Z2020⟩,⟨(R u113 Z2725 113),(R (R Z5788 u96 96) u126 126),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z7347 u16 16),(R Z270 u8 8)⟩,⟨Z1161,(R (R (R Z4807 u8 8) u42 42) u86 86),Z1161,Z1161⟩,⟨(R u43 Z2212 43),Z5360,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2881,Z6008,Z2881,Z2881⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4116 u126 126),Z7474,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1422,Z4928,Z1422,Z1422⟩,⟨(R u109 Z2328 109),(R Z5477 u86 86),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6612 u31 31),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4414 u87 87) u126 126),(R Z7805 u31 31),(R Z746 u16 16)⟩,⟨Z1850,Z5029,Z1850,Z1850⟩,⟨(R u49 Z2532 49),(R Z5663 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3436,(R Z6901 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R (R Z7271 u31 31) u64 64),(R u65 Z128 65)⟩,⟨Z1021,Z4712,Z1021,Z1021⟩,⟨Z2055,Z5282,Z2055,Z2055⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z5817 u42 42),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z335,(R (R Z3992 u8 8) u86 86),(R (R Z7374 u16 16) u31 31),Z335⟩,⟨(R Z1227 u8 8),(R Z4842 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2232 107),(R Z5395 u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2971 u26 26) u42 42),(R Z6234 u16 16),(R (R Z2971 u26 26) u42 42),(R (R Z2971 u26 26) u42 42)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4230 u42 42),(R (R Z7545 u31 31) u64 64),(R u107 Z547 107)⟩,⟨Z1459,Z4949,Z1459,Z1459⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z5497 u42 42) u86 86) u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3238,(R Z6764 u16 16),Z3238,Z3238⟩⟩,⟨⟨Z812,Z4512,Z812,Z812⟩,⟨Z1878,(R Z5046 u42 42),Z1878,Z1878⟩,⟨(R u113 Z2602 113),(R Z5691 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3500,Z6936,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z175,Z3799,(R Z7308 u16 16),Z175⟩,⟨Z1038,(R Z4744 u8 8),Z1038,Z1038⟩,⟨Z2082,(R Z5302 u42 42),Z2082,Z2082⟩,⟨Z2821,(R Z5838 u42 42),Z2821,Z2821⟩⟩,⟨⟨Z389,(R Z4032 u8 8),(R Z7393 u16 16),Z389⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z4871 u8 8),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u43 Z2252 43),(R (R (R Z5421 u86 86) u87 87) u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3033 107),(R Z6288 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4294,(R Z7608 u31 31),(R Z591 u16 16)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R Z4970 u87 87),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨Z2484,(R (R Z5542 u87 87) u96 96),Z2484,Z2484⟩,⟨(R (R Z3312 u96 96) u126 126),Z6788,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4584 u96 96) u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u109 Z1930 109),Z5200,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2651,(R Z5753 u96 96),Z2651,Z2651⟩,⟨Z3560,(R Z6993 u31 31),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3578,Z7031,(R u1 Z14 1)⟩,⟨(R u90 Z924 90),Z4604,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1956,(R Z5206 u126 126),Z1956,Z1956⟩,⟨Z2661,(R (R Z5759 u96 96) u126 126),Z2661,Z2661⟩⟩,⟨⟨Z182,Z3818,(R Z7315 u16 16),Z182⟩,⟨(R u29 Z1044 29),(R (R Z4749 u8 8) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2087,Z5307,Z2087,Z2087⟩,⟨(R Z2838 u87 87),(R Z5848 u126 126),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z395,(R (R Z4044 u8 8) u126 126),Z7405,Z395⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z4879 u8 8),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u107 Z2273 107),(R (R Z5426 u86 86) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3044 107),Z6312,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z614,(R (R Z4329 u86 86) u96 96),Z7623,Z614⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4976 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z5548 u87 87) u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,Z6801,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7077,(R u1 Z38 1)⟩,⟨(R Z988 u87 87),(R Z4642 u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1989,(R (R Z5229 u42 42) u87 87),Z1989,Z1989⟩,⟨(R u49 Z2682 49),(R (R (R Z5777 u42 42) u96 96) u126 126),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R Z7333 u16 16),(R u65 Z225 65)⟩,⟨Z1111,(R (R Z4789 u8 8) u96 96),Z1111,Z1111⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5325 u86 86) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2868,(R Z5866 u126 126),Z2868,Z2868⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4100 u42 42),Z7447,(R (R Z480 u14 14) u26 26)⟩,⟨Z1407,(R Z4898 u8 8),Z1407,Z1407⟩,⟨(R u109 Z2314 109),(R (R Z5466 u86 86) u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3091,Z6478,Z3091,Z3091⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z4368 u86 86),(R Z7684 u64 64),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1782,(R Z5017 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2521 113),(R (R Z5576 u42 42) u87 87),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,(R Z6858 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R Z7182 u16 16),(R u65 Z71 65)⟩,⟨Z1004,(R (R Z4688 u42 42) u126 126),Z1004,Z1004⟩,⟨Z2041,(R Z5269 u96 96),Z2041,Z2041⟩,⟨Z2748,Z5798,Z2748,Z2748⟩⟩,⟨⟨(R u78 Z284 78),Z3880,(R (R Z7352 u16 16) u64 64),(R u78 Z284 78)⟩,⟨Z1201,(R (R Z4812 u8 8) u86 86),Z1201,Z1201⟩,⟨(R u43 Z2218 43),(R (R Z5376 u42 42) u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2888,(R Z6070 u31 31),Z2888,Z2888⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4194 u86 86),(R Z7493 u31 31),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1433,Z4934,Z1433,Z1433⟩,⟨(R u109 Z2356 109),(R Z5483 u86 86),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3179 u64 64),Z6673,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z767,Z4478,(R (R Z7816 u31 31) u64 64),Z767⟩,⟨Z1861,(R Z5034 u126 126),Z1861,Z1861⟩,⟨(R u113 Z2553 113),(R Z5668 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3463,(R Z6920 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z156,Z3760,(R Z7296 u16 16),Z156⟩,⟨Z1027,(R Z4724 u126 126),Z1027,Z1027⟩,⟨Z2066,Z5288,Z2066,Z2066⟩,⟨Z2795,(R (R Z5826 u42 42) u126 126),Z2795,Z2795⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4009 u8 8) u96 96),(R Z7381 u16 16),(R Z349 u87 87)⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z4848 u8 8),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u107 Z2237 107),(R Z5405 u42 42),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2987 90),(R Z6248 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 Z557 107),Z4242,Z7558,(R u107 Z557 107)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u31 31),(R (R Z4956 u86 86) u96 96),(R (R (R u29 Z1490 29) u30 30) u31 31),(R (R (R u29 Z1490 29) u30 30) u31 31)⟩,⟨(R Z2457 u16 16),(R Z5502 u86 86),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3246,(R Z6769 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R Z828 u96 96),(R Z4563 u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1884,Z5051,Z1884,Z1884⟩,⟨(R u113 Z2617 113),(R Z5697 u42 42),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3528,Z6955,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7054 u16 16),(R u65 Z22 65)⟩,⟨Z957,(R Z4614 u126 126),Z957,Z957⟩,⟨Z1965,(R Z5213 u86 86),Z1965,Z1965⟩,⟨Z2669,(R Z5763 u96 96),Z2669,Z2669⟩⟩,⟨⟨Z187,Z3827,(R Z7320 u16 16),Z187⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z4772 u8 8),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2091,Z5311,Z2091,Z2091⟩,⟨Z2844,(R Z5854 u42 42),Z2844,Z2844⟩⟩,⟨⟨Z400,Z4060,Z7411,Z400⟩,⟨Z1362,(R (R Z4883 u8 8) u42 42),Z1362,Z1362⟩,⟨(R u107 Z2277 107),(R (R Z5430 u86 86) u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3054,Z6334,Z3054,Z3054⟩⟩,⟨⟨Z618,(R Z4338 u86 86),Z7647,Z618⟩,⟨(R Z1755 u42 42),Z4994,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2507 113),(R (R Z5553 u42 42) u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3322,(R Z6810 u31 31),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7129 u31 31),(R u1 Z42 1)⟩,⟨Z992,(R Z4652 u42 42),Z992,Z992⟩,⟨Z1993,(R (R Z5233 u87 87) u126 126),Z1993,Z1993⟩,⟨(R u113 Z2708 113),(R (R Z5781 u96 96) u126 126),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R Z7338 u16 16),(R u65 Z232 65)⟩,⟨Z1149,(R (R Z4797 u8 8) u126 126),Z1149,Z1149⟩,⟨Z2195,(R Z5335 u87 87),Z2195,Z2195⟩,⟨Z2873,Z5870,Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),Z4107,(R Z7452 u64 64),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨Z1411,(R Z4902 u8 8),Z1411,Z1411⟩,⟨(R u109 Z2319 109),(R (R Z5470 u86 86) u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3100,(R Z6532 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R Z4392 u87 87),(R Z7745 u31 31),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u107 Z1819 107),Z5021,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z5580 u87 87),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3412,Z6870,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R Z7186 u16 16),(R u1 Z91 1)⟩,⟨Z1008,Z4698,Z1008,Z1008⟩,⟨Z2047,(R Z5273 u96 96),Z2047,Z2047⟩,⟨Z2752,(R (R Z5805 u42 42) u126 126),Z2752,Z2752⟩⟩,⟨⟨Z315,Z3884,(R Z7357 u16 16),Z315⟩,⟨Z1206,(R (R Z4821 u8 8) u87 87),Z1206,Z1206⟩,⟨(R u43 Z2224 43),(R (R Z5380 u96 96) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2937 113),Z6110,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z512,Z4206,(R Z7504 u31 31),Z512⟩,⟨(R u90 Z1443 90),(R Z4938 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5489 u86 86),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3183 u30 30),(R Z6715 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z775,Z4494,Z7833,Z775⟩,⟨Z1867,Z5038,Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R Z5674 u42 42),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3488,(R Z6925 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3764,(R Z7301 u16 16),(R Z164 u8 8)⟩,⟨Z1031,(R Z4734 u8 8),Z1031,Z1031⟩,⟨(R Z2075 u8 8),(R Z5292 u42 42),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2807,Z5831,Z2807,Z2807⟩⟩,⟨⟨Z380,(R Z4016 u8 8),(R Z7385 u16 16),Z380⟩,⟨(R u90 Z1284 90),(R (R (R Z4862 u8 8) u42 42) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2241 107),Z5411,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(R Z6255 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z567,Z4252,Z7573,Z567⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z4960 u42 42) u86 86),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨Z2475,(R (R Z5506 u86 86) u126 126),Z2475,Z2475⟩,⟨Z3261,(R Z6775 u16 16),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4570 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1888,Z5055,Z1888,Z1888⟩,⟨Z2642,Z5701,Z2642,Z2642⟩,⟨Z3543,Z6967,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R Z7058 u16 16),(R u65 Z27 65)⟩,⟨Z970,(R Z4626 u42 42),Z970,Z970⟩,⟨Z1975,(R Z5217 u86 86),Z1975,Z1975⟩,⟨Z2674,(R Z5767 u96 96),Z2674,Z2674⟩⟩,⟨⟨Z191,Z3831,(R Z7325 u16 16),Z191⟩,⟨Z1096,(R Z4777 u8 8),Z1096,Z1096⟩,⟨Z2095,(R (R Z5317 u86 86) u96 96),Z2095,Z2095⟩,⟨Z2853,(R (R Z5858 u42 42) u126 126),Z2853,Z2853⟩⟩,⟨⟨Z404,(R Z4068 u87 87),Z7419,Z404⟩,⟨Z1388,(R (R Z4890 u8 8) u42 42),Z1388,Z1388⟩,⟨(R u45 Z2305 45),(R (R Z5448 u42 42) u86 86),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3074 u64 64),(R Z6400 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4352 u86 86),(R Z7662 u31 31),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1770,Z4999,Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R (R Z5564 u87 87) u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,Z6823,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,Z7165,(R u65 Z63 65)⟩,⟨Z996,(R Z4666 u126 126),Z996,Z996⟩,⟨Z2006,Z5250,Z2006,Z2006⟩,⟨(R u113 Z2718 113),(R Z5785 u96 96),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z244,Z3868,(R (R Z7342 u16 16) u64 64),Z244⟩,⟨Z1155,(R (R (R Z4803 u8 8) u86 86) u96 96),Z1155,Z1155⟩,⟨Z2204,(R Z5353 u96 96),Z2204,Z2204⟩,⟨Z2878,(R Z6000 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4112,(R Z7465 u31 31),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1419,(R Z4923 u87 87),Z1419,Z1419⟩,⟨(R u109 Z2325 109),(R Z5474 u86 86),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3104,Z6554,Z3104,Z3104⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R Z4408 u87 87),Z7760,(R u94 (R u78 Z717 78) 94)⟩,⟨Z1837,Z5025,Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R (R Z5584 u87 87) u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3420,Z6874,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R Z7230 u31 31),(R u65 Z117 65)⟩,⟨Z1018,Z4706,Z1018,Z1018⟩,⟨Z2051,(R Z5279 u42 42),Z2051,Z2051⟩,⟨Z2763,Z5813,Z2763,Z2763⟩⟩,⟨⟨Z330,(R Z3976 u8 8),(R (R Z7371 u16 16) u31 31),Z330⟩,⟨Z1216,(R (R Z4825 u8 8) u87 87),Z1216,Z1216⟩,⟨(R u107 Z2228 107),Z5385,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2957,(R Z6172 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u43 Z531 43),Z4220,(R Z7523 u31 31),(R u43 Z531 43)⟩,⟨(R u90 Z1453 90),Z4944,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5494 u42 42) u86 86),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6743,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z807 78),Z4504,(R Z7841 u64 64),(R u78 Z807 78)⟩,⟨Z1875,(R Z5043 u42 42),Z1875,Z1875⟩,⟨(R u49 Z2577 49),(R Z5685 u126 126),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3495,(R Z6930 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z172,Z3793,(R Z7305 u16 16),Z172⟩,⟨Z1035,(R (R Z4741 u8 8) u96 96),Z1035,Z1035⟩,⟨Z2079,(R Z5299 u42 42),Z2079,Z2079⟩,⟨Z2816,(R Z5835 u126 126),Z2816,Z2816⟩⟩,⟨⟨Z385,(R (R Z4026 u8 8) u42 42),(R Z7389 u16 16),Z385⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R (R Z4866 u8 8) u96 96) u126 126),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u43 Z2249 43),Z5416,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3016 43),(R Z6278 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4274 u96 96),Z7592,(R Z587 u16 16)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R Z4964 u86 86) u126 126),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨Z2481,(R Z5527 u87 87),Z2481,Z2481⟩,⟨Z3296,Z6781,Z3296,Z3296⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4578 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),Z5196,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2648,(R Z5705 u126 126),Z2648,Z2648⟩,⟨Z3553,Z6978,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,Z7068,(R u65 Z32 65)⟩,⟨(R Z983 u87 87),Z4632,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1982,(R Z5221 u86 86),Z1982,Z1982⟩,⟨Z2678,(R (R Z5772 u96 96) u126 126),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R Z7329 u16 16),(R u1 Z195 1)⟩,⟨Z1102,(R Z4781 u8 8),Z1102,Z1102⟩,⟨Z2100,(R (R Z5321 u42 42) u86 86),Z2100,Z2100⟩,⟨(R Z2864 u64 64),(R (R Z5862 u42 42) u126 126),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4084 u96 96),(R Z7426 u31 31),(R u65 Z437 65)⟩,⟨Z1397,(R Z4894 u8 8),Z1397,Z1397⟩,⟨(R u45 Z2310 45),(R (R Z5452 u86 86) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3080,(R Z6462 u31 31),Z3080,Z3080⟩⟩,⟨⟨(R u109 Z657 109),(R Z4360 u86 86),(R Z7677 u64 64),(R u109 Z657 109)⟩,⟨Z1778,(R Z5013 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R (R Z5572 u42 42) u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,Z6842,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z7176 u16 16),(R u65 Z67 65)⟩,⟨Z1000,(R Z4676 u42 42),Z1000,Z1000⟩,⟨Z2021,Z5255,Z2021,Z2021⟩,⟨(R u113 Z2726 113),Z5789,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3876,(R Z7348 u16 16),(R (R Z273 u8 8) u14 14)⟩,⟨Z1164,(R (R Z4808 u8 8) u86 86),Z1164,Z1164⟩,⟨(R u43 Z2213 43),(R Z5361 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2883,Z6012,Z2883,Z2883⟩⟩,⟨⟨(R u78 Z498 78),Z4120,Z7476,(R u78 Z498 78)⟩,⟨Z1423,Z4929,Z1423,Z1423⟩,⟨Z2329,(R Z5478 u86 86),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6616 u31 31),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4416 u87 87) u126 126),(R (R Z7807 u31 31) u64 64),(R (R Z747 u16 16) u31 31)⟩,⟨Z1853,(R Z5030 u42 42),Z1853,Z1853⟩,⟨(R u113 Z2549 113),(R Z5664 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3437,Z6905,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7279,(R u65 Z130 65)⟩,⟨Z1022,(R Z4716 u126 126),Z1022,Z1022⟩,⟨Z2057,(R Z5283 u126 126),Z2057,Z2057⟩,⟨(R (R Z2784 u86 86) u126 126),Z5819,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z341,(R (R Z3993 u8 8) u87 87),(R (R (R Z7376 u16 16) u31 31) u64 64),Z341⟩,⟨Z1246,(R (R Z4843 u8 8) u42 42),Z1246,Z1246⟩,⟨(R u107 Z2233 107),Z5398,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2972 u26 26) u42 42),(R Z6236 u16 16),(R (R Z2972 u26 26) u42 42),(R (R Z2972 u26 26) u42 42)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4232 u42 42),Z7546,(R u107 Z548 107)⟩,⟨(R Z1464 u96 96),(R Z4950 u126 126),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5498 u42 42) u86 86),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3239,(R Z6765 u16 16),Z3239,Z3239⟩⟩,⟨⟨(R u78 Z814 78),(R Z4554 u96 96),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1879,Z5047,Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R Z5693 u42 42),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,(R Z6938 u31 31),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z176,Z3800,(R Z7309 u16 16),Z176⟩,⟨Z1039,(R (R Z4745 u8 8) u42 42),Z1039,Z1039⟩,⟨Z2083,Z5303,Z2083,Z2083⟩,⟨Z2834,(R Z5839 u42 42),Z2834,Z2834⟩⟩,⟨⟨Z391,(R Z4034 u8 8),(R (R Z7394 u16 16) u64 64),Z391⟩,⟨(R u94 (R u90 Z1345 90) 94),(R (R Z4874 u8 8) u126 126),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u107 Z2269 107),(R (R Z5422 u86 86) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3035 107),(R (R Z6290 u16 16) u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z599,Z4296,(R (R Z7611 u31 31) u64 64),Z599⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z4971 u87 87),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨Z2485,(R (R Z5543 u87 87) u96 96),Z2485,Z2485⟩,⟨(R (R Z3313 u96 96) u126 126),Z6790,(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨Z906,(R Z4588 u96 96),Z906,Z906⟩,⟨(R u109 Z1931 109),(R Z5202 u42 42),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2652,(R (R Z5755 u42 42) u96 96),Z2652,Z2652⟩,⟨Z3561,Z6996,Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33211 ok33211)
