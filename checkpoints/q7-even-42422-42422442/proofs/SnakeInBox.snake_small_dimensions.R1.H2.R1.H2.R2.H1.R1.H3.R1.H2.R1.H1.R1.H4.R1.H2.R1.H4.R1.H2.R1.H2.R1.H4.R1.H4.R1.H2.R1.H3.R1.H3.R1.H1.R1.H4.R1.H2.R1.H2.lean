import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s36775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 7674701295563557027852) (lf 57349)) (node (lf 7181131819) (lf 98959536390160) (lf 1153051255569743928) (lf 7181131819)) (node (lf 15772262603) (lf 810734797835272222) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1004396184921784334) (lf 16040943787) (lf 16040943787))) (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 6936777493816350752788) (lf 79791760605864921497911300)) (node (lf 64325255864341) (lf 1135009369000722448) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418129) (lf 927840484519739432) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528306045013) (lf 1153044111562899498) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013756563) (lf 116559171977232) (lf 8560136017098110894116) (lf 12013756563)) (node (lf 103916399648939) (lf 7822230218754297856024) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885001) (lf 7527109351664846848054) (lf 16711885001) (lf 16711885001)) (node (lf 1153058410315186392) (lf 8707502788712033533960) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 33537050976269) (lf 10939531304) (lf 7674692304856976687146) (lf 33537050976269)) (node (lf 2105535) (lf 7516520476) (lf 2105535) (lf 2105535)) (node (lf 1990819) (lf 1144027563506401358) (lf 1990819) (lf 1990819)) (node (lf 70927023808609) (lf 6936615359831718608908) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1335435) (lf 3473723) (lf 738668407972724750) (lf 1335435)) (node (lf 1351139265865875468) (lf 900806791724777488) (lf 8781695117560772362300) (lf 1351139265865875468)) (node (lf 130305886871749) (lf 9297969747952281223198) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307833233612) (lf 1044951121959649300) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9597722763) (lf 3482023) (lf 9445579723841686962196) (lf 9597722763)) (node (lf 134702859460773) (lf 113257214492688) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 109957605818408) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 140751649374264) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117108257235077) (lf 107212585041944) (lf 8707908128071660404772) (lf 117108257235077)) (node (lf 9224227823600260169882) (lf 9150422813661565763608) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826971) (lf 1144014369366736950) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 9445471630853560107016) (lf 2072701) (lf 2072701))) (node (node (lf 6509813777) (lf 102265520914490) (lf 9445831937515448074282) (lf 6509813777)) (node (lf 112713432342661) (lf 918834384642424860) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 139646433362016) (lf 15638241477) (lf 15638241477)) (node (lf 3285391) (lf 6936714439023520940044) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9445534684546878291982) (lf 9463472261)) (node (lf 1466419) (lf 6442778640) (lf 9003056057440805912656) (lf 1466419)) (node (lf 1695823) (lf 837756399626174494) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 1044957720103157796) (lf 17114718439) (lf 17114718439))) (node (node (lf 9463480452) (lf 3375485) (lf 8781397866791225835556) (lf 9463480452)) (node (lf 135802505322663) (lf 1144050653250650128) (lf 135802505322663) (lf 135802505322663)) (node (lf 974937) (lf 139646433361960) (lf 974937) (lf 974937)) (node (lf 16712130803) (lf 1062953972912513086) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 112163272884252) (lf 1062940778772758566) (lf 12282159251)) (node (lf 16980091061) (lf 9298113859841822457880) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1144016568390123578) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719037) (lf 8707628889501600137224) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3557105701) (lf 13087146080) (lf 8781505960878864318514) (lf 3557105701)) (node (lf 8486430125394151096454) (lf 927851479636181020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 1004406080123928584) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 6936741460621285212172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 6567779561946705330196) (lf 11208302727)) (node (lf 1482805) (lf 837769590141796368) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 954849988864278558) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323209296) (lf 116009885696042) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9346855575561) (lf 107212584452112) (lf 7674647265562168016932) (lf 9346855575561)) (node (lf 11511025036863824265240) (lf 6641539518842936737816) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1630359) (lf 9150485879449511854132) (lf 1630359) (lf 1630359)) (node (lf 113643749955258445950943288) (lf 1153051261945249900) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118757524684936) (lf 819744752982736926) (lf 8707908129171172032550) (lf 118757524684936)) (node (lf 17114325175) (lf 900806791724777500) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 927853680941187148) (lf 827459) (lf 827459)) (node (lf 115457138711704186097745982) (lf 8707709954294892953608) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 15503515783) (lf 711652306021711888) (lf 1153024867290284088) (lf 15503515783)) (node (lf 114912455598217) (lf 1144027563506122780) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 116007872430092) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162407) (lf 855760899175546892) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 8560226075896518934540) (lf 155659)) (node (lf 1053944578863022218) (lf 112155286536208) (lf 8560145037491505184828) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 927828389891735582) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 1004407180038225934) (lf 1941613) (lf 1941613))) (node (node (lf 110511187370119) (lf 3342697) (lf 9002812830075578630164) (lf 110511187370119)) (node (lf 64324987297813) (lf 954873077803057168) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 1144013269854748712) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434528969722038816768052) (lf 1044951123972915250) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29139004497941) (lf 10939662352) (lf 9445579732637779984420) (lf 29139004497941)) (node (lf 138001394393259) (lf 7379517368183718068248) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007709) (lf 7527172402059630149686) (lf 1007709) (lf 1007709)) (node (lf 8389615675) (lf 8707529810309797806088) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572064459407374) (lf 954870335466537012) (lf 9445579735936314867754) (lf 86441664369572064459407374)) (node (lf 565315) (lf 819754091852234780) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 116555749523540) (lf 7315726437) (lf 7315726437)) (node (lf 70926889525345) (lf 6051198665889813790732) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 7158066364012550996100) (lf 3195197) (lf 8707601871202370748430) (lf 7158066364012550996100)) (node (lf 1958059) (lf 86867861291024) (lf 9003074060844199149628) (lf 1958059)) (node (lf 130306960662733) (lf 7600878300367170224158) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 950352990869733412) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 3228021) (lf 9003056024455457079316) (lf 10403045515)) (node (lf 1098981675319574692) (lf 116555749425168) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134704738771141) (lf 1117004865827602472) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 950367286131720252) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954846693886673028) (lf 89620801110044) (lf 9445795905419894161444) (lf 954846693886673028)) (node (lf 68723570860085) (lf 900803494800850968) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056395) (lf 900822186498523194) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658419804) (lf 7010510420318724866056) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509764625) (lf 109964249792584) (lf 1044932977064607794) (lf 6509764625)) (node (lf 117111747289221) (lf 1116992771199516700) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1135043453861691504) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 8707601870102859120652) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 1062927584633225230) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 139646432772112) (lf 9003074085033454960744) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 7822320294045380313118) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946281) (lf 1153037514090479652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112159649513604) (lf 3473789) (lf 6936741473815424745508) (lf 112159649513604)) (node (lf 1107986125593821334) (lf 810731499300290584) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777875) (lf 7527091336166825705524) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 1153044112905076798) (lf 17114783987) (lf 17114783987))) (node (node (lf 6715326495144419672198) (lf 10939531292) (lf 7674692302657953431590) (lf 6715326495144419672198)) (node (lf 69823216705591) (lf 1134990677303361560) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353229) (lf 918844281589432392) (lf 16980353229) (lf 16980353229)) (node (lf 139104664395965) (lf 7674647250169005228040) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125356406513826) (lf 138551552344160) (lf 9003056040948131495986) (lf 125356406513826)) (node (lf 44535120437257) (lf 1117002666804314140) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 936823495659749384) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 8707628891700623392780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 8707601874500905631764) (lf 13355835527)) (node (lf 64325255864371) (lf 100062001020944) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523155985) (lf 86868935573534) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 950363986388828202) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898505) (lf 89620801110032) (lf 9002812838871671652388) (lf 44531361898505)) (node (lf 11511308765289616048152) (lf 7600770210677578252312) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510288981) (lf 927840485727911988) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955257345633878072) (lf 5460866824533992112136) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1946378251) (lf 900827138461597726) (lf 7010564482205951082538) (lf 1946378251)) (node (lf 12819325111) (lf 86867861291036) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 1117004865827766348) (lf 1892581) (lf 1892581)) (node (lf 141304358985919) (lf 8560145008904202862600) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 22542605918217) (lf 837753097467133968) (lf 1071961172301299768) (lf 22542605918217)) (node (lf 128107132035209) (lf 1135023662652096540) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080093896) (lf 1004407179904008204) (lf 136355080093896) (lf 136355080093896)) (node (lf 3309863) (lf 1062926485121597452) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 9003056020057410568204) (lf 1204357)) (node (lf 4093992973) (lf 7516422160) (lf 7674728343549600366652) (lf 4093992973)) (node (lf 44535388872717) (lf 1144001175226744862) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 1153044109683851278) (lf 8389533805) (lf 8389533805))) (node (node (lf 109960357789828) (lf 3244399) (lf 936830091722686484) (lf 109960357789828)) (node (lf 93091568025198314593222676) (lf 1135017065582231568) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027440328) (lf 100063074762792) (lf 14027440328) (lf 14027440328)) (node (lf 136905641320629) (lf 116011093688376) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46732801187861) (lf 138549404860432) (lf 9002866882067200196644) (lf 46732801187861)) (node (lf 138001528610987) (lf 819738702581776408) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608356753915930) (lf 9298077847537477845046) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980599019) (lf 6567779555349635563528) (lf 16980599019) (lf 16980599019))) (node (node (lf 999903581552459918) (lf 1116999922052169780) (lf 8560226092389193351210) (lf 999903581552459918)) (node (lf 1663171) (lf 954862082686615580) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1117009263874408532) (lf 7852630117) (lf 7852630117)) (node (lf 17249067257) (lf 6936642381429482881036) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 2483101701) (lf 3277119) (lf 8707610878401625505806) (lf 2483101701)) (node (lf 1564815) (lf 1144001175226662928) (lf 8707800055974254477374) (lf 1564815)) (node (lf 130305886822541) (lf 9150404802561591132190) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856897103) (lf 116009483042852) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13624500363) (lf 3375481) (lf 6272640672762163413028) (lf 13624500363)) (node (lf 34638441930803) (lf 7516979216) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704470204565) (lf 116555749425192) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150688575524852891828) (lf 1044957721713770556) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087250813060) (lf 107214463729692) (lf 8707628905994274553894) (lf 954862087250813060)) (node (lf 4094074909) (lf 9298077831044803428376) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 9371873833230728282170) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 8781397851398063046664) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 319523) (lf 113260637192270) (lf 7010609522600271380530) (lf 319523)) (node (lf 8412670170696942895236) (lf 918836583665713180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 950336496316022792) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293449) (lf 747674507715854348) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 9445579720543152078862) (lf 13221666949)) (node (lf 102816485367955) (lf 918833285130780688) (lf 9445831974898843418734) (lf 102816485367955)) (node (lf 131405666967695) (lf 9371846796239801221150) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 122606687027238) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 8560054952304818077732) (lf 9961376916589078724614)) (node (lf 66524279136309) (lf 927825091356753944) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777815) (lf 837768493180338228) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 1062977069569114216) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 136350381572124) (lf 9002857875967457067046) (lf 31337759285257)) (node (lf 1432213954964701238) (lf 1143997876692451352) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1040479) (lf 927851481917931592) (lf 1040479) (lf 1040479)) (node (lf 9445872513900345000124) (lf 1044909887320424456) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 136352529055856) (lf 9445831941913494585394) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 112156629106716) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 1071979315988381704) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522845) (lf 6936777489418304241676) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3440993) (lf 6936723450620822208532) (lf 1122313)) (node (lf 29140480991253) (lf 1144014369366392848) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192783) (lf 1116979577060458526) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 1004417077522071594) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435957261) (lf 107214463729680) (lf 936838887815708708) (lf 5435957261)) (node (lf 33539064487979) (lf 9150296712871999160344) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 1135006070466150452) (lf 6510288969) (lf 6510288969)) (node (lf 141303956283625) (lf 630578718380752904) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10671579275) (lf 89620801781790) (lf 9445534699940041080874) (lf 10671579275)) (node (lf 17114325179) (lf 1144001175226662940) (lf 17114325179) (lf 17114325179)) (node (lf 1876131) (lf 1135019264605814860) (lf 1876131) (lf 1876131)) (node (lf 9445881521099197104318) (lf 8781587002582412951560) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57727112241161) (lf 954846689523597328) (lf 1044949469739221048) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 138546787385372) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 1062972117002059788) (lf 7315742763) (lf 7315742763)) (node (lf 3195179) (lf 7010609501709550452748) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 9445831921022773657612) (lf 1204359)) (node (lf 7315365925) (lf 86864103194640) (lf 8707800054874742849596) (lf 7315365925)) (node (lf 100344827939109294114947084) (lf 7822230222052832739358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 950352989795991572) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1138699) (lf 3375473) (lf 7010609506107596963860) (lf 1138699)) (node (lf 99517816152213) (lf 112157702848528) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 927843783054671912) (lf 1728707) (lf 1728707)) (node (lf 139104933028053) (lf 127557509644344) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99516071190675) (lf 89620398440472) (lf 8707800041680603316260) (lf 99516071190675)) (node (lf 9224227824150620029098) (lf 7527109335172172431384) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056413) (lf 954863184077553718) (lf 2056413) (lf 2056413)) (node (lf 17114816699) (lf 7674584199774221926408) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080612369) (lf 100066497658934) (lf 9003056036550084984874) (lf 2080612369)) (node (lf 97926681079912863791333380) (lf 1135006070465789980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 9372062998708729348180) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 6125057699778824273932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 8707628892800135020558) (lf 4630618117)) (node (lf 16040419495) (lf 109955994943504) (lf 8707800059272789360708) (lf 16040419495)) (node (lf 8707800064226900869260) (lf 7527109338470707314718) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503521126143666995278) (lf 950363985986175012) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 42333143965709) (lf 3473785) (lf 7010510435711887654948) (lf 42333143965709)) (node (lf 65424767508519) (lf 136347495825424) (lf 65424767508519) (lf 65424767508519)) (node (lf 9002984002601856041108) (lf 138546787385384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147507) (lf 1098994320172548156) (lf 8121147507) (lf 8121147507))) (node (node (lf 10671562903) (lf 107214866432028) (lf 846767993437749286) (lf 10671562903)) (node (lf 11658900734477227950108) (lf 927825093638864920) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6510321693) (lf 1135009369001033786) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245757) (lf 6936741458422261956616) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1368227) (lf 1117009268907638868) (lf 9445579740334361378866) (lf 1368227)) (node (lf 13893181639) (lf 1116994970222805020) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 950352988990685192) (lf 16040927463) (lf 16040927463)) (node (lf 3162383) (lf 8707610877302113878028) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 9445795893325266255886) (lf 2617319431)) (node (lf 8929061901273753084066) (lf 98963563118608) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8191291231262545068174) (lf 9371864810638310735902) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926084186193) (lf 1044957720237375526) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10671480967) (lf 3506559) (lf 9445498667844487168036) (lf 10671480967)) (node (lf 31339638497305) (lf 1116976278524887064) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827015) (lf 9371783757939645825076) (lf 1827015) (lf 1827015)) (node (lf 70926621122617) (lf 1153049062116687976) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 84122707067016) (lf 139648916504604) (lf 8560226090190170095654) (lf 84122707067016)) (node (lf 12819325087) (lf 86864103194652) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 1135017065582428232) (lf 1826975) (lf 1826975)) (node (lf 2089087) (lf 7010609499510527197192) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120682653817520134) (lf 1135043458626453624) (lf 1044938474622779448) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 954876376337989660) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 950350790235832332) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 8707664920497642422284) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926016521) (lf 3162467) (lf 6936741465019331723284) (lf 40134926016521)) (node (lf 33538930286613) (lf 954865381221548048) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843418185) (lf 9372062969021915398174) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528306159701) (lf 1071972721200316458) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10134659219) (lf 107214866432016) (lf 1098968476816965668) (lf 10134659219)) (node (lf 94905178115550791936065562) (lf 954846689523728408) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120901657) (lf 1144013269855240244) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812360920) (lf 8707493781512778776584) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 837756402512576650) (lf 1135014319085289502) (lf 1062942977796014122) (lf 837756402512576650)) (node (lf 140200551833759) (lf 109955994943516) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 1135020364117311566) (lf 1990891) (lf 1990891)) (node (lf 70927023841401) (lf 9445831918823750402056) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 57728185999369) (lf 1134990677302771728) (lf 1062977062656868408) (lf 57728185999369)) (node (lf 5302231115) (lf 139646433361948) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 950349690858405902) (lf 15906726091) (lf 15906726091)) (node (lf 3391789) (lf 8707709956493916209164) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 8707718963693170966540) (lf 155653)) (node (lf 10994736881380117200906) (lf 100059182235664) (lf 1153055653616320568) (lf 10994736881380117200906)) (node (lf 13758980235) (lf 819741997224230942) (lf 13758980235) (lf 13758980235)) (node (lf 16846250155) (lf 122605076414478) (lf 16846250155) (lf 16846250155))) (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 7010564470111323176980) (lf 79791760605869319544422404)) (node (lf 33538661720085) (lf 1144016568389681168) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192777) (lf 98962489376808) (lf 62128917192777) (lf 62128917192777)) (node (lf 66528305913909) (lf 950362887414054962) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7748434236364146507923) (lf 116561319460880) (lf 8707709969688055742500) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 810731502253277208) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564270233) (lf 837769592691966006) (lf 14564270233) (lf 14564270233)) (node (lf 1153058410180968664) (lf 6272559592575707807752) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 85837127663780156267462668) (lf 13087014952) (lf 8560136020396645777450) (lf 85837127663780156267462668)) (node (lf 2105533) (lf 136347495235612) (lf 2105533) (lf 2105533)) (node (lf 1597603) (lf 9298276019115222040654) (lf 1597603) (lf 1597603)) (node (lf 70927023743073) (lf 8559928838321111941132) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1597579) (lf 3506491) (lf 6936714440123032567822) (lf 1597579)) (node (lf 1400999) (lf 918821190502694928) (lf 9003056046445689634876) (lf 1400999)) (node (lf 130305886871693) (lf 6863008537417445982238) (lf 130305886871693) (lf 130305886871693)) (node (lf 138554371817676) (lf 1062965520469164052) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 10403029131) (lf 3506545) (lf 9002866873271107174420) (lf 10403029131)) (node (lf 134702859460757) (lf 1117005965339246608) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632900) (lf 1117002666804314152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 140752454680632) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136316053) (lf 107212585173016) (lf 8781695104366632828964) (lf 117110136316053)) (node (lf 1548349) (lf 9297996766251510611992) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 1144014369366868022) (lf 1728715) (lf 1728715)) (node (lf 70926889558125) (lf 6567788562548890320904) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946361873) (lf 107214866743354) (lf 846774590507515954) (lf 1946361873)) (node (lf 125908377215173) (lf 954863182198259740) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 1135043453861691488) (lf 15638241445) (lf 15638241445)) (node (lf 3293443) (lf 7010501415318493364236) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 846754799298215950) (lf 10000343173)) (node (lf 32439284441139) (lf 7516520464) (lf 9003074071839315427408) (lf 32439284441139)) (node (lf 61028331806795) (lf 9150422816960100646942) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911055) (lf 1062965521542905892) (lf 16040911055) (lf 16040911055))) (node (node (lf 112159649513604) (lf 3391869) (lf 9445480653445977653284) (lf 112159649513604)) (node (lf 855784546461073558) (lf 1144052852273938448) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680007) (lf 1135043453861691432) (lf 680007) (lf 680007)) (node (lf 17114800375) (lf 1062965523287736382) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671546503) (lf 113262784528412) (lf 1071947978161717286) (lf 10671546503)) (node (lf 138551150198964) (lf 9371900836136794882072) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389369885) (lf 9298276008120105762874) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653533) (lf 9445498652451324379144) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274414891845003001860) (lf 136350381572192) (lf 9445588747533616136242) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 954873077803057180) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1004407179635572744) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 7010528436916257636364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 738671706507608084) (lf 13355786375)) (node (lf 33538930286643) (lf 918834384642424848) (lf 33538930286643) (lf 33538930286643)) (node (lf 44535523156041) (lf 954849989938020382) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577380161132188991568) (lf 122606955462698) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1140973581) (lf 10938974224) (lf 8560090981101837107236) (lf 1140973581)) (node (lf 11511308765289750364200) (lf 6715326495137909162008) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2023575) (lf 9298059832039456702516) (lf 2023575) (lf 2023575)) (node (lf 113643749955258445950812216) (lf 1153052361456877678) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118757524668552) (lf 878301993499017246) (lf 8781713119864653971494) (lf 118757524668552)) (node (lf 1564831) (lf 918821190502694940) (lf 1564831) (lf 1564831)) (node (lf 876647) (lf 954875277631717452) (lf 876647) (lf 876647)) (node (lf 115457138711701987074490430) (lf 8781496930589865377800) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 127005875298439) (lf 83565568262160) (lf 882809985133166648) (lf 127005875298439)) (node (lf 128107668906181) (lf 116554675683356) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425608) (lf 122604942196748) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211559) (lf 882782497342423052) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 8707800028486463782924) (lf 77978150488493595035746308)) (node (lf 4093992997) (lf 113254932381712) (lf 8707718990081450033212) (lf 4093992997)) (node (lf 1679437) (lf 86867861372958) (lf 1679437) (lf 1679437)) (node (lf 7584194667) (lf 1062965520066510862) (lf 7584194667) (lf 7584194667))) (node (node (lf 110511187370117) (lf 3195245) (lf 9445534687845413175316) (lf 110511187370117)) (node (lf 93089501971846011145191444) (lf 109957605818384) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912858317001) (lf 837769590141796392) (lf 114912858317001) (lf 114912858317001)) (node (lf 112434676557187076642734132) (lf 1062965522482430002) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46731190542357) (lf 13087146000) (lf 8560145024297365651492) (lf 46731190542357)) (node (lf 105015911276715) (lf 7527091320773662916632) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 900819987475267638) (lf 761883) (lf 761883)) (node (lf 8523833403) (lf 9445399573259522048008) (lf 8523833403) (lf 8523833403))) (node (node (lf 87421577519247) (lf 98966986031156) (lf 8560145027595900534826) (lf 87421577519247)) (node (lf 614467) (lf 837768490630152220) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1117009263874277460) (lf 7852597349) (lf 7852597349)) (node (lf 70926621089889) (lf 6124985642184786214924) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1089541) (lf 3244349) (lf 9445471634152094990350) (lf 1089541)) (node (lf 1564839) (lf 86868935032848) (lf 9445795918614033694780) (lf 1564839)) (node (lf 121510062301325) (lf 7822239229252087496734) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574827) (lf 1004396186398179364) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11476787339) (lf 3277173) (lf 9003074038853966594068) (lf 11476787339)) (node (lf 1098981675319574676) (lf 1117009263874179088) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311307415701) (lf 113256140750888) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298276040563618513108) (lf 950373883201585212) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954862087250813074) (lf 107212987154460) (lf 9445831934216913190948) (lf 954862087250813074)) (node (lf 4094124061) (lf 900803495874592792) (lf 4094124061) (lf 4094124061)) (node (lf 1663131) (lf 7822338323837052616762) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672658419772) (lf 7674593206973476683784) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1297053187236364304) (lf 112163273048140) (lf 1062947375842525234) (lf 1297053187236364304)) (node (lf 125908377182341) (lf 1135007169977434140) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547845) (lf 1144050653250650224) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 8781388846397831544844) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 8560136005003482988558) (lf 11074117765)) (node (lf 102816619602099) (lf 819754091852234768) (lf 9445795942803289505896) (lf 102816619602099)) (node (lf 100948774286038799349235726) (lf 900806793335734302) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 70926084202605) (lf 1153044111160246308) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 13691363460) (lf 3506557) (lf 7010528450110397169700) (lf 13691363460)) (node (lf 1107989974220062870) (lf 819738698689249304) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827033) (lf 819754094670823476) (lf 1827033) (lf 1827033)) (node (lf 16577880247) (lf 1062965523690389572) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 13087014940) (lf 8560136018197622521894) (lf 1253401)) (node (lf 69823216705567) (lf 1143997876692320280) (lf 69823216705567) (lf 69823216705567)) (node (lf 138553297895628) (lf 918844282663174216) (lf 138553297895628) (lf 138553297895628)) (node (lf 139104127525053) (lf 846751500763332616) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125355399856260) (lf 139648916504672) (lf 9445777898717966041138) (lf 125355399856260)) (node (lf 57730333745221) (lf 1135017065582231580) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 1004417075240370184) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 8781415867995595816972) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 9002749779680795328532) (lf 11208417415)) (node (lf 33538661834789) (lf 100063074762768) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750412361) (lf 1116979577060327454) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 1004407181917274154) (lf 16846332147) (lf 16846332147))) (node (node (lf 5435957263) (lf 86865915133968) (lf 9445534696641506197540) (lf 5435957263)) (node (lf 1531963) (lf 7822131139562495524888) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 954862083492184116) (lf 5973385289) (lf 5973385289)) (node (lf 141303956300021) (lf 6051162634893771505672) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 3959660571) (lf 918841536971112478) (lf 8560090984400371990570) (lf 3959660571)) (node (lf 105015911309471) (lf 86868935032860) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 1135019264605683788) (lf 1925349) (lf 1925349)) (node (lf 140204578824383) (lf 7674728314962298044424) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112241189) (lf 900803493189845008) (lf 1098982770468175928) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 1144030862041055260) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355080077512) (lf 950367282910494732) (lf 136355080077512) (lf 136355080077512)) (node (lf 3326247) (lf 1071933684510556172) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 9445777877827245113356) (lf 1335429)) (node (lf 7315365931) (lf 136347495137296) (lf 8707746011679214305340) (lf 7315365931)) (node (lf 59928820162573) (lf 6862999530218191224862) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194637) (lf 950349691261059092) (lf 7584194637) (lf 7584194637))) (node (node (lf 900803497552822404) (lf 3260783) (lf 1062930883168108564) (lf 900803497552822404)) (node (lf 103915996995749) (lf 1144024264971190288) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027423944) (lf 1116992771199516712) (lf 14027423944) (lf 14027423944)) (node (lf 139104664576213) (lf 122608163455032) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83417800140907063963435012) (lf 138551552344080) (lf 9445588739837034741796) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 9150404799263056248856) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827037) (lf 9371864823832450269238) (lf 1827037) (lf 1827037)) (node (lf 16980598971) (lf 738665109437841416) (lf 16980598971) (lf 16980598971))) (node (node (lf 999903581552427150) (lf 1135006073083625524) (lf 8707800044979138199594) (lf 999903581552427150)) (node (lf 1613893) (lf 98962489376796) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1135023662652325972) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 8559955859918876213260) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630585349) (lf 3326271) (lf 765690005736996878) (lf 4630585349)) (node (lf 1958079) (lf 98959536488464) (lf 8707908142365311565886) (lf 1958079)) (node (lf 130306960629901) (lf 9297978755151535980574) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574799) (lf 122606552809508) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 6567788577942053109796) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 136347495694352) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 1117009263874179112) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 1062965523153518652) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3691192343) (lf 100066497314844) (lf 9445498668943998795814) (lf 3691192343)) (node (lf 8389107765) (lf 9371864807339775852568) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 954865382027067450) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792886373586534460) (lf 9445480638052814864392) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 352291) (lf 113262784675918) (lf 8560136024794692288562) (lf 352291)) (node (lf 8412670172895966150788) (lf 954865381221548060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1004379691844468744) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 6936723446222775697420) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 8560226076996030562318) (lf 13221798021)) (node (lf 102816619585683) (lf 927840484519739408) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717199) (lf 7822338308443889827870) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926084202577) (lf 950362886608748582) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 9961593089371192508422) (lf 3408255) (lf 8707628904894762926116) (lf 9961593089371192508422)) (node (lf 31339772715033) (lf 954846689523630104) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728711) (lf 837768494254080052) (lf 1728711) (lf 1728711)) (node (lf 9372063017957968363702) (lf 1062977070374420584) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3825410057) (lf 136352529055772) (lf 9445579733737291612198) (lf 3825410057)) (node (lf 1432213954964668446) (lf 9298275989428408090648) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 778271) (lf 954873078608461896) (lf 778271) (lf 778271)) (node (lf 9445872513899808129212) (lf 1062924286098341896) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10846928731713944436742) (lf 138551552344176) (lf 855787287454646328) (lf 10846928731713944436742)) (node (lf 99135754527527676485877768) (lf 112157702848540) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820872) (lf 1004380791624548364) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 7010564465713276665868) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134925950983) (lf 3473761) (lf 8707610881700160389140) (lf 40134925950983)) (node (lf 64324987412517) (lf 900822184887795728) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412305) (lf 1134993975838375966) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 1044951123436044330) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435957257) (lf 100066497314832) (lf 1044925280483213348) (lf 5435957257)) (node (lf 34638576115755) (lf 9297870665461944008728) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120967257) (lf 1144013269855109172) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283609) (lf 6936606350433440595976) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550660251) (lf 107212987826206) (lf 846770192461004842) (lf 12550660251)) (node (lf 140200551866527) (lf 98959536488476) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925351) (lf 1144026463994773580) (lf 1925351) (lf 1925351)) (node (lf 9445881518900173848766) (lf 9002947931467330224136) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 31338833158153) (lf 83569326358544) (lf 1062963868517138488) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 139646433230876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 1098994316951322636) (lf 7449960491) (lf 7449960491)) (node (lf 3244331) (lf 7231970430594467725324) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 9002677718788222386190) (lf 1335431)) (node (lf 7315169293) (lf 810734797835190288) (lf 8781587031169715273788) (lf 7315169293)) (node (lf 100344827939109294114897932) (lf 810734800788160542) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 116008409301012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1006739467) (lf 3408241) (lf 8560136008302017871892) (lf 1006739467)) (node (lf 134702322573477) (lf 1135019264605519888) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 102261024309288) (lf 1990867) (lf 1990867)) (node (lf 139104933028021) (lf 127558314950712) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117108257235091) (lf 107212584484888) (lf 8781587017975575740452) (lf 117108257235091)) (node (lf 9224227824150620029082) (lf 7600896311467144855576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810587) (lf 100063075106870) (lf 1810587) (lf 1810587)) (node (lf 16846315707) (lf 8560027915313891016712) (lf 16846315707) (lf 16846315707))) (node (node (lf 6509813789) (lf 107214598307894) (lf 9445777894319919530026) (lf 6509813789)) (node (lf 97926681115941660810297348) (lf 1144013269854748700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 9372081013107238862932) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 6272631652368769122316) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 9445498655749859262478) (lf 2483200005)) (node (lf 16040419471) (lf 112155286634512) (lf 9445795923012080205892) (lf 16040419471)) (node (lf 8707854109071898132620) (lf 7600896314765679738910) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584176538450182222) (lf 1004407181514620964) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5167521805) (lf 3506553) (lf 7674593222366639472676) (lf 5167521805)) (node (lf 34638307680295) (lf 138546787516432) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 139646433230888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 1153037515701092412) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893319) (lf 109962102112284) (lf 855775192826708006) (lf 10268893319)) (node (lf 12685107381) (lf 954846690329395224) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 1144016568389992506) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180221) (lf 7010528434717234380808) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1400995) (lf 1135023667417153620) (lf 7674701316454277955634) (lf 1400995)) (node (lf 15503794375) (lf 1135009369000722460) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 950357387037261832) (lf 16577798375) (lf 16577798375)) (node (lf 3293455) (lf 9445480640251838119948) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 9445831922122285285390) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 1116991671687872528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125297806) (lf 927828391100006430) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084153425) (lf 1062965521677123622) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 13892706439) (lf 3539327) (lf 801730897383931940) (lf 13892706439)) (node (lf 66524279119913) (lf 1134990677302804504) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023647) (lf 7600959377255090946100) (lf 2023647) (lf 2023647)) (node (lf 66528306077753) (lf 1071986467847127148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972861642219094152) (lf 139651063988252) (lf 8707800042780114944038) (lf 972861642219094152)) (node (lf 17114325179) (lf 810734797835190300) (lf 17114325179) (lf 17114325179)) (node (lf 8657838161) (lf 1144024264971386952) (lf 8657838161) (lf 8657838161)) (node (lf 70927023726655) (lf 7231970428395444469768) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 10847144912192639614982) (lf 1144050657881211000) (lf 1062952873400696888) (lf 10847144912192639614982)) (node (lf 114912455614601) (lf 113256140750876) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487591464) (lf 950352989259120652) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260709) (lf 9002812825677532119052) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 9002776801278559600660) (lf 40134926082057)) (node (lf 64325524332597) (lf 102261024309264) (lf 64325524332597) (lf 64325524332597)) (node (lf 44535388905489) (lf 9372080983420424912926) (lf 44535388905489) (lf 44535388905489)) (node (lf 64329148440629) (lf 1071979318270083114) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10403094675) (lf 112163272884240) (lf 1153011673150717988) (lf 10403094675)) (node (lf 105016045559987) (lf 83569326489624) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368585) (lf 9298276004821570879540) (lf 14564368585) (lf 14564368585)) (node (lf 1153058410315284712) (lf 9445363544462503018504) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1946329101) (lf 1144021518340046878) (lf 1098971775351849002) (lf 1946329101)) (node (lf 17114325151) (lf 112155286634524) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 1144027563506270286) (lf 1925315) (lf 1925315)) (node (lf 70927023841393) (lf 6051171644292049518604) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10920940888539839889416) (lf 1143997876691730448) (lf 1099005860212703288) (lf 10920940888539839889416)) (node (lf 5302214667) (lf 1135043453861691420) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 1004392886386851854) (lf 15906726059) (lf 15906726059)) (node (lf 3440941) (lf 8781496932788888633356) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 90119) (lf 3277107) (lf 9445588726642895208460) (lf 90119)) (node (lf 12550758539) (lf 102258473926672) (lf 7231979464182001549372) (lf 12550758539)) (node (lf 15772278987) (lf 837756396002148382) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 950362884998135822) (lf 15772246187) (lf 15772246187))) (node (node (lf 79791760605869320014209030) (lf 3211625) (lf 7674647256766074994708) (lf 79791760605869320014209030)) (node (lf 64325524299813) (lf 918844280247222288) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750363153) (lf 98963563118632) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329169461) (lf 1004407182454145074) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 10939531280) (lf 8781496945983028166692) (lf 1220629)) (node (lf 138001394393267) (lf 810731503327019032) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711884953) (lf 837769593765707830) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 6936642379230459625480) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 139648916504616) (lf 8707709972986590625834) (lf 1302559)) (node (lf 17181425852) (lf 138546786926620) (lf 17181425852) (lf 17181425852)) (node (lf 8929278100447367282850) (lf 9372062995410194464846) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 70926889590897) (lf 8707502790911056789516) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1335443) (lf 3522875) (lf 7674584203072756809742) (lf 1335443)) (node (lf 1564843) (lf 927828389891653648) (lf 9445777904215524180028) (lf 1564843)) (node (lf 130306155323589) (lf 7379517371482252951582) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 1153037513016737812) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476770955) (lf 3178869) (lf 8707800032884510294036) (lf 11476770955)) (node (lf 134702322458773) (lf 1135020364117164048) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 112156629106728) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 950363987596787772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283269) (lf 1135014318682636312) (lf 8781713118765142343716) (lf 117110136283269)) (node (lf 4094124085) (lf 7527172385566955733016) (lf 4094124085) (lf 4094124085)) (node (lf 2056403) (lf 9298276005921082507318) (lf 2056403) (lf 2056403)) (node (lf 70926889558077) (lf 747672308692598792) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6509797401) (lf 102265521045562) (lf 855781789896474674) (lf 6509797401)) (node (lf 117111478853765) (lf 100062001020956) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1144050653250650208) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 7674584201973245181964) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3424585) (lf 855761998687174670) (lf 11074084997)) (node (lf 92484965266054652776169490) (lf 136347495235600) (lf 9445795929609149972560) (lf 92484965266054652776169490)) (node (lf 61028331806735) (lf 9297996769550045495326) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718415) (lf 1062972118612672548) (lf 17114718415) (lf 17114718415))) (node (node (lf 112159649513604) (lf 3416479) (lf 6567806592340562624548) (lf 112159649513604)) (node (lf 1107989974220161190) (lf 711652306021744664) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974919) (lf 1144050653250650152) (lf 974919) (lf 974919)) (node (lf 16712130791) (lf 1062972120357503038) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282224791) (lf 116559171977244) (lf 1153012772662345766) (lf 12282224791)) (node (lf 1564735) (lf 83570400690200) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 9372062984415078187066) (lf 14832804045) (lf 14832804045)) (node (lf 141304224653501) (lf 801715504221143048) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125906229436549) (lf 136352529055840) (lf 9445669812326908952626) (lf 125906229436549)) (node (lf 57729259987013) (lf 109957605818396) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 936823494854443016) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 7674611223571009454092) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 6936714443421567451156) (lf 10134610055)) (node (lf 31339638579237) (lf 927841584031383568) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412365) (lf 9150539910550412492830) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 950362886877184042) (lf 1990771) (lf 1990771))) (node (node (lf 44531361898509) (lf 13086457872) (lf 8707664933691781955620) (lf 44531361898509)) (node (lf 11511308765289750364184) (lf 6862900447727854010392) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9076798002143725928598) (lf 918833286473154612) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643491687329514818043960) (lf 1153055659186454644) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269787) (lf 837759151492251678) (lf 801734195918815274) (lf 1269787)) (node (lf 2089151) (lf 927828389891653660) (lf 2089151) (lf 2089151)) (node (lf 942183) (lf 9371900864724097204300) (lf 942183) (lf 942183)) (node (lf 115457101795695841518534718) (lf 9445579717244617195528) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1035927981061849222) (lf 810731499300257808) (lf 1044939574134423608) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 116555749425180) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080093924) (lf 950362884863918092) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227943) (lf 936825693676175372) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 9445669791436188024844) (lf 1106053)) (node (lf 2885984269) (lf 116553869918224) (lf 9002866895261339729980) (lf 2885984269)) (node (lf 44535388921925) (lf 86868935114782) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501035) (lf 1062972117136277518) (lf 8389501035) (lf 8389501035))) (node (node (lf 83572078723204) (lf 3162479) (lf 846758097833099284) (lf 83572078723204)) (node (lf 93091568025198314593337364) (lf 109958679560208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912791199944) (lf 927841584031383592) (lf 114912791199944) (lf 114912791199944)) (node (lf 139104933028083) (lf 1071979318806954034) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46732801155093) (lf 136350381572112) (lf 8707718976887310499876) (lf 46732801155093)) (node (lf 105015911276699) (lf 7822239225953552613400) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007691) (lf 9298059833138968330294) (lf 1007691) (lf 1007691)) (node (lf 17114833147) (lf 6125057697579801018376) (lf 17114833147) (lf 17114833147))) (node (node (lf 999886538786652302) (lf 107214464090164) (lf 8707718980185845383210) (lf 999886538786652302)) (node (lf 1614019) (lf 900818886352863260) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1135023662652194900) (lf 7047258181) (lf 7047258181)) (node (lf 141304359002361) (lf 6567707499954620760076) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 872488965) (lf 3211583) (lf 747675607227482126) (lf 872488965)) (node (lf 1368207) (lf 1116979577059786768) (lf 9445804925813288452156) (lf 1368207)) (node (lf 130306155323533) (lf 819742000042917918) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929871) (lf 950357388916310052) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13624270987) (lf 3309941) (lf 9445795896623801139220) (lf 13624270987)) (node (lf 1098981675319459988) (lf 1135023662652096528) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134704738771093) (lf 113257214492712) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040563618513076) (lf 1004417078730031164) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7822230218758660702340) (lf 13086556188) (lf 765703199876530214) (lf 7822230218758660702340)) (node (lf 8389107771) (lf 918817893310365720) (lf 8389107771) (lf 8389107771)) (node (lf 2056347) (lf 918836585008037946) (lf 2056347) (lf 2056347)) (node (lf 114852675792889672658288700) (lf 8560036922513145774088) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1297089471254298640) (lf 112163273179212) (lf 1098976173398360114) (lf 1297089471254298640)) (node (lf 7822338331541218279556) (lf 1144014369366392860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1144052852273938544) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 9002749775282748817420) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 8707709957593427836942) (lf 13221601413)) (node (lf 100617462112403) (lf 837768490630152208) (lf 9445831971600308535400) (lf 100617462112403)) (node (lf 100949364644900102929465358) (lf 900806794409476126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946257) (lf 950352991003951142) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 3539325) (lf 7231889378995314442276) (lf 1171471)) (node (lf 31339772813353) (lf 837753097467166744) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777863) (lf 819754095744565300) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 1153037516237963332) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677893641) (lf 10939662364) (lf 8707709970787567370278) (lf 1677893641)) (node (lf 69823216672799) (lf 1116976278525575192) (lf 69823216672799) (lf 69823216672799)) (node (lf 794719) (lf 9150503904843137646664) (lf 794719) (lf 794719)) (node (lf 9445872513900345131228) (lf 855758700152291336) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1026919682161262724) (lf 139651063988320) (lf 9003074055346641010738) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 1144024264971190300) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 1044957718224109576) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473693) (lf 9445498654650347634700) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 9445471637450629873684) (lf 13356032135)) (node (lf 33538661834773) (lf 1116992771199516688) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843434569) (lf 1134993975838244894) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662515) (lf 950367284923760682) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957193) (lf 107212987154448) (lf 846766893926121508) (lf 1140957193)) (node (lf 34638710399027) (lf 711652310450946072) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901717) (lf 98963563479092) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 6272523563778688778248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959676955) (lf 89620801650718) (lf 8707664936990316838954) (lf 3959676955)) (node (lf 140200551866551) (lf 1116979577059786780) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 1144026463994642508) (lf 1990885) (lf 1990885)) (node (lf 9445881521099734106334) (lf 8560226073697495678984) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31338833174537) (lf 918817891967762448) (lf 1153025966801928248) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 7516979228) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 1044951121422778380) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 1098955282677432332) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 8781713105571002810380) (lf 1597573)) (node (lf 7315218445) (lf 138546786828304) (lf 9445615774628938547260) (lf 7315218445)) (node (lf 59928551661581) (lf 7527082316872943042590) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 1004392886789505044) (lf 8389501005) (lf 8389501005))) (node (node (lf 109961364447366) (lf 3285391) (lf 1098959680723943444) (lf 109961364447366)) (node (lf 103915996995733) (lf 927853678659469328) (lf 103915996995733) (lf 103915996995733)) (node (lf 696403) (lf 1144014369366392872) (lf 696403) (lf 696403)) (node (lf 139104664576181) (lf 122608297689144) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840614172431630340) (lf 139648916504592) (lf 7674728330355460833316) (lf 83418980840614172431630340)) (node (lf 138001260109995) (lf 9371765728147973521432) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810643) (lf 927841585239539766) (lf 1810643) (lf 1810643)) (node (lf 17114816755) (lf 6936714436824497684488) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140077751713934) (lf 1135014320561684532) (lf 9445669807928862441514) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 98963563118620) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 1144030862041284692) (lf 7315693605) (lf 7315693605)) (node (lf 141304291885304) (lf 9002677717688710758412) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 6936741461720796839950) (lf 1409392645)) (node (lf 1958031) (lf 100059182333968) (lf 9445795919713545322558) (lf 1958031)) (node (lf 8707854109071898132676) (lf 9371765731446508404766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324303) (lf 950362886474530852) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 3424633) (lf 747687701855387684) (lf 1155085)) (node (lf 34638441930791) (lf 138546787385360) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 7516979240) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298276040562678857908) (lf 1062972120223285308) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3691241495) (lf 107214597963804) (lf 6936777503711955402790) (lf 3691241495)) (node (lf 68723570810909) (lf 7822347312344609701912) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321741) (lf 102262098362426) (lf 6510321741) (lf 6510321741)) (node (lf 141304224768237) (lf 6567806576947399835656) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 417827) (lf 116559172075604) (lf 8707709977384637136946) (lf 417827)) (node (lf 1630279) (lf 102261024309276) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 950340894362599432) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 7674593209172499939340) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3440975) (lf 8707908115977032499214) (lf 7231862348606289805445)) (node (lf 133603213631667) (lf 954862082686615568) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532684431) (lf 918821191845249054) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186217) (lf 1004406082137194534) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671480971) (lf 3441023) (lf 8781415881189735350308) (lf 10671480971)) (node (lf 66524279136297) (lf 83569326391320) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023635) (lf 9150422829054728552500) (lf 2023635) (lf 2023635)) (node (lf 2039929) (lf 1071984269629177960) (lf 2039929) (lf 2039929))) (node (node (lf 84122774184073) (lf 138549404860444) (lf 8707718977986822127654) (lf 84122774184073)) (node (lf 12819325111) (lf 9372062965723380514840) (lf 12819325111) (lf 12819325111)) (node (lf 1827023) (lf 109958679756872) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 1071931485487300616) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10847144912192706764834) (lf 139648916504688) (lf 882808885621522488) (lf 10847144912192706764834)) (node (lf 99135754527527676485861384) (lf 1135019264605519900) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820840) (lf 950340894631034892) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277089) (lf 7674647252368028483596) (lf 3277089) (lf 3277089)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 6567806583544469602324) (lf 22541666230281)) (node (lf 64324987412501) (lf 918836583665713168) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434513) (lf 1144001175227334686) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 1062965521945559082) (lf 2007157) (lf 2007157))) (node (node (lf 10035389073414974177288) (lf 107214597963792) (lf 1062939679261130788) (lf 10035389073414974177288)) (node (lf 94905178124558541550665754) (lf 9371657641756916432920) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288921) (lf 1116991671688364084) (lf 6510288921) (lf 6510288921)) (node (lf 136905641238745) (lf 7010393326728413020168) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627475) (lf 1116999920575774750) (lf 882798990016839722) (lf 12550627475)) (node (lf 12819292319) (lf 100059182333980) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 954876377143345230) (lf 1990887) (lf 1990887)) (node (lf 9408965512754617893054) (lf 9445669789237164769288) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57728185999397) (lf 83570400100368) (lf 1098992666072973368) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 136347495825436) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 1153037512479866892) (lf 16040960235) (lf 16040960235)) (node (lf 3260715) (lf 7674692288364302270476) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 6125057700878335901710) (lf 1597575)) (node (lf 7315365901) (lf 819741997224149008) (lf 9445669817824467091516) (lf 7315365901)) (node (lf 130306155323595) (lf 810734801861902366) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598604) (lf 950362885400789012) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2885787659) (lf 3441009) (lf 8707709960891962720276) (lf 2885787659)) (node (lf 134702322573461) (lf 954876376337989648) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728659) (lf 918844280247222312) (lf 1728659) (lf 1728659)) (node (lf 136905641205973) (lf 129756532932664) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117110136283283) (lf 810737553325326360) (lf 9002947946860493013028) (lf 117110136283283)) (node (lf 9224227824150619963546) (lf 837753100017549336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827019) (lf 1116992771199860790) (lf 1827019) (lf 1827019)) (node (lf 16846250171) (lf 8707601867903835865096) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080579601) (lf 1116992774085738550) (lf 8781713122063677227050) (lf 2080579601)) (node (lf 97926681115943859833552900) (lf 837769590141796380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 136347495825504) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 6567779557548658819084) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 801718802756026382) (lf 4630683653)) (node (lf 16040386703) (lf 113254932480016) (lf 9445831951809099235396) (lf 16040386703)) (node (lf 8707854107422429315212) (lf 7822257243650597011486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 950373881590972452) (lf 17114718443) (lf 17114718443))) (node (node (lf 5167620109) (lf 3187075) (lf 8560036937906308562980) (lf 5167620109)) (node (lf 93696104730989123407855638) (lf 139646433361936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729171) (lf 136347495825448) (lf 729171) (lf 729171)) (node (lf 8121147447) (lf 1153044112770859068) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 109964249595932) (lf 936839987327336486) (lf 12282175639)) (node (lf 16980091067) (lf 954846691403137048) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 1116994970223247418) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719085) (lf 7674611221371986198536) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1466531) (lf 1144030866671910996) (lf 8560145031993947045938) (lf 1466531)) (node (lf 13490512007) (lf 1144016568389681180) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 116007603994632) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 6567806579146423091212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 6125057704176870785044) (lf 9597689991)) (node (lf 8929061900174174208146) (lf 1135006070465789968) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092566125265038) (lf 9298086841542593069086) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323242088) (lf 1071979318001647654) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892837519) (lf 13087014947) (lf 6936777502612443775012) (lf 13892837519)) (node (lf 66524279119897) (lf 1143997876691763224) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826967) (lf 900818887963639860) (lf 1826967) (lf 1826967)) (node (lf 70926621024313) (lf 1099008065611399276) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 118757524684948) (lf 810737553727979550) (lf 9002947947960004640806) (lf 118757524684948)) (node (lf 1564855) (lf 819741997224149020) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537232) (lf 9372062992111659581512) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 115457138711704186634747998) (lf 7674692286165279014920) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12282290311) (lf 1144052856904466556) (lf 1071960072789655608) (lf 12282290311)) (node (lf 128106595147913) (lf 113257214492700) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205353373736) (lf 1004396184787566604) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309861) (lf 9445534683447366664204) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79790579942186610048679940) (lf 3228003) (lf 9445498659048394145812) (lf 79790579942186610048679940)) (node (lf 31339638464533) (lf 102262098051088) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 837768490630152232) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727597867093) (lf 1098994318964588586) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 113260637044752) (lf 7010609514903689986084) (lf 12013707411)) (node (lf 105016045559979) (lf 6862999526919656341528) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885013) (lf 9372062981116543303732) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315284696) (lf 6936615357632695353352) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 4093878293) (lf 98960543219752) (lf 1153014971685601322) (lf 4093878293)) (node (lf 1564861) (lf 113254932480028) (lf 1564861) (lf 1564861)) (node (lf 1925283) (lf 1117005965339525198) (lf 1925283) (lf 1925283)) (node (lf 70927023841377) (lf 6272532573176966791180) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1400875) (lf 86863432089616) (lf 1071986461069115448) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1144050653250650140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846282987) (lf 1004393985898496014) (lf 16846282987) (lf 16846282987)) (node (lf 3457325) (lf 9002857861673805905932) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155655) (lf 3375413) (lf 9445615748240659480588) (lf 155655)) (node (lf 15772115115) (lf 109955994845200) (lf 7674701321951836094524) (lf 15772115115)) (node (lf 13893197963) (lf 900806791724859422) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 1004406080526581774) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79791760605869320014209028) (lf 3309929) (lf 8707664924895688933396) (lf 79791760605869320014209028)) (node (lf 64325524299797) (lf 927851479636181008) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843385361) (lf 1116991671687872552) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434676557187077582389300) (lf 950367285460631602) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46731190509587) (lf 13087014928) (lf 9002857874867945439268) (lf 46731190509587)) (node (lf 103916399583387) (lf 6863008534118911098904) (lf 103916399583387) (lf 103916399583387)) (node (lf 761931) (lf 9150422830154240180278) (lf 761931) (lf 761931)) (node (lf 8523849851) (lf 7674512142180183867400) (lf 8523849851) (lf 8523849851))) (node (node (lf 4228112399) (lf 837768497676632116) (lf 8781496949281563050026) (lf 4228112399)) (node (lf 1597507) (lf 139646432772124) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 9372081009808703979598) (lf 1876069) (lf 1876069)) (node (lf 70926889590881) (lf 9445372553860781031436) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597587) (lf 3178813) (lf 8560027918612425900046) (lf 1597587)) (node (lf 1400975) (lf 954849988058529808) (lf 8781713131959281877052) (lf 1400975)) (node (lf 114912724033677) (lf 7527091324072197799966) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554371768524) (lf 1004393987374891044) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13624254603) (lf 3195253) (lf 9445669795834234535956) (lf 13624254603)) (node (lf 846776247694688404) (lf 116554675683344) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 102762974726248130400632852) (lf 112157702848552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 1004407183125233724) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 810731505810817156) (lf 1144021517937393688) (lf 9003074047650059616292) (lf 810731505810817156)) (node (lf 33539064504349) (lf 7822320290746845429784) (lf 33539064504349) (lf 33539064504349)) (node (lf 1728667) (lf 9372062982216054931510) (lf 1728667) (lf 1728667)) (node (lf 68727329366077) (lf 6936723444023752441864) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509797393) (lf 1135009371618508858) (lf 936846584397103154) (lf 6509797393)) (node (lf 125908377247941) (lf 100063074762780) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1144052852273938528) (lf 15906676933) (lf 15906676933)) (node (lf 3449251) (lf 8560027917512914272268) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3490121) (lf 1044913185855307790) (lf 13221568645)) (node (lf 92487031319406406334308386) (lf 138546786926608) (lf 9445831958406169002064) (lf 92487031319406406334308386)) (node (lf 43435743043599) (lf 9371783745845017919518) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144045712696983758) (lf 1071979317867429924) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13691363466) (lf 3441021) (lf 765702100364902436) (lf 13691363466)) (node (lf 1107989974220161174) (lf 83565568294936) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038938879508502) (lf 1144052852273938472) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130743) (lf 1071979319612260414) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 116561319460892) (lf 7231970444888118886438) (lf 12282159239)) (node (lf 34638576148511) (lf 1116976278525444120) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353237) (lf 7600977402648716738632) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527037) (lf 6936777487219280986120) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 98967120789636) (lf 138549404860512) (lf 8707908135768241799218) (lf 98967120789636)) (node (lf 57729796874309) (lf 109958679560220) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 950373879711924232) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 8560054939110678544396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 7674584206371291693076) (lf 11208351879)) (node (lf 31339638579221) (lf 954863182198259728) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434573) (lf 9298113863140357341214) (lf 62127843434573) (lf 62127843434573)) (node (lf 8255348851) (lf 1004406082405629994) (lf 8255348851) (lf 8255348851))) (node (node (lf 1140973577) (lf 86863767650320) (lf 8781451909986754379812) (lf 1140973577)) (node (lf 11511308765289750265880) (lf 7526983234382605828120) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1777753) (lf 9298077846437966217268) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 1153055659991761012) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 2080612379) (lf 878304192522305566) (lf 6936777505910978658346) (lf 2080612379)) (node (lf 17114325151) (lf 954849988058529820) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 112157703012428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358985967) (lf 7674701293364533772296) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 31338833174565) (lf 819738698689216528) (lf 1062953972912341048) (lf 31338833174565)) (node (lf 128107668971721) (lf 1117009263874179100) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542600) (lf 1004406080392364044) (lf 128108541542600) (lf 128108541542600)) (node (lf 3260711) (lf 1044912086343680012) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 8707908114877520871436) (lf 1138821)) (node (lf 7315218469) (lf 6442680336) (lf 9445588753031174275132) (lf 7315218469)) (node (lf 59928820162629) (lf 1116979577059868702) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 1071979316391034894) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900803497552822404) (lf 3211631) (lf 855765297222058004) (lf 900803497552822404)) (node (lf 93091568025196665124454420) (lf 1117002666804314128) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027440332) (lf 100062001020968) (lf 14027440332) (lf 14027440332)) (node (lf 136905641320661) (lf 1153044112099770418) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46731190509573) (lf 136352529055760) (lf 8781505953182282924068) (lf 46731190509573)) (node (lf 105015911211163) (lf 819738701508034584) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007643) (lf 918834385984782390) (lf 1007643) (lf 1007643)) (node (lf 16980599027) (lf 6272631650169745866760) (lf 16980599027) (lf 16980599027))) (node (node (lf 999903581552459926) (lf 1116991674574110772) (lf 9445615764733333897258) (lf 999903581552459926)) (node (lf 1630403) (lf 927840484519739420) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1144030862041153620) (lf 7047258149) (lf 7047258149)) (node (lf 17249067261) (lf 666609714423037964) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1409359877) (lf 3244351) (lf 6936723447322287325198) (lf 1409359877)) (node (lf 1958055) (lf 1134993975837704208) (lf 9445831947411052724284) (lf 1958055)) (node (lf 130306960629957) (lf 819742001116659742) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574823) (lf 1004400584444756004) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11476885643) (lf 3252619) (lf 9445831925420820168724) (lf 11476885643)) (node (lf 1499191) (lf 1144030862041055248) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 116554675683368) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618382004) (lf 1044951124644003900) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 954862087049461892) (lf 98966985670684) (lf 6936741474914936373286) (lf 954862087049461892)) (node (lf 68723570860061) (lf 918817894384107544) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956932425629850) (lf 927843784262795322) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672121417788) (lf 8707610875103090622472) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 303139) (lf 1144026468625399884) (lf 1153019369732112434) (lf 303139)) (node (lf 8412634141899923931268) (lf 900822184887795740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 9372081032898448162936) (lf 15369543845) (lf 15369543845)) (node (lf 3260681) (lf 9445471633052583362572) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 9002857862773317533710) (lf 11074183301)) (node (lf 133602945179827) (lf 900818886352863248) (lf 9445831973799331790956) (lf 133602945179827)) (node (lf 100949364644900102929432590) (lf 9150485867354883948574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084202601) (lf 1004396186532397094) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 43432789811215) (lf 3359103) (lf 7674611236765148987428) (lf 43432789811215)) (node (lf 31339772813337) (lf 918817891967795224) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023641) (lf 7600896326860307644468) (lf 2023641) (lf 2023641)) (node (lf 17114783927) (lf 1153044114113036368) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825410069) (lf 13087146012) (lf 8781496947082539794470) (lf 3825410069)) (node (lf 1432179320012849182) (lf 1134990677303492632) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 778319) (lf 927851480844189768) (lf 778319) (lf 778319)) (node (lf 9445872513900345131196) (lf 936823494652919816) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1026919682161262724) (lf 136350381572208) (lf 9445795913116475555890) (lf 1026919682161262724)) (node (lf 57729796874249) (lf 954875276826345500) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 1062965519663857672) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490077) (lf 801717703244398604) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 747678905762365460) (lf 7305658333200028598407)) (node (lf 64325524299827) (lf 1135007169977434128) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535523123217) (lf 1144001175227203614) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 950373881993625642) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 98966985670672) (lf 855774093315080228) (lf 44531361882121)) (node (lf 34638710399019) (lf 711652311524687896) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385241) (lf 1116991671688233012) (lf 5973385241) (lf 5973385241)) (node (lf 141303956300009) (lf 6567671468958578475016) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10671579283) (lf 107212987695134) (lf 9002812842170206535722) (lf 10671579283)) (node (lf 12819325087) (lf 1134993975837704220) (lf 12819325087) (lf 12819325087)) (node (lf 1876163) (lf 1117004865827897420) (lf 1876163) (lf 1876163)) (node (lf 9445881521099733975230) (lf 8707800026287440527368) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57728185999399) (lf 927825091356721168) (lf 1062957271447273528) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 136347495694364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 1062965519932293132) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 1152998479011184652) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 9445795892225754628108) (lf 1138823)) (node (lf 4093943821) (lf 139646432673808) (lf 8560226102284798001212) (lf 4093943821)) (node (lf 100344827885064449117683724) (lf 7600869293167915466782) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623630630988) (lf 950350790772703252) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 109961364447364) (lf 3342703) (lf 1153002877057695764) (lf 109961364447364)) (node (lf 134702859460787) (lf 112156629106704) (lf 134702859460787) (lf 134702859460787)) (node (lf 1745107) (lf 900822184887795752) (lf 1745107) (lf 1745107)) (node (lf 139104933028069) (lf 116011630624824) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83418980840616371656237060) (lf 139651063988240) (lf 8560226089090658467876) (lf 83418980840616371656237060)) (node (lf 7010609527555859234970) (lf 7379535382582227583000) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810635) (lf 954863183003811894) (lf 1810635) (lf 1810635)) (node (lf 17114816747) (lf 7010501413119470108680) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080612377) (lf 837769597188259894) (lf 8707908131370195288106) (lf 2080612377)) (node (lf 55531042054213) (lf 1116991671687872540) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564549) (lf 9298276022413756923988) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 9445399575458545303564) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 8560054940210190172174) (lf 2483134469)) (node (lf 11476983951) (lf 102258474024976) (lf 9445831948510564352062) (lf 11476983951)) (node (lf 8117504253868195217548) (lf 7379535385880762466334) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584177088541573222) (lf 1004406082002976804) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1946296333) (lf 3449251) (lf 6936723459416915230756) (lf 1946296333)) (node (lf 31339772698647) (lf 139646433230864) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 136347495694376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 1071979319478042684) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 102265520603164) (lf 8560090982201348735014) (lf 10268893331)) (node (lf 8389107741) (lf 927825092565123096) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 1116994970223116346) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245805) (lf 765686707202113544) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1351843) (lf 116561319559252) (lf 9002857882564526833714) (lf 1351843)) (node (lf 5302198343) (lf 102262098051100) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 1004392885984198664) (lf 7449927719) (lf 7449927719)) (node (lf 3244301) (lf 8560036924712169029644) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 9003056021156922195982) (lf 1006706695)) (node (lf 6863008549520194945170) (lf 98962489376784) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125297862) (lf 918821192918990878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 1004407181648838694) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706443) (lf 3473791) (lf 9002776810074652622884) (lf 13892706443)) (node (lf 66524279136281) (lf 83570400133144) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728663) (lf 9297996781644673400884) (lf 1728663) (lf 1728663)) (node (lf 70926621122665) (lf 1099005866588143720) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 119307280490633) (lf 138551552344092) (lf 9445588740936546369574) (lf 119307280490633)) (node (lf 1564859) (lf 9372080980121890029592) (lf 1564859) (lf 1564859)) (node (lf 2089183) (lf 1117002666804510792) (lf 2089183) (lf 2089183)) (node (lf 9445872510601273245884) (lf 1152996279987929096) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10847144904496058220550) (lf 139651063988336) (lf 936852081955274808) (lf 10847144904496058220550)) (node (lf 128106595147973) (lf 1144026463994478620) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 1004392886252634124) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 8560090967907697573900) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 765693304271880212) (lf 40133852274697)) (node (lf 33538930286629) (lf 927843783054671888) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750395977) (lf 9298275992726942973982) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867123) (lf 1062972119015325738) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 102265520603152) (lf 1071946878650089508) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 810731499300388888) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901705) (lf 1135006070466281524) (lf 8120901705) (lf 8120901705)) (node (lf 141303956185305) (lf 7674476113383164837896) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550627467) (lf 1134996726899245086) (lf 1044928579018096682) (lf 12550627467)) (node (lf 17114325175) (lf 102258474024988) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 113257214640206) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 9445795890026731372552) (lf 2105473) (lf 2105473))) (node (node (lf 57727112224777) (lf 1116976278524854288) (lf 1153035862406725688) (lf 57727112224777)) (node (lf 1663051) (lf 138546787516444) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1153044109549633548) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 8560136003903971360780) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 6272631653468280750094) (lf 1204363)) (node (lf 1351139265865924620) (lf 837756396002066448) (lf 8707908141265799938108) (lf 1351139265865924620)) (node (lf 114912724082829) (lf 9150395795362336374814) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554371817700) (lf 950367283447365652) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 2885804043) (lf 3457393) (lf 9002857866071852417044) (lf 2885804043)) (node (lf 103915996881045) (lf 113256140750864) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 954873077803057192) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 130856849883192) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516071190661) (lf 89620398997528) (lf 9445669804630327558180) (lf 99516071190661)) (node (lf 9224218816401005428890) (lf 837753101091291160) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056415) (lf 1135007169977778230) (lf 2056415) (lf 2056415)) (node (lf 9372081034555501134010) (lf 8781388844198808289288) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6509813785) (lf 918836589504331834) (lf 9445795908718429044778) (lf 6509813785)) (node (lf 117111747322053) (lf 900819985864507420) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 138546787516512) (lf 16443580645) (lf 16443580645)) (node (lf 3252619) (lf 738667308461096972) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 8560090969007209201678) (lf 4630814725)) (node (lf 1071961176328683662) (lf 116553870016528) (lf 8707908152260916215888) (lf 1071961176328683662)) (node (lf 8707854109071898083468) (lf 837756398552432670) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943823) (lf 1004417077119418404) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 8707610890496253411364) (lf 81000833945388945089052676)) (node (lf 135801968418983) (lf 1135043453861691408) (lf 135801968418983) (lf 135801968418983)) (node (lf 729159) (lf 138546787516456) (lf 729159) (lf 729159)) (node (lf 8523800631) (lf 1044957721847988286) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546515) (lf 112155286593564) (lf 1044926379994841126) (lf 10671546515)) (node (lf 139100906021045) (lf 9150539907251877609496) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389369933) (lf 1135009369001164858) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719069) (lf 8560054936911655288840) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351717) (lf 10939662432) (lf 8707718984583891894322) (lf 1351717)) (node (lf 13893165191) (lf 918844280247222300) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 950362884595482632) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 765688906225369100) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3490133) (lf 6272631656766815633428) (lf 10134560903)) (node (lf 8929061901273685835922) (lf 1144013269854748688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 9371873817837565493278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242064) (lf 950357389318963242) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 927828394254614662) (lf 89620398407696) (lf 7010564478907416199204) (lf 927828394254614662)) (node (lf 66524279021593) (lf 711652306692849688) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023623) (lf 900818889037381684) (lf 2023623) (lf 2023623)) (node (lf 113643749955258445950943320) (lf 1153051261139943532) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 972861642219094152) (lf 878300893987373086) (lf 9445669805729839185958) (lf 972861642219094152)) (node (lf 12819292319) (lf 837756396002066460) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 927853679867445324) (lf 843877) (lf 843877)) (node (lf 115457138711704186634616894) (lf 8560136001704948105224) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503646887) (lf 83564762955792) (lf 1098981670956531768) (lf 15503646887)) (node (lf 128107132035269) (lf 1135020364117164060) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 950357387305697292) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326245) (lf 846753699786588172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760533807327459983364) (lf 3260771) (lf 801722101290909716) (lf 79791760533807327459983364)) (node (lf 64325255864357) (lf 1116994970222805008) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 900818886352863272) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727597867061) (lf 1153037514493132842) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 113262784528400) (lf 7674692301558441803812) (lf 12013723795)) (node (lf 105016045559963) (lf 7527082313574408159256) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564368537) (lf 9372080995515052818484) (lf 14564368537) (lf 14564368537)) (node (lf 1121531563521933528) (lf 7674485120582419595272) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 4093878285) (lf 102265520603176) (lf 7010609518202224869418) (lf 4093878285)) (node (lf 17248542909) (lf 6442778652) (lf 17248542909) (lf 17248542909)) (node (lf 1990851) (lf 1135020364117442638) (lf 1990851) (lf 1990851)) (node (lf 70927023808625) (lf 639588116658765836) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 3959775243) (lf 2684583952) (lf 1099008059235991608) (lf 3959775243)) (node (lf 13893214411) (lf 1144052852273938460) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 950352989393338382) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 9445579719443640451084) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p36775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d741498f490cd21e9434487ff117a2292172cf070942165c7a787270d16229c3ce881724ae0b923d3c5a91ede00d47a782b11e92088c1498f3d04263d7208ac0351e9e3bdc08a82b11e920a4c3d341159dee1644783803525323dac3e28f730942165c7a7811505263d7495381810b524abc19c882b0f3e22a434586d50db63db43e0c5bf0bc904567838f73094200f47a480f70f4a1ffc3cc87c102291f1601a81b70b5a072c0e4804b05423bdc3d3cf5d04220ae61118f3c806b06dc01a8f730b5a0ae47ae82a103911e9607b82448ccf027410185ed0be23dbc1e2c7470c3d0ae61e28f67006a3dcc2d681b705720bac1768f4905364a3a15ccf2b078a3d9c15c8f3d1e9e0ad401a8f730b5a06c42c88f070cce3bdc0c08229044e3dc477f85b700b6076c3f08799104e0ce410e87211ede1e862fd861e8d0f1e844024667806a3dcc31dc5ad056f06dc15b42b9806a3dcc2d681b705710f161e2844b86fa3d721e2c0351ee616b40db82251e7a0ae61088ef7056f012c0e540359e5616447838f4f036e4a8c7a492b3055e0ad47b382b7006a3db42d1929903963dac015804b09423bdc1c092ac806b4a8c7a482af1e9e0ad47b382b71eba06c42da81ef006a1c843938f6f0b52187c2f685fb1e7a08c477f809f1afa1f8c3ce87f1065a080a01acf4f03de16d436d858b25463d2415782b51ece0adc2c88f070d0e17641e192b90d1622943cc87e100690ade0db8293251500d67a786db0b16164478381ef0b6a1a1c2ec83c325721a2c45687a50f8a22ac3d0883f0baa0ae415b82b5006a0f2c1e28f6a87970e3402985af075d0f162c88f0707864ae47a781ef0b1637246e28389007a0f2c1e2839d098e218c3d3885511aa112c3098f6e8897223443c85b50b1606c46e485a90c4217b42fa85fb0ace3dc479e86670c9e35f43af863b07f2112a01ac5911e0e102c01a8f6b071200f41ce40359eba3d3c15a8f670b223c1c95d8f6f08623bdc01a818124ae045a95dc65507023dd295cc49f09423dac414c38d00a616bc1d846879e9e1b6c2c582b51ece4a8c7a485911e0e06dc442879d1052229c3458687093e12843328f6b071a014c2d783b3039e0a4c7ae92b91ede084c1128f3ca5733d7415784311dee060419c82eb0422097c79e801f256b17ec10452b39e5616447838f4f25323dac1c48597007a12849598f6d0db616d40f792b50d161c8495c87e10f3220e4441839d0baa102c30786231edd4ae67a781ef0b6a4ade0d881d4822b495c08a52b583de16d40d888a50f321f840ea52af8b223c1c77b81810b523dac2508675036e371c39292af1ee94ace9518f49036e168c0e581c900960a4c7ae92b3254f4a9c77b52b3a5323dac2c88f07007a12842d192a31e9206dc0e482930396012c77b8f5d03024ab400786751b8e4abe95782111e794ac645e87eea55f17ec30f82090e86092c25d8ba2a55b3d742cb83891e9e3dd439286d90d1622ac3d0883f073a0874108840b1ede3cf4955c5fb0c414a9e10e8f6ea54706c42c88f071e9e03dc33482b304921ffc3cc8839114a4a647b583890b2e00f4250868907361b5436d83c30bd23db22c8c1b7009e16447b785a903954a863f1929f917e20022c8c04f1e9e06dc9508ef72546098414f8299054a3d747a48f730e4e06d43348591039615ac2d18f6d0db61a1c45287990fc21ffc94f8f2b254e091c17582f11e7a4aa60528208a54f0ac4952c22b1ecd4a7e0da81ef05664a7a951d2a11dee013c0db81cf0b5e182406080cb003e029c097854508694a8602781b7038e0a7c10e8f5ca53f0fd40038248887f13441654439887e145c21c483d8f6e22bc41e529d8cda097294dc04f1e0e012c77b802b00220e240db856d0b0e168c2d485ad038a3db47b78f73082a12841ce88390f321f8443c929b042a3cf294dc229044e088c7b88eff1e5617bc2d9805b0362159c0ed8669055e096c7a45299836e014c2d781caa52f012c06052958c0a02c4104529386023d72948c5ad251f19b412e8011039d21f63cf887d0acd4a2e17d862784ae0964008856d039d188e311856b0c4d4a2639d861e9afb06cc02d81d6950f31c455c80cf1af9118e543928b251211e42318aa0950f4a3c9448a8d08ce2a1a947d28f1a9611a46a8528f890211d46a3528d94b62aac3428abea517121c23d846f1ac14a2654a8a9908da2a12391c6d70e454a1e02c85b503ad32c665f8cbd0cfa32c2391c6550e4636a2627c66d0b3e1aaa607c0ad0a5d17ae2f58c07189e173462645eb8bd6303c2e58c0c8bd7173c2e88c708bd317ac2b485e8a50b155493843e3814a03021ebc3e307ae139238ec71d0e361612932d265032a4a0e0b8802887eb16d40ec43ef87ea13341f75281871a12c42d583b28bff17fc2fe852ea4ff140c0af527d8a06058293dc86f0bbb231442d45db8bba157c2ed527990ba22dc3e55277918a21ba93ac40708bd49ce2aa83b907fe122c22c527187721172937c7190ee149b63898754a4d714140b052698fa621dc46c416382d60c9c17a415982c613440ac4319860e02bc1044317863214b418b52678b6617cc31c5265827e05bc0ca52638c32498630d8584a4bf05cc0c7525d84860af24c7c991131e161292dc4f905ae1b8a92cc18f02de049a92bcf07029e3d3a92ac0a3014e14ba929c0fd04b5) (ReplayFast.packedGroup 6 0x32c7a482e51ece0aec2f98f3d044e3bfc02d86ec8897038c05f43f5844608bc43c8f3c81330b947b380cb1e9202646e282e51ece032c7a480351e3206bc1fa8f71045208bc11a8f3d1e563bfc179805b013e080c3f988af0fca4a440e943f58aca0b947b380cb1e9200d478c81af0b6e3cac111822d1e7a3bfc179809f04061fcc4578803115a091a04cc0991ede0ecc1fa8f70876700d478c822907650fd604c8f6f05ca3d9c0658f49006a3c640d7820f1e7a089c1118eff1e56016c15d81db0fca22bc417889107ea3dd422582ed07063d72225c0cb1e920b947b382231e560aec11392bf1dfd0fd63ad864b0c6d0ece1078f3c81330b947b380cb1e9200d478c81af076616942258f6d07ea3d743a387a11e7a0bcc04c8f2b045e08b47b88eff013e080c3f888bf111e18d40eac75b0c9e18da04cc2e51ece032c7a485a508963db41d983f51eba1d1c3d08f3d05e600d478c81af057607ac0ea87e10fc622f445f87d70fe2070c333820304e23bdc04c8f070deb012406043f585ca3d9c0658f49006a3c640d7826b04163cf411382231dfe3cac02d82bb03d60fd495e81c288970b947b380cb1e9200d478c81af08963d74176820b1e7a089c1118eff1e56016c15d86ed83b61f94457882f257d112e2d280351e321d1c30f85fb1e7a01b41068ef680db16943a3861f0bee17ec2be85730c460b940658dc71b9610c4219925508963cac3e086ed0dea179c1f684e100da0b1c0f2444b85ca3d9c0658f491e7a0bcc01a8f19035e0aec06080491e0e09c43d28805112a1f9c3fa800583b6001410142e5889608949628f3c84770ad42db92c8815f02bc29740cb819606f411d8815089508ee06580351e320c2c17d8f3d04163d72065c23b05ca3bdc01a8f191b8e372c0658f3d06020c4c18a80a51eba08649638f6e819708ec1728ef7006a3c646e38dcb041e082c7b78f5d060a0c0c95c80c7818e003c065497d906222543fa48178a02139215cc50502bd08ee0de823b254e3d3c01a8f1903ce3cac0fa8f6d0b7e205c96c8f6f0f8216742f3850105720a5c1c186fc902f06f433782bf2526079215cc1bd07060d0c3a386fd0cde0afc12c423b85724b540de80351e3208ec79e88151eba083c7b7881715ee28cc0d18b72902f4b6c14a87d9117e205c92b92d70c6b0e0c7ba423b9e9e08ec0de92a51eba4a5415c92d5006a3c643f087e3117a22fc3eb887b25b62bdc92b80fd259609747b986650ce219bc2cc897d006a3c640d78dcb0446089c1148f2b1ee2116c2db8c810eea159c31a8c88a5b700d478c81af052e0a547b98f070b3200ec0e142b9837a0ae4953cf5d102b00d49538f1885733d9c7a780351e320ae47b788151e564b6c0fa8f6d0b3a16fc2f381bd02b249f407e8295027a095a96dcf4f07063dd496a81bd02b203f414a92cb04ae3dcc09e926b0db2321a3e0c59d0f814b5e7a782e90daa1b7436c8f6d1ee6167414b866d0e8e1ab240ac14b25aa3d3c01a8f1903ce0ad417081af102a206445e88950fc21f6c0ea81d30abe00040e142b9a5aa3d9c7a780351e3206bc2ca92d925ae205440c88bd112a1f843ed81c30572000479582b503a54b6601a8f191e9e079c79582b9806a3c6410782b8a5af3d9c0a580351e324b547a7820f1e7a088c79582b505c14b567a780351e3209f413f8f071ee64b2e0de92caa5a716ac35652d193c64b3e57d81a7158d4b364ff81a514814b2e07e829d25394b260d781e703a908ee01a8f19044608947958f6703ce08ea963d2b9018d4b1601a820b1e314b0e2b181daa5830e2420a839ca57f061c1a7484190d62102172c0351e32083410b82e4a57b1a243eb52bb81924ae621184330a5d4ad60f58f2aa5672d6c564819f17254abe07e92ad8092049a952c0351e32085c10c92a51ded4a9e10b820b04323bdc79e92a59ede4a8e05292b4877b0ef4014529b871212841cd52938032097a1d9c5a5006a3c64015803f007600dc7b58f071dee0e3425883b2a523079c7a7528f89f61392945c59f0bcd4a0602884b1025d37261238dc585623d3a456c2651e9d22ae03681e48e07014494046fb8df6133c38148a98bea187a453c17702ea00a23dac8bf0f6922962a4875090f317cc7b847978f2e002a42ac1b10566091a3cdc79b001520ae2d4861e847706c415a81d503a616dc02d8f7104763bfa3ffc38d076710c41d9442f8712165c250839c839f06dc027829f039d108621784210a5d1e7e45e87fe8eaf1e7c3ff474f8e9e14643ab4827871a0eca3f7c06d09c91f562dc85e68f8b16e42f247a7907e2254455479f917a209a3cec1b70096071a3ccc1b72521189e0db86268d1322f43f045918f3e1f9222ac8950fa901a61c7806908aa17041e042e5a5263cf20f1c5f70bf214ba0a3c5850052078c2c280290da2051c1654293836e16b433681cf0022096a01ac03504c20b9208ac8bf0fe100d601a92a5006a16441728293022916460d982b885270b9415c82ef05e60a4a172d2991ed606dc0e4929b038d04562c88f07006a4a647b587c51ee612842cb8f4f036e045400780990396168c2d487a71eda3dbc11186db1e7a17c410187ef0fe61e643cf88a510061a2c3d2872705273d241498f5c822b164478392991ed61f147b984a10b2e3d3c0db81150096072c2d185a91eda3dbc36d87a705ca)) (q (ReplayFast.packedGroup 6 0x6362ac818c831f15640c7476f8aae1dba3b9c5570ee50dae1b59324a65f1c34997531986c24c62951c1bb25454a560dd9294832b15640ca538787fe10ea9c2c17306de06462ac8190a5ff4bfc3715383808202329c0c59f0d564dfe2ba85e4a6fb14dc38386bb26d14cc624b86a3266122ae36688aaa6f7138c0ae53798aaa0ee427243d580e21bfc2e483d4a6ef0a0414490eca6eb0f742724ef78d0a3bda9a7c13924f921169a7884490a321dc4284ef7892a150c19a8ef6a6e7217c4655371827a057a77bc72d02223bda372d30d0dc94c3e27c8543261d4dbe27083f2a6d313cc3c39368a6db0b5435e86e2a6d71aec3bc87070a860cd433f936991861cb29b3c8b30dbd4d960919316a6c7120c33052e5836e4b92388c7110e1e16129b0c51b0a5a1d529afc8b710891f4641b87d0919f23442a888cf0ebd4d76363935b8d361bf2644c70b0aa20d2435f875e903b322440e53598d8e1c020b1c70b0692058a9abc69b0df54d5616a93538d7a1b9a979c4ff25e518de2ac83790c6d49c62ac80dd24e1129624a84a4896712cc95f83a30c414d4644c866087a70edc1e9534f916e227296fc4fd25bd01b6036874ea69b06dc154534b8e0216f427253498f1a4d1e36186fc8f470aa49a382aa8017002c43587a2a6670db499952f38d4e4bca25bc4970a8e12da333c5570ccd4d1e02781caa68b13840ad53438dce18cc99cd3391171217e43b885e90a7234442953418e260cfc34d8750a67f0104060533d8cc23d9c44c52df892e4b7a99dc49509da0444341853d094d4afe24b92be8fcb125c3f2446f8ba213dc03c83b708de0f4a99cc661113f228444f533789a2138c37e53358b9a1b9a999c24b10294cc61d184b2a65f155c3c686c30edd4b7e34c92de90071564401525f8ab2497a996d14d08263eca979c4970a8e4bca995c5490ea54ca624b92f291871b8c162c2c511854c9e98686e2a61f1254085930e823b049408e8028a64b15640a2817303294c8e1ff852ea64314ac21e485b8a76216a162c8c511650b0e16184e305894c7e3e788771195216e38386bb092a13b433e885aa63b1c2433f931b86521cb2974d2e90dbd4c6636792f8a62f04f498ac4ff02b94be62ab878f25f14c4e28c851b06354c4624a930f8cfa129a6e3c5591b8d199e1b686669edf146c2898f6e90b7129c42d885f118a21dc45988d311961b7c3ae86490e514c362ee88b2a61705840ae804325c54c26281815ca60f0bd4407c80f260b231440e53038e0e3caa980c63d25f94bfe7b388b0a5fb1b243668584896f13fc25b52fb91ae215e4508856a5f31c343b7525d8d7a0b4492e52f789da150c24a867d0e5a05f425341638486058a97ac55906e6497a979c123096d4bc627b85cb0dcd3c1e38e8f06a5df13c4241855c9e0f0da418d831d04aa3c1a976c5bf0bcd4bae3878750a5d313141e952e78d8e1bf296bc33d25ad4b962d181c8a5c3156497052e38ab20d7c971805d03254b8e2ac835f1ee21fc40b78028a5c30d6492f52df8a8e12da96ec52d0ea14b6e14290ea902322dc40852d98d8a1b042c252d78e261d4296ac55706ce1dbc296818ea5931c5c38a8584a58f0124093801f01914b1624b8545096d4b0e24b84b6a57f0e7c25952a98b3a187a953c497096521d643b887480db15242fa806c812f03f412b4095812a003404b52a58b724a862ce85e6a52718f43208584a523167c35952778f220d9c1c2525784960c6a7bac50502b93dce16782bc9ee315641af8f6f828a063a7b5c505111d204e41b88129ecf23444674f4984960b1a79ec1730ab2497c18d813f028a096a795c5510d7e0d343af4f07840e161277fc8c511853bde4638dc9094d217642e872d116e231a6e5c243051922b628288ac9b9322dc42e4dc786d6051492f4dc59186322646288d299031c6436185570f220d6c3b748ad82720572455c5b90ed9224693b88c2911f04f40ae4879892e1a742ff85848d2f1a3434b85848fa721dc3e947c9918a1f22417c87510ee22ea40ac13d0d9e0b1a402c7070e59200e09c925e90031b0c3fac6a10fe713f437e47f182e2063a3f2c545073e12d23f0c0810fc222f43d446ed8b8e171427246678e3218de367876e8c6b06e42e388aa8ac715e42be810104b90fd602480c8878b01241d9d25501810b962ce85e48133167c2f2406d8b3a1882002c1bb2551000e1728f6701963d2401a8f19035e01b47b982730b3219a400282f31e7a089c11182291dfe3cac7b8805b057616dc0ed87e10fc622f445f87d7100209240019291038500160658f4900da3dcc33480351e3209cc1728f67035e026479e80051e5608b41fa8eff013e080c3f988af10063722002c0991e7a032c7a4806d1ee619a401a8f1904e60b947b381af0576091c40288950fce1fd41d98eff046a3dc42f985b700090ece04f805b2586080a04cc0cb1e9201b47b98669006a3c6413982e51ece06bc113822304523bfc7958f710576016c2db82472542076a036c0351e320ecc04c85870b3616547b58f6f00da17ec310861f08621d1c77b82171eb901b679e80351e320ecc04c858f1eda16547b7855f258a08347ae806d1ded0ece2f685631ee208a41d98f3d1ede169496283c48ac7032c7a482e51ece17b42f78f6f0b4a158c17683c5878a3d722b1c0351e3206bc1fa8f2b0ac6) (q (ReplayFast.packedGroup 6 0x505aa27c67f0cfa33aaa21d4431a75513607c8148a897013ca24c5ad0399511e5a58c6f033a2adaa22cd170d06332aa21c34718dd50fe279943e96271afc58952ff8efe4bfaa20c77f1a6950fe27684f9167550f61f383d909c950ee2de85bb09c9305629984a6967f13a427784eb16512bfe59f84f51b1529465288c15033a2bfaa17cb45285e31a2986d30d094d50462cf9410a873090c53454378f02507a96dc78b18e9236e46d943725b646e2a1bc26f04e6442246dd12b11b648ba098c1310ab950d62d481cca8672c3c616819d14d150c661f8b1d033a29eaa17c19d156150b6a16878b0f0233e2a16cced0efe33caa0fc533264d5076a0f941ca8574dcc40254298d062972615cb0d033e30aaa13c8750ab950963719423905e157258ac6bb0d7a2c52a10c6bb0d7a3482a0fd41f15e206845a3541f83520674635541d93ee28b40cf8ab291b709ac8e848139026236a405c85f1015372e1948dca96831a0c33f8b40a83713440c754199ece3222a0bc8c32639203e099824306921afc0b1880f05794bfe97f8c88919f0d5419d824b262504c6467886c825704c4008812aa82b19f437154139dfe1cb2a08c59d0e9d503e2e4866286d70d7c19d836b04960b0c11b8316a81b1c1c77b540b8bf620aaa04c0612705501e1c8852ea80b16b43555403872610daa00c68526354ffe1b286450ee54ff63638791268e0d84380876f0ee61a7c9fdc5b925914fe63b78773268e1c0438b87150b72167c2c253f7809607329fac5f50b094d1e3c89346a6371c2498d486790ce21041cc53f3801a07929f8c8430fbd4fbe96192a70e9a04849f6c5a7075d0f061e084e4a7d7044485053e9a61a1b7a263c13526061afc26388d4a7cf15d4356482585ea209446653e5880610f29f1c66b0d594f8605080c0a7bf0b4437153dd8e321dd29edc3b908ad4f6609e8160a7af498c388874ca7ab143420c53d387f2218a9e8c5ab076110ee1d885a70875035606a80d900514f3e2e89354a79b138c38053cb8f1a1c349e4c6c30ed94f1e082807102b14d162669344a5d34d7c43d92e8a78b0ffc22f4c4f854e313c15653c389c605829e0c13902c14efe2fa8620a77b0e4c33a92a6a7770de40c753b98a521d52993d327094d4ede02683aea76b4dcc39452fb88924bec3ae53b389c6063a9d8c53b021a1a1425353af828a1b3c1bc82c6a75b14a421e53ab8d9e0de43ba53a98f0a1c1c9cec6bb27394e9e1b993a2a74b006409353a38e321dba9d0c7110a5d4e7e383875ca73b18cc3ae424f8d96093c339539b8a1a1d72102c20506394e6692a80c4a72f234c77f88bea72b13e416e936aa7271c1c35d875ca72305cc0ca538f803e049a229c017011d10262ff845308114d4e16b9352a71b011c1d652e98cfa172c974538b8b4a187a9bbc4010a5d4da62708458a4f749ec25152e3829a3d4a932c5330d064992960c13f00514a2635d92878e0e154a35ac3ff08ad1abe35a856d0d5d49962ae927b094d002e0058866a4b31c2c2a948d18d9e1dba462c5a1075d22fe2a18709065e1cb22d7c0530b5e073245ec3f9089122de12582c2916b1b1c37f48af87720faa450c043008e12d2031c06309c9225e1d392a6912b16942d386f909be0faa43cc68f10f112ce24b84b2911b14dc9b4488b828a4b8a444c55924c922062ac925890b71dfc42d41d58b66075243bc28726ed20de2c992c08f4b17dc94441b5836a1e923afc1f1250d074e0d881d2849306d41244247836a091a122c1b50489075e0d881d683b706c40ed42038366080a1ccc38907310e6e1c4839a873b0e241ce44a7892a129a251c495094515762a6855c8aa715443af41898aa606223b0c5510ec11d762a8875c8ecb15443b2444f8a9e113a224c54f089111362a7844c838706bc0e14825906e2092406c8371019144643b85108f7f21dc3df47cf90ee1f3a423c877108d1eb645787ac90cb22fc43243fd917e0ff23cdc8bf0f3520ee45f883a8fb322fc3ec487f917e222a427c8a1109d1ff645087fc8f7b22843de44c7916e131a3f6c8b70fd921ee45b88b4901322dc4044849918a2122426c8c510991fe646287f890c72344431481b91a2206a41ac835112d21ae41a8888908720d442147bb90d61eea3d8c86b0f6120c644a88309033225440c47c3912a1f0a3cbc8bd0f2d21a645e888c8f7322f43dc456790fe159a433c8810acd219643d85668a2321a4288486390ca1442424c8670a21131e43184c687fb21241fe484b90960ff29c4c5b503b306c40ec52ef8a9a4bba9acc01f04b94afe27d8545257d4cc609c818e8ec715443b1525b8d7a496a992c547266122ae2ab88aaa53b14149ac47f18ab21fc204bc1bd012d10be01e842ea4eb06f494e479985361e62149c29b052549be2ab926e9e33155493a41cd836e07321d8c38d076119ce24d8672863306ec18c4103893a040a0e4c1b70391072e0db81ca838f06dc0e341e58372079225dc497097512d624b84b48973125c25c4409872210221d6c38d07590ebe1c683ae88b3155422c43c1871e0f02104c1bb0411116e2aa845a88af155422b445d8aaa117222fc55508bd1dd62ab87748edb155c3b647718aae1dc201ac0351e3109760de825c84bf06f412f425b837a096a12bc1bd04ad09660de8258a4a706f4929526b827a49aa0c9c5590325) (ReplayFast.packedGroup 6 0x6c97c833d06821e3c3868771263208a4a618c2b22ae322c9d9c1c105b643ea615c3410e1a1e3c98c85eb038e0724a608c7d009e16b43a694d327661a0c6159444a9a7480c13390aea2af333c1799156a9872e2466581a71495526ea358b0ea673069c5305157a3da09948894ccfa2fa099486c4c7d8a8e133c0db94a9039a15ac2b7949a982f06945ce4c01834e29aa31ed4c3265e006c97c833d06821e3c38687710c521adc27194d70c8a18f48ab82bb056231f41a382f32672300460b8c1d183617342388ccea6731fc40c98209047a44ca667c4f326721b9a63ecc7d19a22e2c6698ccf09e614e42e684712847508c3735157a9a608bc8ab54d383a20acca6954dd85760ac48a254d7a9864cbc97c834109c61e3c386877129ae2e4c11a819329b7295ca6cc1991835535e3c594d5972a53460d38a58a987006c19e92f90f1e1c343b894c30486138ca6854d3a3da0aec8a254d1846a064ca67d4c5299b28140d08b5ea98b066c0d38a1ea9870cf497c801b04862ed4271878f0e1a1dc411a8193297b29ec0cc8c3ea937151c38692fd0d4653143a6532fa6324cbc1a0833d003649848e3949b14ff069c53f549ba936090c0d38a5aa937069c5365261972e2ee41218ba8a38f33bc69b82431a39006e3c7870d0ee208a400d504183362ea2682c19b176d263e3c58d048037263c98c83410f1e0cf4a51801b003e00440e380c11fb1006e1a093190f1e0cf4a51898f00364be426784d509c61c343b8932f0aae08d40c9941d0bd605840ae8043025e151c7ea8fd9a082471c107820d1fb1471e87282151f3941068b690c504363ef27ebc7f10051294600f812e80371e3c3868771045e006a2f5c4e3099e071c022804f02b5006e00d898f25f2133c98c83410f1e0cf4a5186cd09c64cbc0b0815d2082010c0e38fd70bd6473c36e86d9238e02648e645eb8086071c2f5820f21d61b7487145eb8086071c2f485e5264a04bc00f80c1042a083c7ce401b931e4c641a0878f067a528c97c86cd0d924cbc00d904114a246ac930949b2392168c2f5549b8b5a17aa528d3190f1e1c343b88341067a528c997812b25f21b3436484e3046a19140c9926114a2167c2d6949b0dba471c10790e2a93743ac8e5c20f239d29463a691c90a92168c063848f298e472ca4d86d91fba473c8e2841314a1526e10791cca4c31ac42f291c8a08345c48b286dd0db245ac04c916e80370d04386898f0f1e151c3a686a303924cbc98c92f9067a528c366926100363f5e8d585eb841e436a00dc3410e1a1e3c2a3874d0d464cbc98c92f9099e0cf4a5186cd09be135427187710aae08d4322863d1faa17940c994bd29863f5c09384b529320e34a4d801b011a0fcca6686dd0bd6470c0c39040a99b08548e35261a2e2459436e85e522d53f5692a94970181263e97c931906821e3c19e94a3265e1d1c4c7917122de3f5436c91649fab528c8b786cd29824314172916b22ca07d413f8c86931f1d2c3a3878f0e1a1dc42fa92f9099e4c641a0833d29461b3436484e3265e530417291c90c8a3f54a5e86212986263ca639261024e04bc00d8161096602427eac4df099e169c30d80c7091e0fac2318fd5041a4382a65c1c129930b3486d52618bea1b3436484cf0c364984a61838d254e04baa63d4c7299243a41409060a99309fc13e9088a98f46b483f828921b5472e86d90df21d642cc874906121c20ad4140855b199547268e491af23a21b6c8e551c9a98e472436c91a8a98f1b7436b91ac9faf3f3c7ee86dd1fad5316267949f254e169ca61c025004e4bf2a60c5a9039152fe024812ea97b004c00a92fca977150405e8182962b02dc53d4b138eb22c5458954b9a97211fc2448b2ea97327d423e89eca96f05cc18b94b5844e0642a59c1a7159152c63b887730d9a4b2292cc6bb24b152be29a855ca95b14d423e855ca957013c25d541b8a36506c25c54a9809e014c25a4ce78c22184c67344498a1a1122a53c1930a56138422f54a58b4a1ab2a4fd2a7293e4b0aa51c2590ce219bc3b754a1a5864a9c07e949f80a2049aa4ec5190a360c72a4dc54725f21c342678771258618f435192fca93312443f2848e880f101c01447e589f61f92a4bc049009a12d2941d47f032606440a19282a92b4bf43b954938e121cb2a48d2c926031dbc9808770a91f1c2c098548d8a5210d2a45c1730321522626884e107e1521e0cf8b5aa90b2b940d089e8a90706844ef54378d7650daa40c6bd282d51fe0b7813f031d51f63be8b54857b09bc15e46e38c2a1b8a9f8d3f1073151ee5f8877917e5428e0b683290e12428aa3cc13f25c11b8e37182c50e6549862fa9260a8ef068c5595475968e51ce0d389f6a8e34cec088832704860a32a37c7b1110d51b60b1881d19111146228848ea8d7068c0d28a68a8d32d2c3bf8b44a8cf2ac43bf8ab6a8cb068ca31c1a5154d51861a68779246d4c1e389831aa58305d412d525d82864b02851c243068e4c1c92e501b8222406c0c390a2a5ff1af497f545f8d7a1aec5d6545da8be51729d9c51b0a320d9c9d9945aa8bf1de43bf8abaa8bb2b0c3c28abca8b70d9c3b7545986c6064a372c4ed0dca129aa2bc7090c1e1cbaa2ac0dd0321497609a925ca8a715e4310525d868e4972405c7870a6e505a288c51111950a36405828ca8a3185439754178cfe)))) (q (q (ReplayFast.packedGroup 6 0x37ec5154df799160d142aa85210a3e15646fb8dcd063a08a411382231c06381c6348c5b185a3ac63198e5d056a3a7a703c555069a346c68a8a690c66033c7074e038aaa155c2ac8c6f156e35ec69080cf1bfb37f415a8e029bef0d142aa85570ab237dc6378ab7288635ec69080cf24ce08b41118e009bef0d142aa85591bee30fc6348c5b069218cc6169267045e088c73d4df7868a15541a5834d14f634d46978d030c66033c933822f045a383a645c3450aaa148428f855703fa0c7464582ef1bee3ac469d8a7b1a5e0d340678d031c0e374a646c78319193ac6290851f068a07f418e8c8b05de37dc2ab81a12a623ac2a73c55529cd3ac6290851f068a07f418e8c8b05de37dc0c381a11ba62984703c22d24cd37de2ac8c3f298a2d7a646c5551d9e3b84a738df6991732347038e931916061c72a4d8589b6155c2658d85019e2af43c58789158254645614d858aaa136c2ab84cb1b021e2c3c48d852a32361a72ac5570ab2383651885590aae31bc0d38b709917323470385210a3e0d140fe831d0ab2322c1178eb7030e37043198a2b18d237ee0d38b6a9b8315542ac8a2518b632560d38b64992315542ac8c0d0c663022645c3450ab2499c72a82b51b8254bc6454c8d868a15542ab8235045a3adc9338e551d260ad46e08c91192a18cc6464dc183da079c0f78dc11c6e558c7584dd39c0e082c10982111bf63834a728dd2aab70a6418d548393c2069c5624df18336067ca414de39bc63a4a6f3d55b1bce375c10c8df09d6b36746d48e778efa36aa733ce771cce083c75a4e778416086473b475f83621d7aab5cdc11c6e07a472a4e9b8636089418f4e5980c20232728c1bb041215ec0144e419d7a3a041058e4a9c4f39447138e4103ce3962713c1ef03ea389a728ce511d3607ac7194ec5aad63b149518e6b041638eca72c04b29c955ae10982191cd638ec0528209009615ac0e555698b460ada6eed5691bba083c6f85569841a086c73b55679bae38ac10a8e44aacb3a041068df69bc7378c10b8e32aac7168cab0c0450395556eaad821b042e3ad2aafc7dd0f6201f2aaec5730c41556e71b821d1c8955662aa8559157631cc0678d7eaaab2e8c5d9834917d5551eaa385592aaa31b4aabc1a515e555560cb955383362d222e1c5c303c955460cd8c42aa071564a19c2df05aa540ca19554f8b7e0792aa6c5bf2a9701840f25549833e2b5aaa3c5592a8b2b6c5b7819f17e1550e72e8e9f03ce391a933c4db09ba0b2a92bc44524cd3736290851f24ad36de6db81f903e639026dbcdcd03ea36daaa0c043012154fe070805700f954f626d855709962e1c5bf87810efa2e0ca8c8b84a57b4af4a9a553b80b254aaa9cc05903b154de2d985d6aa6b016ca955533846608c47075531869a2a0aa97c34b1805398e15a8e62980b301451b552d82a601f2a95c5b703ad54163c08d9e995b11cc2448cac99331a84a824c058aaa156460280cf193154a62eb952790d61faa56fd52518162b7c0d48a18aa4b54940cf81a113c5549657d819d1481548e0a78ac6aa4314143804f6984f209f48834f179e2e07d40f98f689e2f442c0fc8f16812714042828092907b00e41cc883d017d547e1f083caaa3b210c3d9551baa3641fc14190daaa3709b41359062901f0b3c40755198f264d6aa8bc4710899469e35d877f0eb94246336825aa10b421484890f104e2469a6a8cd511a9611ac6b05085aa2e421413e90e0aa2f09941339066a1cb545c13e826721c9545e87a82712355351e23e84710906351a6a8c46508ee3542a7ac05f02aa53d2a8ac4fd0a8e1a6495352898ef24a229d0c5492741544e1f285a1008e0ec2a82c50502464b14a8284b8aa2313c4235855caa1f03ec0548028aa1b13c4a85c5370ab954260a2835f0325541e2788483026121563348854aa0b1b1c09e86ff02be0ebe02385a107ca0ebaa81c9e703422b8aa80c1a515c553fe5b881a515e944fe0d28aeea17b0b3c68e4f519e5a43cc85e81ed1e353cb67a881e703e63cb27a8cf5103d244faa7ec89f10e553ee2d385ab0e9d53e65e385cd16f132165c085cb16f131fe64285cb18fd53de2a4861b0ea553d60218092a9e753cca7a9167042e3ef2a7ac20b041a3f42a79d0c521ba08447ce54f1a9e243fc1068ff4a9e308441058fa49f8b46047e28217219d53be1568fc181fa097a615d4ef18563f041078fa09857085461554ef9ff2440c10691849f933f24108821721a53f267e4820b1f51538e279847d29c5263e4c78d06a9db008c00a80c8a9d753aca76918d0422400aa76c213043a3f0aa75d20b22fe08547f854e9938a172c4d454e7885a123aa72c5a90395538e3c59424a9c3538417982ed2305538690482f1231530f60cd8c3ca9bf28cc5b981a71905535e0d38938a9a708348c45445a8625214997c1a9033e287a63ec5ad039129d663e80bd016e29d297cc1a714f9455e34191569a3350442f2401b8f1e006c1c24c7d940a02ec5d84c2b8436432231ec013018117ae3c58cd080370d0431e9319298630ac31e932f00364be419e83410f1e1c343b89319045251140e082db131e534c17990c70bd607242d68c7d1a3245eaa69d0ef039243bc2f585ad18fa34648f5544596ea323c0d38a34931f263c6815157a6760444430880d0521346634194450f163462615c63d265e) (ReplayFast.packedGroup 6 0x19b43554ead82e6156438985490a5d3a9e8ed8fdf082a475274fc7930d361d3a74ace951d3e09ec14290f49d3f476c914827f22053a568ff912704ee48a24ddc5cd249126264dd89890cfa26524ddc6830cfe26ea42ec68510b93a36a1388ca9cf713a429d867d0f0e217642e84a6935b185430889ac9ce3234c77f87289cd7234c77f88049ccf08cc1c24e638d861e44a904e5d871a15fc2b784ff096a4a9c09186ac9caf4dcc3954e558cfa300a727c505268d391e35d948e9c83531c84a826520d538fe00a856f039538ee29687529c1f0cf41aa83849c1b14d4a714e09a9d22702703d48924f9380ea788fc49c0338040cd8199120d38064a581a111c937f60cd88e49bf7068c4834df7802a008c0604de39242068c4a54dc3837e30ac10c8fc8861f0c3c2974d318fa2060a645c7130ea525d62ab8499071e249e3678dc2924b1ddc2c28c9519161e243c18927124a16144ba89db12b634c40cd897a9ba714149ae4d31804e1a6c1a0838506be0d6412f87a292eb34c400d836712ea066c4a949279916161464a89269ba313f425a4dcd8a0a12641c786c71b8704f427249278f061e243bb8927124b27644ee89570d86066c0d28979124a04e496a492799221e0c1c68015004e276c4ad9515025e066c0d2897b115a249a6e0c145059536161b088149a630d0434d838d2a2a005401393191902323412f81290555323634d85052691322e2c28c95138a32344c68d8519160df46984c8b992a27143bb8027070a37044e6877b191627226e0cc8106c2097a645c385004e1a6c3a786210a924d0412f835f26ba141464589209b0b161464a89c5191a2634698837d06ca1e8c4e6869b0ef62722698c777070a0d044e4861f0ef618444e686c30ede1dcc296894b002a008c11a8645120e03040c889b3016e25bc0678f84991b161464a89c50eee00540138261039a34c44d1825d1b0a0df46e18dc1191a266c12194cb130532361c8838f05861b1c3b989cd0c6608b46464dc386fa005413081cd045e260c16181c11336090ca644dc1934600540138023003a370472889830382435417990e69b8347a4887826523813616130802704ba35ec6c2835d133536164d18243064a468c16689829af71ddc1c24d318eee32044e6877b13920cf4656c357070932563c5877f0f0a27344e48c9186ca006a646c45f1365322e4b7819d120d211623683d3108a198a602c4e90ab9300e29d93b5094d1cce25883b08bfb16e42fe85848e571cac284873297c3184432f4a6b802e03023ffc04d0b4e1ffa28fca6b04662f846458eb70a3e08ac1198e5d044a39ec2aa85591d3e37446058a19042608441c08cad191a300a28fca6b045608cc6458e5d044a39ec75b95330a3e137426583571d3e3744602952505e2057414c8e8c99172f842aa8c8b192206840cd8a110c66282a648cbe114d608941188c8b192218cc55880cf1a6132462aa8a9f03322f6a645cbe1191615542ac8c690c66316a645c5550ab2300c3198c94980715646fd451f980632445358381046608c4112822b17c2550c6bd851f0a2634c47208d851916539c3a98e672ab2192c7224d858aaa1114075855b153d322e6458e3e9af715542ac8d311c821df43bd8c691aee033c5584c9194d60e041ab822b09b6132c6e08d7b0e02546434f8c0309ba15646f3861f0c4615cc2f3851d24fa55acaa3832d2889300e5358381046608945f08555180632447204d7b9b8229ac1c0835d046608941158be10aaa300c7208de71bc616946c28c919af632440cc953c9b0b13742ac8e270bd217942b986210a3a49f4a81941c8a3b147428983e91b093706535838106ba0d5c28f85130ea20aa41568fc10ada15e430f8de69b0b0f9421b4c8b9ce2082c7564c2f9d02082c75e4c039d6e39ec1058e4694d72f845358c031d2a36146178e570446322a6c2cc91191608a47634cab8efe31a2601ca6b17c2322c114822704463b1c7048e57180615546bd80cf034232aa6bdca3d0c66290a645cea70a42147c735831d1d8a322a601cc2f1d292f865358be11d4e300c290851f0aae1564762831d1b0a35eca7f94469b0b1374265815d023e0f8a5f0c22517c135ee2ab8559288e06840cf89fa980729ac6018dc117c308c41ab83811a622f8472a4d319ba638025f0c5550aae370c0678d311af62f841958d851d79370e2ab8ab70336285a6e0cc031cd63a9c645c2111bd1300e112822718063822617c1ef03ce07b475f8e3b2ac6370a601cde91d4e155c071817f142d29ae64583451bee29ac6e68dc124ce300c1a5834d03422982601c3451b82499c2aa85591bfa08a47018c03185230bc3198e5d1ba23a7a701c5550ab20d247018c3a9bfb0d149338e4f0ab2398c50e81a70ab22d726e0c559045e08b41118e7b1c02061c6e086331bf537365358df71916155c2ac8dcd045a088c70081871c1937361a2855724ce39540d08a83068e29c2535c5570ab229ac7068a6b0a42147c1a2831d0446089c6e68df70aae068453881871bf929ae290851f068a0c74111822704520c6c6e68df70aaa381c1a68e0f14d606845324a6b834218cc5354e0f830e383a6e8c1ed03ce07bc6e88e472ac63b52703c5550ab2381c64aca250aaa156464a4e0789ba15642658e03143a300c61786332a860a640d4815d15c5380e2ac8eb11bf7)) (q (ReplayFast.packedGroup 6 0x36a43c18dae877f0ffc1df56478f264d02b22c6110e5d590e27e92c4ab6f140cadb56418a6e4c72b1fc4030165501e24c9406ac7b14dc3975405a80a0a9ab1dc09b107958e621e843907fe1242b1bd0d9225208547d756358a6e2012b19c49b0d6154c60de953088b70ffc22d56318d064f7ab17c8910e5d58b63e1883eac5714cc25155e78e121844af353238aaa4c8ab14c3a90969589e1118316ac4b0ffc4f755778fca4b2c95f40d781ae55dab11c83b1109588633e86dea7b70ffc24593daab870d5cae1561f844e0c72b0ec6cf06c21dca7b6cf6d222e07a48ac561b86ee094416556198b963afa9f4d3e9094d585e19894baac2b174416d86e6a4d349a40c45613a8761792b08c05107d94c3627985330d064c34ae34205914e081401453558b9a4d52b07c013004a049ab06d2c3097613ec1e5560b875212ea413c5a7104d5826008856d04b91cce0288732ac0f0e545d053c3899e4f0a3f5c8350fd54d8e2e59362ac0b013c0e35603849e58069318754abff070488941038232040aafed4fd0cc157ee2e68660abf306f40dd8316abef0b6c9b555f58b4e169495355f38cfe4f7a11cc239062d57c62d3861eabdf15cc30f55ed90f61b7aa01c87510be1574251846128050c662fd8318a453184491455eb8afa187aaf4c3332bad579e196872e90bb14ec42e55e5838243b2af1c8cb10ea4bbaaf0c89f0cb9577e02e8028a82b13b4a0a55dd8c5219729e7c4f7279d576e01881c2820705d4081443b887610daaecc4e102c1575e308872aa7ab0e94450949729520152466c7cd0fa2213c46693d4abab4a4cadf53118a764c42ae9c105262d329e8518ba4993b32746a585d1194d32762e685cb1939574629b942589e65092969c4b525a64b0a978c89f11910f462e584f710f60f4426292f0ab8f0b6cae355cfab9a513c678436d8d9e0db49ee55cd84c2513c3418d8cab971a9434a8584ab9316443db55c78b9a1b82908d211082a3fd2ae2c5cb10950ef61c783bcab871c4c18e82070c4157061c98416a77b169c2ce83ea8dd31ed43d543d190f64d7c37493bd07a156fe36783770ee9106624080bb0c261062261c4c310912176086885cab7b16742f1556f8a7e55ba3f0c75f00b21f82758c2ad0b4a3ac235cc67d0e59002e35c800a917b0fe44298863098622f2addc5710b021ab29f3c56927cd56e68ef828321f1546ea8d90ed234609c484655b7a912056aadac6ed03c956ce2b785770bc956c689091f903ce4582369c5770afe1b4ca7855af85aa332a993c4ed264d56b62818090ab57428c68b55a985960b0c365825c9a332be403c89f0915722ac68c55a78ad615cc2f255a5809e0732ad1c6130cc556861f485e8ab3f013ca1a54efa9de0aa2acec0fd04b941660c39058a8a715b4a29441b8bf6082220bc4170a0e106a971d2e306960d1c69052e39a760d346814f099e124b8aabcc78f2af1566e2e68662ab33173463f48c587be2312988c4ed2621565e26784d1058d5656335871eab2715ac2bc86ac9ce31c1c73848d186c22342ac8c56b0af21aaa691c6bd1a453c260a781531e1155eeabd8b0305b62beaac7c2c30596050412e558d83ba0b2aac5c5ab009a209aac4d0e5212641a4ac3c265210d561636787729ce339c49445583899614baaa3c66d2a8d56062d285a7097555fe2b685790c394b8e9719092aafb425c0a68f56aaf70b7416f8c82877f0efc22f55798e1a1d4a371c67f0dc510262aa83b9081155de06d8028aaeb0d6c937557391823d9c981527b89e614d4341927aaae3053c73d556f8e1255ba21fc4cf087d49661a59258aadf0cb4a28556d86b64e8aab5c61501761062691c6bb1a454f7e35e93deaab30184048527b88ee0e5493d855caa8f16b4356554388b6117c1dc8492aa7b0704881553389f64de2a98c1b7054d54be23b8a8c999b1d54259c4fb09652c4658882d705ba3332588cb0505a22c42a92c8a102b5540e16286e0a9ff172c2e68a38a487490c85284a124714f56397850927a953e61b488b6a36b0fe41db9266a30b4134814820b207145b68b6918d237e0bc4905516da36a4614176916ca36b0bcc17791b4a9e30e3c24c84e4a9d3184c32f4c85a9f2174464254e785ca1674aae4251845e08ac3ba410384a2040aa71c4c909ae056a081c1370205532e26484d702b94dee267937aa99306f40dc82c8a8af135424d825d0591481684c920509424832a25c05d2887010404851c5a32a4714178921ca86f120423e8467153d4eee469930505e94ed64a2894700514d0e49a89330051021e35d9342810b021400080868dc31b8426086e89cab13b472a53b1855a0a9c336825ea6a7035c78c532592c2258c014497792ee25e4014528f827602240ad52678d761c2c31992fa8d931b3c364825aa4cb13cca1b51e98a7e515a6a8c4f324c922562ce88949a8f351c6a8485584d2215209fc13f03193da61408f6895ff50fc57f484b89f24d4a1c5c38b10950ff61c583fc9d3f0d0474f4c058a663012399c5ab0e6547562dc82e4a38301140e3510f828a4eea873c4ef276120de01c883690b7154442d4fc582724b827c2c2a528953b5627d93249d8f18cc22487609d8b1aec2a9440788ba116c1df84069d7f4bbc2418eb790e6227c3314409892e4a3a056c52f015a1022461c6bb11862012758c2ad054e) (q (ReplayFast.packedGroup 6 0x2aa2533ca792df2299c35f83490e16240c4808a0d033614e40d28a2713e20d8c09c933103265a8406e84e70a062a74098846b1511224644894aeadf3240c48096f913e25bd4b7ec13d06ba4cc40c996a1045a133c16556fbadf227c2b51d6a303255be60d28a0ca7f31e449fc56f7834a27c2a31d46314194eee12193bb19115bd6b758a26ade71c24197816b05e95bc61be838323d918de31b96ef8a5a443ab36d3770b09264e4c9966c9e931b1c7a4480b8d7a202a412c709104a1cb2b76ca27154e5bae0cd8a0cadd3131443656e78ea21bec37e85bb0e215b963c991b9221209948f040898276022493e56e3a4564424b70c20f23115b7e34f96dd8b3a1beab6dc7070ef61d72433c38910cd4ede1ab82089a3301841f485e9012a55047ba813d2a992c9e3618772947f560425d92c3086213ec9db468b8b2e1a2a03dcb27147e01ec03a8a88964f346459352bd8b420ec2883c43129cd1e9e21892aa8d17128494d87a70d1518d62df806b8c6a079403584e4a1d34af40e150898182028c0c64283802e003c048426d84da0a0cb6d828504d64222143ca01172606845ad426dadba09b4883827521b909b6136828721d15b76830906504de41aab6dc283210209cc84f428385120a0c13891b6adb331ac636877918dd3f265a58b490ef22d1a5abc7870f022d5a046c017001e0232615cc2b1f9208741098f9aadaf01041f146698cd20922b6ac599051200ec0e147f781a61eec3fb56d38b1e070ab68c1e703855b3e2968194ac4f0d54a7c824b2c4d51561b19454ad9b0d9c00d56cb9ece214c31984c5030e1d8a522ca45196e069c5c156c981ba5422b63d6c704fa09c48d756c7a12e0994845411381ee044aa1cca7b2872295ab62cf65079a4852b61c29d24a55b062808492880b101422f56bf9a622182b5ec0fb02f15aeea278d1ead6f5adc3c58787197d5ae60cd8c74ad6f32f43c48cc2ad6b1e1c3c08bfead67066c6065325a64a066c9a156b1833625caa11c4f3284557463c3867f0d7a5742b52c7870f162fdab37cb732a3b21ec9aa544f8f0e1e1468d4ce38f1234f252ec78b18e526562c683cd010a54741cc43bd8f0e1de43c28da080d301a4267813906ce063c1de898d13165a821dec3bd2d4a01a426796ab02720d9c0c7851b28fe006cb50937b002a39740974993ad42063a1dec069099e04e41b3818f125e24c4b504069ad56296cb4d969702720d9c0c7801b00d20ef45ca892f12622e645c98b89172214dc35e867d105e2e3428196a0905f13cc2e592ef105e1b7a1ded6ab14b60d9c09c818f0a5a1dd4314969b00360ef46788995132633dc29c84f314ba21cc44f96a10a06338cb3785cb0cc129762ae8a4f891229721dec3672d2e1d641de944f19950ef61de806906ce04e40c796ab14b65a6c0d38a4ead5f232c52ac8751809293e2a188f114aa296433e88bf119621d4b5092ef0a06293a1ded6a5131501a609c8367031e14b43ba85270a361fc4a3f855909fe54942728069077a5ab64c596a5125d5aae09c87910d864b52b54d2d52d4f133cb5056a5834e23baa27c139031e146ca3f8cf3131a262c5c9801b2d4603546788cef2a4a33b4a27969b19d622fc27688c710f64d54641569b8eee5a6ab51c5052d4305840ae805d0086543ab4fc0450b460732b4dc3632d361d64a16569b9f8a5a6c679801b2d3b0d0c1c2569b8f0e5a6c00d9699ad322e6ab4dcb99034e2972b4cc1a714bd566624e8cdf892e04ba63fd59918fe174466f56979ee205bc09c835f03263f14b4ac22d2b515a4e9bd82c6ad23069c4784a5b94b62e5c0d38ceeaa4b13fc0909524ad1f19b412c418982da04d41a38188ad1b015c01680e101015a2e2c485b5079e195c2eb56898b1a1d7cb43c3992d0b20ec3f1555b853e556a994c4ff26514f5627d93d48c07180c1045683ad0643a48db827723595a0eb41910704ca477ab41c26304d643e2b40c3250486070486e44c590a63d9c262567f86be0e12b3ec5fb0bee0c72b3dc5050df959e63598dd10d5959de831827521f159d637683c0915f122c45753d38a9e14d49e950afa15e480c13e912aace703ec0935671892e126c359539b8d9e1dd2262c44f089a13149cd566f890633dab36c139032559ae1e68398acd3423484a828520c557b62a3869925ad202e279880aa80b5014155488b827a49f4045888a9ce314dc27986bb0f0a4a240988e7111aa195caf640db81b60efaa64c13d0d8e5322aead2c92ba9599e2f085df2591599629b87892bcd225e34e84fd112d22562808894982b13a460a562b89d258aa947c503251d04fe0b7813e9fab125c7ea52e989d64ba29f7c54727dd541e3c19506a83f13b4a0f44c78aa2131a79ed5f91e7957c6af88436acc7025400146078802181ab2ec4fd2cb9598614d965f8cda1acab2ec7930d324b9ab2dcec7063536be6d78b56a7bb0dc49ee56598b9e3afab2bc3332c89327e34295e8947f28fc03b8c9eacab177c38056539f0a567c3aa56518b4a1acab27c391071a10f2b26c72904f61cbab25c7070e5d3b1e24e849b04b51d8e3b184c51d8d592655c8789157d33feb248cff0f1233e2b24c7830efa33da73bcdaf16a21e245ab4daf8f061df45a74b5596aa1e0c5a64d87a4e608d49ed4d7f9afe1e243c18d869aff36043be8d7e9b5336a43c48e769b53) (ReplayFast.packedGroup 6 0xbcc67c833b1a810d462f986dd0eb61ddc32987850bda0d4417991c910621d1c63d435186a225f410145ed8dba027c04e905320ae3e0c3a394288b8b1d6c3bb8dab0c9e17b4a848c7910620bcc6a28e0f0b8920c60c3903e8bdb40dca84818718f117166d48da483ab1b1c3e082bf0d9e088c2e2875b055e08b40ea82f32352193c81e9509030e31d20eac5f30eb60d444168833022a20d410181d5013e411a2e2c6c70f821d6c36786cb0b8a06e48bb864f0bda36ac4eb86d70b0a16948bd45ed8d8e1f048bb86cf055e137c116875b0c9e17b43149033080a36040ea8893157a20c40678352aed745e417991aaaed3013c14f81c6a53709fc4dc458b8b160f3494d536fa4fa140c9b756618b5a5982bb3c04f03955abe29b96af2801319e34d8c66ac4306a44f8539789d6172cb1052898ef24a2433e9396a62b048c98a57658d0a30529a6cfc10f474d343d156e9a1ca424a9ccc24321b53c169cc908d02a63c129ccc14f029a3d2a7c9c7930d363a7c1a096df0f453dce0bf817d1f25204e23886332dd104ce1a486bf02663222224c3b708da18cc22491a6883f14bc20f9398849f1a541274133902604cc1218f72ac37048c25c4253941a094c55451e59e2e4792a0fc6830d7a0b44a0f48b78d9e586a11cc33b06b60db41258239116d5c8e09197228ec73d9c429863308ea1d8a97dc7070d76119c1fc93a90c66130c97d45118a2247a2bb1c8c123d1130e26188d2aec303749c250578dba1b6482b5675a95251223f7c7ef2ce95d7e0d389f0aebb145c294833d0ea50a36341828ca37f0df48df481d8d7e1c2c0b1881d0ec95b0e33696c285430a8463e57478a8e125ca8a869925be1bec3f9838d0b420144b0784db0d8a1b04b3985850e225d1a7e0cfc104be0ab400881ca914b1c3c4529452aeb715d4368825d058d5d66b4a8192a8e31a0c1689470851b4cec193811105195d5e1be801aacd700ccb3557558d861404b338700aea75914793575189c23dd29fdc6c3164e4fec3b753f98d864fe2a2dc1930322138c296945aae9f13fc2ac813928b2549436980d4ae9b008c0138179280d5d2e0cc89f09103530463e874e874b13ec95392c3074a2202ba4cc7d00a6071aba3c1e30e995d161348668ab1f17d49c548c5884e2312ac2d5850d9e08bcac747f7813e11143fb8202805f05440178082ae871a243af574189fe4a9a1d9c7390e920eca984c06128120794048813d261154a60f89528ae7f01049f055298b6a0f3401985932d121d7c3099528a53700f494d573d80b216d40f881d8ac5b1284b16573b87ca0a0a0ebc5b503ad4fb602393ecae732a6405e8a10ae675ccc05b80bd13d91d163a28622ae6f15e435955938e8e564c312562dac5a045ab9ac2a128915cce4ef80bb159d5cc694c84b8a9572e4c52b81a32d2e2c0a029c05329555cbe0d18b02a757443c29693aaae5b1b3c165556b87f255aab74d6e918095cae27986bb0a1a141c098424f8e1e093aa28c543066e5142b94c1730a5d5c9e27e86a1268d596e2a496470e263ab419e83592cb55c9609293d4ae471a84b2157218a5a063208ec11d25855c7e2a3852e9a370fa4a904ba7974e346a98fd31f0305516609c945898031a849944ba798022e9ab8dc3172e360c72b8ec04502b15c6e0ba9090a7f30d9428293f8ae330e048c45717826e3dd2b09c5a32c255c565218a490f062902272c4e507ba0582b89c1bd03720b0ab88c77f0f0232d2b87c7830ef632e2b35c58d2cd50dce0b9871906e60c72b86c56503b15c2e076952ca877136426684e109a650ec1ee85e6aa4f549c85d81f11ed9549e0df81f71ed9075e0eb95270ba95c262a2839f08695c1e1bd80dd0eea14a4296845f09c20652b82c683264d5c0e560877d1565597e3638505253a1bf42cf965eae033b1c92986710a5d503e09b81191ee902be94a85fb015e0822043c475010d319e3c98e9f0df61824a07499198ce2642b7fc49b04b95bee09e82cb02c20574b7cc0612a815bde09c818c9833319c60f4991983230824c4c9891321319e6338c770d0a3192633c67f0d06319ab7ac3cd1079306633e8c18924f155c49355ef8b9e2a3a6a6c13b00c5327664e8a451ade173c6a655db83d643a2ac8c41510794a362b495ee93b356449c545bba51a16ec4f849b98b32576a4c8c9b913221a144ec5429885a188a2ddc67d28510f5e2dd943b07ae0ec427e85e8902f179c2f286c7102d5bb627e85472dcd4dce33e88bf26e64c42b75d1e12212079c8a956a98022097ab34c35906be097a911d6690dba1b649115669a45e1b6c912564583e607b485b55b9a292079c87f48ab8e1a22aa43bd66910ee56e2142c28521b509be1379682ac4f589c134827f21b9589e87682732345518e1ad801aa47354842cf8e4e955f0c0412e4aad955a44642c99114955b166c2ca923895571e0c35d882e95531b1c1634aa78a860cdcb224a9d8676589a544c35514cf0cec1c24a278f264d5a4f8c90128c627c47e296ec941b3dac9358043025d240e6e291e892032a9cb7d96eb144e299c5578a9d141a1e44555801b155a14dc3bb8aa91206240499881390a5a064cb5084cf0a061dd4544862909064bbca57c5cb2bf92a765338aaf06ce5bd2506ca0d14ce2abc48189012dee29e40cd8a2694f30d9c09c93312d52064a533ca670f06))))) (q (q (q (ReplayFast.packedGroup 6 0x2cb40d389ec9d8353446764b339f1e3e541348f8c96332c2c5678b1928da2cca6fecab1034a28426fdc4692ad5378e41a8cbc937b089c4de4c958a06022c0ad49dd8d8e1e524dec37d032604e44d4c9a9135f4b3c0d181a916fd26a696689e2930741b47d7814f2e6525e680692450436447a493c1452b5124066e3927491ff1bbca1e48dd8ada4dfa45ec6452e0d1d8e28293c08dbf13a477b4631a98e2722316c19b1345187695382a5096914469d384e325e9002e288800b207d153e05d900a8017002c28889a31f8a37ea288cdc30a22002ca6b8fc50a2206a47c94511801623e42888fc50ec514466fe88ec8a0f3f1449544bd8c661afc3ae444f834e23e21dbc3652391043e2a28dd08017113c005807392a627140d3890e8017043c00588ff089e01cc4a783b712ae11c427985370aba113643784439dfe579a1dbc47109e60bac221886d0aba301429885090a0e38044a383871256256c2ac8633273a499c46b83b710ae24f422691a909f6033409c819306be1b4a221cf67047a256cb6683fb9c0224aa087c00b021e0f4e0d281a711c1043e47f800b00e6043c29c84f308e215744368f67047a21bc77f844f07a60fec4ee84bd117e411c4de43fb87a6002c29c88ff00e613cc08784710aba21bc77f85dd089e110c823807307f5110e1e9800b0a7223fc03984f3021e11c42ae886f1dfe1774227897906ce4cc428d8e5d07f70bac0d3891312021c2497b43d3a76a23fc0058073021e14e427984710aba21b47b3823d034e245a1cbc503071a0e3cad983ea870f155c4d7423d8e164e72087c00b034e242a083c1452e5a4eac11e819280e715ec2bf85830aee15bc49293670f02253c4eb96cd2d61002e22788ff0a9e27044a58c9502d637eca1489c90e12150c19792fb139a22f4318862d06ca14444db849509da19f49b988bf020e043c46088cb118e218c423885f10f60fec22184a30016266c9b68982801713b44e08c9511ba0e1c24c838f124e140c4c18e0913520f4c36f839700e6002a288c9c9138215ec2b78de3208e39744cd89ab0c3a146c288860f26623b041a3896e917b252ca1489c9065e150c3848dfb02d6270464a844f11fe153ca0389b7208e26ac23388bd2ec5501e4a594291392270464a88ff0cfa22fca0388c8a5f7272464a854f27524bec46989ab1dfe411c39694c78cfa26daa14cc911382325447f89cd0e1618cc9ce88d7280f227c64a890708ea57ec4c14dfb924237ec4a549afad9a26ba8d4c4fb0a8e0e3400a8027096a46a495353d386ce4cc29dad6cd1b854d9e2bd857f0b0615dc2b79366937b26f433e89dca6cf1e1c49289d2906b5c4441a53438cfa12fa992c503124d46a635381268a231c242a783f90a21464609c86d2a0ff44a480b820d233d3a061078e80a08f151472e4de389320e3c27f8926935f1c34ba644bf8e5a3bfc9b3444f889e12fc4d78de2a07f38044b749af897e113c4d78f93834e246a4d7c1a9097f113c25f4943859e090c83f44bf91c212fc48348fb9286531c13482732ced1d8e47084bf834a2392227c2eb11fe153c1c6857f004e141481f82af04be26bc6e185592d5604e4a7886b7089e239448b816b0e160d2425f8765103a234c4788d8113e2125442483f911f60e3400a83910af6160c2b78363031e064c28d93e11f26187c21e44bfad56245c47f86331215113e6e196ab207e23fc2bd857f0b0615dc2b7844f138227344a5892508ea1c2c1a4946d0ec6263444c88c118ce2a9c4e4444fad56113c0d3895a889f113c0d3894e889f0d2438584730a0a156409c94f10d6e26bc2bd857f0b0615dc2b789250c66411c09888d7097e215c22780cd28b1370e700896f11da069c4954c2b9b8630aa8b1d16322b611148184285ad0646441429626a3235a0c13d9626a07f0bac81f899b06ba46a281fc2eb002a009c011801d232246a481f51c98f222c9a8d4c57f004e04f46e686c7058e097428f82951ed5464600a8027004600741ae903f91ea069c9a149af935e252c2a1853d207d25e60cd896b12f2414e19791e8a07b00540138023003a4c924d7c537207912f623889af13ba414c4ad816b065e4f4c8f484bd1121415e1b19330a0a71c2c38489dca07b14e4299903ca08f1c2c3198760a07f0e344e49515136d40f61c68015004e008c00e93b52a2a255a6bdc7131af5390627e86c729e1360635089b29af715640b99406936713fcb0d4943a98e3904133827121f123fe4a188ff034e26ca419c6c7106525f63be946c906715640a294f08bdb04147b542c19f3e3efc1078fe883ab08b46c0875b0d9e17b416086cf057e07544be8d8110661d6c2718d7b0682064ca16903d1b4234ec3258cbb04460b6cbb5503d8f165ae26bdc2c11af538ee28d8e3a90671d6c3bb88330bd93e0e0cd8c7890671c4c4194d818d8e1d6c3678da512fa33e60d38ac092fb1b3c363875b17fa2fcc3c58bf891271b641348da519fa0d046d4483599821e2c65d4833867a4c4c3a948318a8e4a9a2f6c3bd1b5a1e2c6d345c5867a188a1a8cfed0dba40420eac2bf0d8e0b043e081d5044608b43ad86290d9e1b2c36384df0b8a1b7436c835122d646642f6831729c235043c58d3a8bdb169481b874728ba4e2c4ec86ad01d61014151949923210d4636e875b0eee0abca84838506a231d4660883105b6) (ReplayFast.packedGroup 6 0xa5c12e41d9805600ec736803f0fba1ec40f382491b7100ee01d8ddb03b2085c732423b8a46125c28a824683b31f743d8803b1bb608ec3ef886b0002079c24b81d905c236e4a8983e1271a39cc9e884250b6a39f473a86db0baa19241198e7885c300dc0f3824980b25c2a11dc04700a236e470c805901da1faa0ecc03b1bb600dc0f38e6f03b2011c0288db91c32016407787ea83b339bc6ed87df10d61f743d88523092e14540ec8e730b6a08ec1e1824788760eb211dc5d70bb2196c32b86510db639fc73a8e791cfa1d04ac741d9892e544c95e8db907860164a01403b8fbe21ac3ee87b103ce125c02681d91cde00ec7399513257a36e41e1803100b2054c04141d9809a125c46284271ce6562c1d685b51cfa0f0c36d85d88077125c3ff8e75009a16d432b85d70baa0f0c36d93d11cf900ae000849700565b4401f80371cda376c3ff91f506fa3992015c1d1092e135426b85870b3616542cc858f1cda39d473e8e730ffe376c10b8e650e8e188cb38936713b2109414b8e790de239bc1648e5f1cfe0acc3298ba68003074424b84d509ae0b2c73482b50002166c2ca85990b1e39b473a8e7d1ce61ffc6ed82171cca1d1c5d3862326ce27642128e790de239bc3298e7e800300043f388190fc61f6426a84d703a20b2c1228e69056a079c24b849d2da200ac01d8e1905c2052c094400189aa135c0e882cb048a39a415a81e7092e08ec3cf87d700024e240ec8e730abe5b4401f80311cda544c6dc400183ce125c00080592da25b4c6dc859b1ce6544c736424584c209947638e5e847739a415a81e7256e09147328e69056a079c2b2823b1cbe0924003c00703a508ee2da8e731cd208ec73c82b509aa135c0e882cb03ce126c24e81bd04be096c14a8297067e386473e93672daa39d43ee884103a6125c02d80591bfe36e4a8992411cda376c20a842e848b39a415a84d509ae074416581e70a4e149424d849d064609dc18e825f1cbe0bb41228247000e5c32920c0410932127405095de9c8747d472182131c5147d610c820b1ce9427e70e81511b7d3da626495828fd707a4018827d02a2557cb6846398b6e54d43f586389a971694b384d49890a12246a546dda3ea491c36e924090ef21dc240847d151521de54284891a9109ee43b827b1ed2419413f909e850b2fec3428be684df09bcb13968284df09bc14243118b3e1ac213dc8771ed209dc13d906a861f0c441875407805a500e0778080a8033fec882821b244d4fbe07e81288d1733b40e08cb4807b00f434553e980665a224cac033132939c63838e70905f1e2c417530d8f164c328afc77f22bd4ed6016953e9bf714fc6fd423d8efe08f29cec77f27390e1ea318386903b0d2440e53ab86ce516a9d3c13d2e594e4e3c0972aa6ff1e1cb2052398d8648e2405c2d1101541ce24e9072873b166c1ce529b83e64a6a9b3c5f525514ba63bc9392a59f1e4caf648978a8a225a933c5492c05478e2749402828f5c4c0a34ccd8a8e33328dac4ed27d1458e3bf9266a2bf119c8da515d8f0a4ba28a1c4ff27dd445627b9614a1771204ad1508f8f165862839c4d728ad41be2769630a0cf1df4b1a505d8a765002822c29f009e049a1cec03f073940b61ae954ca04b077c1654fe5852e0c0c08092749f6b43ec87986d721f13e2e0e08f1321e607c485a4f259e4a06a40d18bf09eab3d545588b4503462fb27aacdfd1e6327d40d38ad69bfb06a46fe4f25956a069450a4f239f1a2822556caad14ae26f44f24aad955a5cbc5c94aada96626f60d481a5140101ee2a2962880a7014c79289bd252a0e0c1be822928fe4b347a28209044e15e42fd819103265424a2c825f1e46031caa18047012a123c1e1807b155a3cc47f2821b1f163d547da4fe5a17641747aac14f259d3cc685a821b1f612ab68188fb922b6458c83980eb02f6282a03dc48f00f62ab488c81e723e52ab69678f3105a6260e8d582bb23cd01ee24780c700f64b3c4c18aad0b2a3cc47aa82bb04363f3a7aacfe1211e41148f1817b01e2104cb1d4f31974e50dc7c68ba0955b3cc487b864d174d260e06381e705a62e9c32c898280f72ab403d81e7204a419c7d291150136038c0bd959080f73f9410d90f080a73c944de929505424a648d4836306824b347a28209008a07142b985fb0c0205640298383044e064caa184d109c24cdc24783ed0bca118c001807b24863d540f681f123e13d568af91590e464572029d41b00a53d363c885e49e4b3c9428d837d29693c9679283631e8b06eca3f92cd1ca2007406c92829e4b3d144de9295001e180c10483630af217ec30092fb087a4a640238f249e8b26f494a80a5000a4a8c30185790c020d8c060804100964bec792cf23044e064a791c36328fe05140c5825f07063c8c7928f45174e3d340f490fb21ea192c87b4f4d9eae3d4c3258f549e8b3cc40f48f4d05763d12798d0ef1e530aec86d4f2582b245048a28f2520de450c81680e7029a192c4fa4f23a6ce079c0f98f311e5e3c8c794937f1e654d9e9b390c1218642cc85f90b926ff192c1588ba6a6cf07b47888f1d1e423c7c159864b174d4bee2ac852f09ae063a97bc54906854bd62b597369543119455052cfa97227cc5a2848116594b360dd800f004602ac94151a98392071c2b5800f04113e4e35f95069f1b068c0d28a9693db)) (q (ReplayFast.packedGroup 6 0x26f4142814b07821c5438687190a5a14a428c876905ba06a40cf8cc31a560d9c16b818f28fe1ab42d5859f0b4a13449698127292e228421e94890cfe0f445ce8bb717621af470643d18f0e202c9bf8ba717422e7c463847d07a134ae5ae880b16bd330e296910f13f932ce887941c8ed306a450942d78a5a14640c7947f09a2527a142c14b07821c54386871902561abc659825905ae1da45d49261050a0b3c8d647698cfe0b7462f91ad1746090c5d942d78e321c5412c870d0d5e0f043828b8b172e2e445c486bd05ae1e1c33e888d240646b43b482ed23d532ce2968cb3033e443c5ad4cb3878232cc38c852d1986067c8878b5e99871e1c27a852d0e0a0ca442e819f221e2d9a659c52d033e443c5b64ca3833e2dba62fc2dd021a1a0c84a47c389a21f0c99b4c11835228521e0c70d07823044629cf2515b530461e0870d0a5a4f4c604cb6f167b2fc4580c1a114291d160ae95ad02b10f06580837b16021d141e04b0196022cf43868b4383322ad259ec70d18d92c060cd8b00966b16842cf92a696031c3457cc1a7145d0f061e0870d1127224c5a44af783362bca4dcc2352755224e0d389f890d71c3438c969c904f08bc9d343c18e1a3c921d1c5690a4a1464a4f92a7003203e41d183c08fd7068c0cb8a2e8fbf2e9c2448a6e8fbb004404847db8566454a3ebcafd034a33423e1c59f0e01175e2eb914a8f3f13fc96947978a8605ac98f88be8eaf069461647458a5a4cc23a0c7190e2a1414399c13d102a56740ae45d9abe2188a2ebc1f7216d175624e96fe8b3304ac9f545659d621cf4156455f8abe3b422b0ce231dba1284765455f9dba1b6c74e443b8e4e3b5a1f0c5f50b4a1cf430f43adac46175a0dac757036904b626b84c902c1045e0b0812c80030eb46dc80011c52149c29284d70992045c7c285ad1c32072c150863b18fa00347328ddb0536060472f831f1cc2057c0a88ac7159a07b40fc82ed1c9a39cc734835d2a9d045e1d68e7d07c20004714804f1cfa36e426984d509924a640e58e6d1cc2168c73986ff07e21b6c0fc811687c339841d68e1909ae13240af83ad1b7205440008e290a4a148c24b84d309aa4a6473684a115f207b4726822d045e094473c845f16862cf43198b34875b39840008e290a4e149426a851509920eb47c28e7d2ac24704ab197690ad216a414c8e730dfe39943aa8e751cbe0c7c36d87271986350c0f782ed1c9a39a4030835d03c90eb670c8e61000238a4022849709aa1324ab09563253216b47398e6d1cfa1bfc25086db196607bc72694cb1cb10b8602388268493163c0f585b50bad001e2dc8006800300047304247879a4fa2015c2830181001e24d84990b3a4fd2000c0070002393429385250a46134c26a84d7045e0944116822b08be37fc7348195063a091c0c38c3b0056311a123c0011c9a08ac1168e691bfe061c0008e4d0936149c003852504560c7424e8e651cd20bb472f825f03be077426b822d032a134c291822f08be39e426a8251048e302462f81f523ea0cb43ad8e7305ca31743c98e7e848f135c0008e4d045a149c11581951bfe08bc73c84d50a4a09440038e65088a39bc0158c1103ea07cc10b8e731b72376c0ecc3e9288500ae0008e4d045e39e41168dff088a39bc26b8527045606543198c0d03ea07cc7398d191b71001e0008e4d0a4a125c24e84d50056001c0ec82a3052a012472f8129045e09441158e791cd239f426a83831cfe59ec3ad889283b3001c0008e4d1c32532c0a794091b72149c26b822d045637fc0c68e690387039c0c389e0800f07646dc81f31bb600dc0158007000239341168dff00ae026c0e181532769070e0d787a90f561f640e189b90ac239f43cb82970546397c07b8e1883b300ac0008e4d0372149c29285230932125c24e84d509ae1454264806103b207d4739822d2a2655340598e6d116e08ac0148e69032a0b1c02182970496386473e84a1048e1f042ce86fd25da1d141f48436848f39b46ed8523092e145473a843d082a34ac6b2834b18a507660008e4d00c206e42938523093212740ec8043005208b405942458db629120eccddb1c32532c0bd9522822f0f34651402b822e38640a781172996000472681d91b72045c70c8007092e2c04a048af71bb607d473995131cda12840158e7c83b3045c70c800709ae132403881f302a2057c57b4117892e04ac26b84c9093a04bc089c04302c1001e130827704fa09fc7328e191cfa020c0038dda81070124acc4007800e00ee3a38d4a8057167cb388747000f086c73a400183a20004003826104ee099412290731cca0bec72f400783ce125c01587dd0f62001c2cd85950b32163c7368e751cfa39cc3ff95131bb636e401b805901da020403e83c302a21ccc70c400780561f743d8800103ce126c24e803b1cda00fc0038ddb02260abc1598e5f037a097c17d8e6503b249046dc8059022e054c07980831cde0f0c8fa842d092507660f3802b007639b401f8dff21d239e41198000822f079ca96411380561f5c344800103ce08cc95b85b71cf1001e015803b1cda00fc3ed87c30fae1e7c344800103ce076410b8e65000e39f41238e5f022e38640a7817b0225045e02182a32b31001e73281171c32092472f82b3000e5d12124c49b093a0bec14a825c822f053c0bd84a1022d091e24d849d05f6) (q (ReplayFast.packedGroup 6 0x1e4436193ff08d647241d1812b1b960a141e0862d0e2a1c64ac287910e2a1c6412c88c50eae090c8459083068e209c576878915dd1d5e3828ba70eae2c347268b0e918b042408888c515d5372e2358aac92871c5438b9293292924762358943123a372c142494388d60a144a181a5034e237a4a1c46b123e0a14084862d08d6583c1b29713037a250a726c7890dbd250e4a18998999f0bcc6674e29ade2444c13291c292e325c457647339eaa2b7ca0e85cd0cfe1e143994e1984f656741374e0d9c1a567413d8aac9c1b09bc5564823a41e208c8dc4dff8f0a1e1c6764dcb834a262a3abc1970ead34ae6958aed15e2202c5714d2ba83a066c8518b0e904f04244a18756903f209c40f4c65801a4e9258fc19712e3066c0cc89f292c31a1480d48c583362cea413c19703362c0a411c2f32311207e57081a518351e7e0d18a288e67540c45f4731a9922662235c285078218b438a87190e0a2c7c23589610f3e1e447278e630a0a19d43998259104e1cc4695881e8e63141439987190e2a0964413879124721c3472786751cc614643828823020a59e40ac838d008e5a7c398899927f11cc6082832f02d6150c121834702f60bd440d88c10e62196484288c51fa20df47e948278a5a4f4c4b7896d27f1208e72786750e0a207e40f899913364fe240fc32f02d6150c121834705ea207c411881b10121f3c460828f0306086c398479f87820a143168b1f08d6258428c852d27a61c5438688270e6625c43cf810518c6150c33f872d118e20246328c2d05a2372a632c199214629a24b8c9710222318c3c2937298c731ac624c1991565209e29693d30a861c6438284e709fe209c4b8868502223bdc253878510b2471c68e8c6b10360d1cb7949719b1656ac630482789fe139c2a18361104e1ddc77b8d8b0cfe1cb4463887b2b8e32ba4b0c52d27a61c144b08afd06c21ccc41384e709fe1ddc77b8d8892c326fc4e093f888d72c7c29693d30c5a0a141e0819b08d625c44b9896127f231c24b0c19b0a5a4f4c382880b09e61e1c5d38ef70e6613fc631446b87820a143168b1f033614b49e987150e1a1c6438287890dbe25846ff86cf06c204f439982c70a0613fcace86af189231942f4846a9bff36e44058dfd834e28b26dcc1a7143925861e08789050a18b458f819b0a5a4f4c19785430e2a1c3438c87911c9e398c28286750e6622fc12c88cb10ea4bbc4b08243068646e24b0c96112c6599c6124d2b820a0564b63969f187b43ec13390ea912311f444891e8963f0a1429693d3163e536a609c19914ad2c7e142819b0a5a4f4c1428b07834e286a57ecd9d174e428c63445d78bae3c9a3ebc00f271d1cb63c2931c8c5b18b414287190a5a34d40cd8c4127a6069458f462d850a1c6457e862d0e5a304cb5587d68e5b0a1438c862d03363342316c2850e5a1c64316819b134118b6142872d0e3218b4396828503362bf439682850e32065c9fc8b1c8e5b0a1457e87190e5a30fcb558967963a25960d18a7a8e5b0f04142833507821e2457e82850a861c6438281a7034a2c1c4b3896515ca393c73186752cce1cb4af18c36960f2bf438c96ab13d12bf614287190a5a2c1c6688afd27a6066c6094afd8e322c1c6688285034a2bf2583c3c1050a1c642968b07187a4f4ca5e4ca7833229ea61ecb07066a150c38c852d0e0a30f433f87850e5a231c43d8ca7163a496c681910f187d329e38c8197163930f638c8d36960f1c643c48c3d160e06945904b07866a150c38c852d0e0a19fc0d284f30e5a066c4638ae510f6443caf98b06987b1e2438a870d0e3214b428c93d31a56232c653885f06c22054ace879f2aa24cec61e4d2b8f120cd42a187050e5a19fcaa84ca7918e21ecaa884f32be624660cd8c2288d719fc3c485370b964bbc8fd90a910de09e4a0942858e3211ac1428acd176a1c6429693d329991dae0d08a0488d714b448c93d308d634ac1e0876b076e329c6dc880b1bb72db40d08a129b73329c4358b5c994f2fbc6538b6890d70684501476b8ece1dac43549198e321c542358259078234ac194828512322b54565824310162b64361879115ae1e248dc8db927fe2b441d184712d5e2b4a6dcc37d239111ae142852d221e11ac56287419be22b52235c3610d9e34ac1e087150e3214a4413813d0e661d043bb8767058e1334273850309fe56740ac807108d636e45f78be3178a4174463915d08c211b422b8bda9b7314dc6dc96af0aba2f9c4378eff26fd36e6230848308e2115c5e0446b86c21ccc27f8503099a209c3b38777078234ac2948bed17ca2f1cb57846108d6115c5ee4d6586c2209e413961c9a9758bc2ae4d2b8a5a0a1456493d3050d1cce38a871906c21cca661c78915ad21e60cf8b5c850b21e414281a911c50a1643c8719050a1ab60d48a04850b052c14287910d864ffc1b28b27074621e435683c10e0a0ca4b1084f510ba1e246fe4879850a1e4436193ff06ca2c9c356814b07821c643828949176a2fb41d1832917c614ec34290e71b92231c3088730874713f4320800b0d861c5429685190aae4a4c43c83a325851ab614283c10e322e2c49789310f222e4c29b9755171a2e543c4844d889a4bba142c28517261c5438683c1050a1c643568bb506522fbc16e96ef04b22e94121834323451ab614283d196d206760ce8a0e850b) (ReplayFast.packedGroup 6 0x26d46cdc3631cf9352eba58c6097b30d745544b3b967651945f1485783323182194c5370e120ca46a54729a8865d7c6cd885717ca25144a387290f164fe45f347299b362f9442b872915a725144a381392d9a0d9c99896ab03262fa42968be72d42133c2818775178618a424194af2a19215e5f28beb0f0652045d18c8911ae215c17595552c422b4c39489f1091225144a3945906c6033406e8e7d17b22f9c9c9943ea9031ca4b108ad327fb251c4a296fc9b3758845694d99a8fe03540c94d958f260d749bf49758a0a53244ba93fc8cd319a417c4d919b221e2c3c18d989b2336543c08d909b27366c3c1877d1b25510ea21975f17663f14394c72916cd4ff61b085050f224ff40ca545b8b4616b437f4f4988be002a129c13d1e92094a707c7931c1d131623884c4a8af05947b84d638f261a6c99b8d62a8875884a21539189c24e42a21d75f15a550fe3199516a85305cca5a831ca6bb07048315163a2c61e243c38d90a2c7364c3c58d969b3736543c48d9a9ac71e4c363935d0d363a7c37d82cb0a025b7c9764bcf9ac65d7c5e74f2b828a0d7c408c6c7059608b40c94729834227c2261c4c30e52440410e8fa68e53086410d8ff68987403c8908217243d0af638386bf026a0d3479588d311aa3bfc40887290e5e593415e43f9847a0fe42619162a837156412d82571d8e19c4b94541383d644e2a01cf91213a085483c53f59eca44240fb9224a7df3ffc91593eb842a46229f4c3332a7934ae10a8f52858334ac8bc82c1041a43d272fce5f235e43ac13f91d09cbf397c87d827324054f96389831ea7bb145c28d80b2a7a30e3c1c8845700154ed605292a30c061d4a971d2e3185a30fc1a48c6e99170cf464547f78be61fda064c01f00220322959c81f25654e9e24b971ea74b004c012812ea4f3044499d92792c2d4e3e0f2806127854e3609b812e97232e44498c93106820a1a9c4cb950f062e4a9c3c019001a04ba9bfc50525ce04f47b592cb155139460528e50a6d7068c55b535b822214f4b5f933aa63b044498e4ae5834a2b929acc0d525054c8e4f182db13ed3b160db945901ba002c76280d4a63b1a0c8da508989fe4aea760d5a9059603f49bd4b9192620d04a6d8b8f83362c1a498c93106822ab20a6cb8f029a053c79b4b8f9e06054c83b4a5b80825cfc8444931868224c41be88ad0ec6010c3c9813928fe064c097805d2a2a1a6437d83e52a8124c61a089312d36296a498c37d068224c4b568b8e926324c4b48898c971f04e40c781650a36064ca3f96cd263a0d041918b8f172652ac6798cef19960354ba78c8914ae33ac46988d5016e14f43e4887b0306041464a94df279e33725c7c13903265b3498e83412d324c8c1578c8911b221d45c880dd1d8228042398b8e9d83069c52984711d812e466028139031e146ca3f974f13e2069c5c85323868204e40c9947f067a4c8c0d3969517114c8e1a0833d0272064ca3f969514954c7619e834117164b0e66881a714994af6022956328921bea95dc5470b5e59d441852b78a8e12ea934d26920ee45ec13a9164a4d349a483d826722dd49a6140826920e949860e7856d2b39496e3639337059504060808178a48b004408092baa0db561cb744c3dad8e30f483652418e1e4d6430150638212418a857c01f00220302528c00f14a1428e2ea90a2851342bc144827f050241b2144d097051243ea906c56b0ada4d6410451fb8b46073a8fac10d20c70b6483151c78b5a4fda8d6d3371551443e73490e78a0a4b9a854c25904ae15e400f8208a1473f9429750998d7a20ba366c6410d9a4f7284ac361274d422e0ae8137276142160248e4ca0e705cc18e4daf8f1236ba80dc77b1205400e41a8a449d8b013cb8e4e6b8e0e39ac7624fc3900626a27acc04f2b3a15b40e64f4789123a32793d1d321fa3c9c13f827d241a4b2c84c4f27a3a643f413291b09daf04ac47d4eb18d861dba0cac6c3032a1dba663c789198d32f67588cbd196e1e0cb5b801b19893ac641a801b2d6e32e43c28cb4867f1c4c19f82049cff151427e92a69207322419789029cfb04e4b5193309cf30b449b54e758222129a737ce75181639bc50c4e75830a39cc0cd8199148139ce5bf89ff1cdf06840d38b589cdb15149f2476588ae116431480cd24d21d92734c2592d1e19bcb3d4e658e320c82730d4a9038d397e13282692255393609593ef0551372e6e58e4d219608547d14e4d8436083c7e14dcba0064434106918c9a570b0410a821b218d0fd692a83f494cf0d645334cb38a0a4d6a2c9c59300720e62586c20d042238d257fc5692ab92bf60f887e095d71a3433947e1805a1f8248ec545264523162a293869123168c2f348278b46179238bc549086d1aa628083ec8c5b002ca48864688d716a40e743c18c46491216bc6a925850a160ca8dcb08d618b414283c105ae1c5c69581a515fa50742a184f9032e0b743c2948118591d5e57f943f09d213bc5a347338f12224238bc46b05ae06546e58285078218b42968cb30e660b6c56f42d78a5a1d5c887870d0e2a0654a528dcb06ca11ac38b871904b20b5c095882b11f51d5e296910f0e1a1c641a1852d06ca11ac1e0862d0e2a09640c8822722da18447aa43a39eb23ce41798f46832b14b41b286c30f2247249ff83a3123a002c4a187c3046a06521d1c365123a)))) (q (q (ReplayFast.packedGroup 6 0x1d8c06e80d927ae010c005950ea857051455494a128fe49d277bc7091ded39ae6a590570a3605bc9eb974f01724ff4569942b19a2332c67783490cfa39aaa15c54302223f5c68e946d1a6d4ff669d8cf31a4251c46d253d7934226644e5946d13154eee1b1945501ba529a9cbc6852727150c40243c186be5c4c2ac83c09cbb13fc72e96a0979f503482e84c1179e23026a5cb4b161e352c58e53918cfe39aa2ccc599017139ae2a18e6aa6ef0b4442953298cea19f499480b895a72b4c68f534982ca060a984c5d11aa918f6010863c978702dc5e14fd5818e15147ea53018a9210f2960c54526514a4e59a85e4a5171c1c55344c58c661312920c1250a8a582a584cb09072a2c2a8aec46d0893172c2244fd789da19f42534c19890e4572429c53d02225c12224c6330cc222644298f670891105e427841693231c2c7eb4407932230621bcd3d1080d0c5618a9240820f0de408352618532498292bc65124ad48e60f8968a9eb30a647ac4593882a164a575c6c115d51f0e27187c2a3d70a6caa351e38f2248e26bac4ff1ae93f067e08258a34b010498451638cce5612272c50309c9021e3bf808687af15a41eb515f8d325bb2102d5f90409426e29991e2a0a705ccb2d4fd786924eea7a4c785272d2296452874e9d8b1694ac94e4d80e2549a4c8c6d513212176277885c9c83426c0bd8ff69b2719d433f932914350a8e3f282a3257d18e622286389b2304e498a48bd8d9e22f21c7c38f07223d224a1c943260136365d38a59157a51b453e4ceb914e33aa6c0d1eb21de09cc8d24d178a0a1a8409197231b0205649bd8d169b17002c2aa8e409a671a846994d75824201ea6a9c31725820c72699d3371a650dbe1b780dd272211626a5d46d16052b4e5698d38823b13f4350811c9a671a840918d812e460ae41d786fa9a2f0ebc37f46ed8dda33ae24b88970a8a1c74b364caf8d8a4b6438e937698cf05bca4f4983930645025f5d27529412fa627e869926912f9e95f85e697cb078c30f4bcf9ece4a1a369c6d300512f0e05e8a968bb7176ca3780849767485c87f81eb22912e8e52b8a6928da29ea5b3c54927ad0dd61ba82c7059609340ee8fd69677066c4f04af39c9a0ab2569d46d19e126de37e928b0e01129ea1584a6936b167497649478d8e04f4b2f82c6928b1a146d14903833631c246bc6cf06f237021bdc37b119a51fc0059358919b0dec45e80dd09c6064a3b9c7730ee2138cb6740c380820a0c06148578c8a002c9494845a5924f2237cd14b0caa45322a8d55315e5152e28086f8815b152c05643f98e1615441fc472981ba49ca05ccb3b0172251c4a2884516ce366c05c8be7167621145b38fc517661ca45e78be510ae2fa4b668be317d6364429a84f308fa1c2c35d813127fa555242bc0b917ca2cec4228b671f8a2ecc3948bcf0a7e1c243c2885717461af45f18ad309e611f45f595550261215e05c8be50e522f3c307853f167621145b38945128e222c5f1908f178502e6baf8b3b1a9602e21e0cdcd1cf902e605c975f1b1102e605c975f1a6502e659d88570e522f3c4f880b92d9a23341e0877f0f064e4c6c548cd890223344818f2b034e345ca368c8919d6235c44f8c66920723340d38d8b136a26dc4818d1728da33ac1a08ec4920726dc4da813906be222c0c98d5322be03746ba48cdad9a0f060d38d8e81731ca45e789f11676215c65791630e522cec5e789f1090202e41e088ad020a23340d38d8c919b05ac2a0832f0c1e23340c143c18eb22f3c4f884810f2a069c6c689b5136e183c48183c11a2e222c2494caf9b26069c2408d8f1b1a5aac30790531b16232444f959b195d458e3bd87831b19364e8b196ab1b26363a8b1d1631b161e146c654ab9b8a4962a54c4f30e65215e4f881a710ad525674f96df25555246aa1848e863714a4295831aa9030d7c6b1546588be518628b943f8a521d42630c28511a120561a085490d363a7c30d96e68e532cec40a8729287d205639488151b1631846c68c911b1e1dfc6c44c61967620543bb8729136a26dc6c587791b1e2114630544386c60e12359c6fb0d821aca978c67f28c120563948be3102a34cc59d8d4b9f8a352a8dbc4750c66445240ac729102a3622630ca7918c1445655392f117c1205639488151a2e2cec5f189b7136a46dca218d8f222a1e44731923906fa4feaa21c70b28da510a88ac7291b1646dcbab8729102a345c5f18b3b136e26d46c68709154e231c43d8365108a318409c93d303265a842739355195d2116394974b17c5205659d813d0e5246dc17588151b163dac6ca834305460a54873837f1551205659d813d0e522f8c8db88151b1e1c2c35d835d108a234c46a8eff10f62a9c6c6838317220d04657911503820b6c6a990fb238249f2422d259047a31846ba80dd0325205659d813d0e522f8c8db82eb06c24c6440a8d8d06860a543848611154e232444f8caf0b9a198c32e84610c5205640ae8071099a139c28186b51aa621146ba4b3b8e522ceaa21cc891722234c6c68eff154d46de3948be31676510ca408d8f1a96362ca328d17065626dc4da82eb06ce5b34a3f8ec519d61abcae78257048646daa40d4651a2e26dc4da82eb28da33ac6a58ec58272415c1b18d9902de047c76293b0a8cb26dc4da96fd1a95510e3948b3b287f2f8c6a59393936e) (q (ReplayFast.packedGroup 6 0x4cec6ce8d57090e03d403c8cb684a70ea4406825314523f145d1425382d215241d4880d016e094c60d8b911316332c09c8fc519a20d241b1947f1fe25d3c52d94bf02b1094e40683a902d202dc1298c6b185a1aeca36937705a230fc05c833d0e2613de27f84eb9d263f547ef425382d215241d4880d1f8a529c9eb86bb04a60e7e7e28d0302d60d8ca3f974f26b602e2129c13926ee0b4405c84ff1aea52bc10fcfdf07063fba0b4c3a9101a05a410f8b4302ce1c1c129819914ae2a5c37094511ed6232c08287cf2c2d094e383816703322acc52b8a97272251441a69279119629a405c87cf262e0414a5d421f87522034129821f18d9094e12981691786031c1d494b3145252cc62a86150c460956598901684a705a45e180c707520954b4b8c1b18d6315433f861504a60d3e16d8c0a84ab05a45e180c70752561460d8c6b18aa30b433f861505a2094e7f68fdf1d8a3fa20b4c3a9101a05a42828253156a0d3c4e389c91f8a4c2c5694253875205a4282880d09d613dc52b86e104a60d0c53d834b179e02e41ae85451cc23c9a129c6e11ed649ac02181050d8e04f4483890502ce1c1c2a1850506aa094c55482cb04aa018445386ed156213642aa8aa7153e230446596cb0f9e11842368183151602d41cf851d07d51b8652b854314d20af43088ab089ef0664275c3a902d214142758905120e28a47e2930b2a8d13ae0b483a9101a13dc275862ba966306a27bc0b70e0e14141e0813d299249ac7b580430c560d5427b82528c573dac08283c10a8630fc634816b263e2a9a27bc96f0d8e1c1c1aa8aa90596095403088a70dda155462d91b718d113ae05b87070a8613dc05c8111272e503446088cb098213ac7b387cf250e1d740c183450c5205949988c2d18964f6c62d84bd18d113de05b8d750a8a150427b83430c5630fc8c38c2c8c57141409c94af115a3e847ef809704ca3f4227bc0b71f8a13dc46487fd18d21844370822089ef1c1c2a1965718d105a61d4880d02d22acc52b8ab5272219fc9c988cb118e217c404933b017213dc1a68a69262e0414520829183820b6c14844f7875205a452b8ab3101a2ad433f93931196217c99d80b909fe241c4828a29261613da0b4c3a9101a05a410f834f833231b210fc9c713923f14b7e8ad282d30ea40cc8169183626344c58fc52dfa39aa0b4c543016e203427b816901721a1408887971fae31ac7e28d3682d302dc27f9047262e04140b4821f18d6270c985421fa72219fc1a287972e264c2c61f4169a62e04141578543016e0bac7e28c6b272219fc9c988c1119623247b387cf0ffa4ba40c18169069e20b408a8c690c2218ac101821e89ef2034ac28c6b185a1aec9bb80b918d630b433f8e7905a24e4c27b88c7189620243f2810505221b860e08c0a8a8313fc2d796752e810fe63689024875327cc0cc83a9165a2c0c57686e107f222845a343f99606203435d83f9017249e4a2b955287f320342a08547096a352c58e816b2a12037459b83f916891b8657683a9165a27cc4068b490e0e514446588511bf62cdcbb096c91a950ea64f98199160627cc57683a90dc22d24450c7931e56531c19e8d4a8dc302dc581880d0e0e228405c8111281a4e5c34284c1167e23043cb8f67163a1d746e38629161e4f6c37048a1901a13f42a288a11a960d7ca1548a18a8a13f438394791b8e527c58786750d7e4e4c4608f670eba18a49dd86e1966e12f45a243a993e602dc581880d168e1aec1d480b90a7a044499d955310c23dc43e89348875327cc5a383a91692152440684b51a962c74a8480dd166e2bec5a2823d0c6611d42e6933c896b0cf4389835928f24b8479e84d10d26527a1d4c80d0d7602dc48f8b031242150c9c8867f068a4e4c46588c710be21ec99d80b90a8a51fc3708b0f1b8e051458e819301aa1e5c1d4957b020a505c27384b48dc30d14a3f8545160619fc48f8921055e39e41688d4b09ce13dc37092e129162ca42e480d5073e2284a445587838208828cccfff23324282a57c5591faa4f84b904b31816e5282597cb31169e18545974b318c22184c5984b418d0a2d045a94417882e1f3295dc0fd297d461e0b589909ff744147fd820d230d2036a9e880ca21f1e4c28292cf0d324aec8878e5ea8df1b1c92953fd838244028ccd0af297d20366798c6f16963f14a378c6f16963f1469d816b027227344e58da5295e02e429e811127fa1a0c99d835f11164c2c430819328fe56a4bad95971ab620343e882370482097493a828f030636842b6820d0b96178c8cc54af969631bc09c89cd139613fc98595870a8e5494a57530b82724c2aac3cc6f169656167e28e6aa9430e0c7fc4141a942527c0a08aa8ab073e140ac556b8332551a675cd7519d5557e53d9259156d55769bb9555833229a2aa9cb0326ee2c3aaa3cba3156d474e16891d32a7f0e048f0553d83322adaa96c2dd23c1549e6348c6b181617348ec85e911ba3b54ace85e50b7e0b0aa91c35f28fe545e0a29758aa1f08b449354c7ae8e166285ec2dd2179119e0a594c687f3119c1fc484b8ca2212aa78c10b0171535e0a58aaca9a30b641678c8e97d705141af86c71ede51fc5f582c6a35f425c04b91ae8ddb125c37654c7817204ac08590a0a9673f14a3754af86c63662a53cda51a6e33bca368d1ca8df22b482b94590782) (ReplayFast.packedGroup 6 0x48ac2288d49244a16247629109008a547c90a8039082a24fc5048f3d0786164c4208215110e55848c485ad044648bc3a7915317aa16d4308860d0ba619dc4334f3d812201745814ec5818e25c67ff821b245511460638fff1eca48ac249845120a203845048415242a0f7c9128e9301c227fa228cf6512e248942288e9383f24782228c451245a25c4912922b0b12124c1e18e93018e3ffc73c88851076164c598d299242925c67b280c71ffe48ac3e88b3107be25c2749c0c712df3ffc4b7922a8f5b1eb403f4d4987d2124a542ca85154311fc6a44a9995422a6273cc6492a6d39ae7ff85a71bf744246b5c20d255646226a5c5a92ac12f3e0728bce8b2f02747b28393078648741f78ca125ca165c31194e70d3648ba650c0ef082220f2624c22d20a1304e1e38398950b2a1423e952e979f0f1c208858d10792e8e2c484152de92cfe0f691e092df086c884409d813a026c4b791889663124c90e80ef08262a1654c848315092ca6209841124564fb490a4b1581762f4a581c0e320a12b4e0788a08924324847ff498b845a454a4b8d215082a03b4504496f844e4142490c0ed1ec9247e0758ab080ef01d403b447988f22a5a03bc077194101e64f98079165122865b58b6d0b962d8242ec20d1ffd0f461e88ad490a30d741c2480d845e454a2b1c5630a5d1f465e88a0f018e02ec7ff47cb8cfa540a29fc53f2c951ef611796ea8d971b2c6cf86131ad51e7e3078d6c87530ea44b847978c2218546b947618ada15e430f462b8d761c1c9a1450fa59a106a25ad48d087210d429183c488cf14f498888611b921f4446381830a1e1ae212acc8b24564ed4b7041678c56095410f839f02ce052c08490a10fae1bd47ff80b7298e54b455944538c263fe212ac62b02ce087c1cf814b0f26114c095825488a7059c1cf821f08a6052c3eb86f50a8e1e4c1c081a307522acc25a846705ba106cacf86ed9fbe43b4106917288cf059c0a587d70dea087c2a3839f096a51fc093804f1856089c0d195092a8d114e3c982558212423416e947684a73f7c876821b23b5087e1cf816704a6087c233814b14ae02dc7ff80c704aa0d3c3f2425594ae052c66e80771eca010422980c0843f059c0a5839f04a6042485087d702561bd47ff80b717862adc10f88972b4a0954884425382ce094ca6b46cb8c2218546b3425382ce094c05c81a30d95094e0b38109073e052c12984fd03460ea47928f55156e150c38386112cae23047b386ed0f2e5b6c3b086bf068a51aca3f81451ede371c55492cb293d1e5e314863327762a7a376c559120a241c27e8497213a188c2a2889700f62f9430f817102e6158c1c0925d15522e8a370c0bd1ff11b4621c84370a562f921cfc39f0c57535c0b3439f8c560cf41cf81672a460ea2315c167073e0d0c0cb81a31b8e28a2277d5f517c90e7e0b3839f067a068caa3439f82ce0e7c05c84ef0c560b3c690940d1a3d1b2e79284f7156d18ae0b3814b073e04ac0848383212d13de383885c873f059c0a5839f07065d1c85e8383067a04248d784eb834650e21cfc39f02ce0ea60cb879e873f0d0c0b981670346052c7aa8f2528d62adc30885430e0e1cbc4608f67097a515454f425384a6059a1a7c7d70de9094e0d1936b043f3c949ca8ab283fb2e441a14169a382071c027815882cf087c609816902ce0ea40fe8d95075205a40b381fd2ad6087a0fed10f017204443c98505067a1c4c75e8ebb2332428405b8bc3274a241c2a494f719164b5cb2986190d1a5b9496c869724a604f49a54167843e304c10f816903fa059c05c854704a5059e0b3935b1891094e40683a902d2087c12981fd069e15041cf8a7b06960d7479383832bfe29021cfc199043d0d3e0b3833d0e260664559935b017213fc1cf84ea83fb0ea4129813d043e059c0b4880d016a02dc5e18ab3120a241c2a4834f2abe2c54469870b06964c142ee82f505ee4cec1ae824103fa02e416385410d961b449318dca869f1aec5e180b7069e02e41cf8852869f0cf42a48541069e0e7e16d8a40869f43b412ac1c11481094e10f8c13043e05a41d4880d2ad61c4c19e825303322acc53486bb2aba0b4427b80b884a702dc5598ba314d20cf41a691d2843f05a41d4821f0f26094c1e0965d183628a405c80b70222466419e8d9484a705a410f879307522034315910f017204441298a29185a02dca368c3f067a4662129c1391f8a1d8caa38e6914b64af405b8fdd1fde09947d7421f8752094c0638bc3073e087c12a8c1b069e31aa12ac35f2e2609544c696fc84ab3dc40b2835f2e262f0c06382551566241c54b930b24f213fc05c4255827a0d7c0c980cd1ee20594b8982552616222c27f86e1017109562b7857b138226ac310861304a90e7e1298bc3018e0e7c60d8c6b0dda30b21cfcbc3018e05a41d4880d1f8a0e7c5c88ccb19a20d241b18ff0873f20341d48fc5294e1aec5e180c7073e02e49bb8d0f1a0605ac93c439f87523f149eb94a702d2151c1cf86ed85a2087a129c3a9101a094c3768ab3120a295c4838a290d764c2c44584ff15162ac405c85cb0a7a4c72376c3a904a605a42a4880d016e5a5c60d8c6b0d761bb41ae8c0b03820b6c8ab80b9262e1504a93838321f51bb619e87130dda02e41a788528ddb13fc1a784ea8dc314f405b811103061f2c3e68dc90f7a))) (q (ReplayFast.packedGroup 6 0x75c2fa81b31a9616a47b2861f0492489405f81f1101902fe07b81d7036616a42fa861f049248946a58f6501ca102ca728fff013a00b4117915300b20e74212921d01de0f3c05f86e901010e76072840b01ee075c0d98d4b1eca16a42fa861f04924894a728fff013a4854b62858d01da20f2124c5b90c1906ce07b87bd2212075c07b80e503663d941ce82492312217411791532212108cb9f9051075a48942da85872d0a35f21d6c5f50b3a16e49b3943b1922116432343998e6e236a0d9d10903ae03940d99153075a4874124918910ba0164018840b086248542cd83c90732210c3d980f301010eb6884839d83ae03942168fff29a6092611480f683af039407b922b0492489408a839d1ffd045608a822f0b2904560eb9109045246242f8840b075a3d9411791530b6a4a6490a863b245e08bc8a9822923125cfc1199051013e35f43f181151076080c21782eb10463d6485043ad83ae4424205822f22a6109c90e83ad23c1109e205842707b7091c90a43ad80b216d491c83cf11062214443868910761ec4a9c966b005e0acc90a90a123720a642d7424981ee09247ff922b073b08a49f5438987ca10e2124d22b2ad244240ebc2292dc106ce11780f781ca102c91681d70492352c7b280f7244a06cc8a981f1061e3ffc04e802d048e54ec90a87e3084a1ed490e80ef017d0c3e2d98f65081610b4218921d242a5b14328858d075a59aa0d9c0f7244a075c1248d4b1eca039420594e525323ffc90a96c5013a163441e80e1189103de0eb82491a963d942d4922d01ca102cab48fff03964a6404e802d009e4854850830f231217cc1ce915300b203dc3f18b3f2a7503de0d98389022a20ec3cd8203085e03dc175922f0f3246e21cec24903ae16a40e5804f2142352c7b295691ffe00b404e80e5081608b497690510786015c07191e1017e05443d687b6861f09240eb85a90396003cab48fff25ca352c7b280e50816089c111940b083641448a985492682038c2f483c323c207b41ed424983ae48b40729109061e48941ce9153089641441139189041a3ffc21684310b0e487490a88410ca20f1c4438248889744241879225073a454c0f581d7245a039420595350fc61ed441d85871ffe027401b844a8b0f163c205842d0862487490a803f18250e76916830f244a44242c781d701ca102c1119189041a3ffc2168431243a485401f83c7073220e4434925718910c3e88481d7245a0394205859d073a454c1879189041a3ffc2168431243a48541e58f6528761ad4b75973f20a211145be43cb8b3600fc0f4805907925a1ca95430f81ca075c884839d22a648b420585fb044e4aa4828830f1ffe027401b80e3017e1edc2c896eb2a690c3e072854903ae089c828922d1d763af421684232546487422d8ead061e1114907818716c90e762ce922d08163aec75e822d0b7e4bb482883c304464624106809f1ffe10b4218921d242a111401f859b073220e43dc839d1eca50ecaa69409027a205a1cec05701d2034a0ebd22d01ca48ac1e581d7231208541078fff2212012cab4863b036e38fc8e09561244a4a642b4858703620e742cac7d122a50e76915922d244a1924030822d281202440f2905104564f6c94e813d23c222249118a86836348541c4922b245a4894324874f245e102c1ce91530362016c2cb439d80c250240f2929d136632c20ebd22b08160e74ab1956104464a6491285870b5a454c90a8227245e0e24828805b0fa206c60d886490b6617bca9581d70fc621fc43286770c2d0e76915910904365b5c7ff41af80b616542f7840b2a561f8c0d792150c72109c326921c835f20ec2db81af071200fc1ce886521d2127c33d866504c24a4491743cba45a48ac072840b1eca1f642e99189042a3ffcab492250b124a6474983ca8ba73d9491585ef01ca102c111915310ce48942c4864903e20f2c31c8fff005a089c82880e10136174a433c22322a6039420595691ffe00b4113905101c2026c05f87b70b222cfca9a47d99eca44243ec892122a518e62138867243a18e48284921a45a07a4915820f2312086c7ff80310b2a089c82890e9014a478413e86f52141219e02693e08fb348ac3ec910887973d941e592148fb3083c11191888fa307bc8f045d3aa6a572405f4597ae7e4142228c05d01210f6e016809b2d1a1ba405f43cbad8a59acb118e7881cb11441e58d4b08a2031c7ff809d22120f6c90e85970ba648941069189044e41440728bcf242a169c9df922d250a111450545d3a21211440638fff0b3a35aa2cbc3cb018e3ffc3e88b29177e120c5e943dba21211441e580c71ffe1f442308493091e0f6c3118597142228241069189044e4aac2d28ed513e23014439889f29d218a4a324597a212031c7ff820d2312089c58143cb88a23d942e980c71ffe1f6490e83cb0b2e2cc23ecc4510ba616a49df848f0c4217e4aa184930786188c57f860d244a031c7ff8f650fb22bf44c547d9818e2482306c72111224b9441381cb25320f0c13086d50d36013c90a922f007a42822e9cf6508a21f4488485d3243a031c7ff809d150a0f0c73592150b3632822e9cf65221211440638fff09260f0c1068dfb231216942ce8227245e4fd4828968d0f561f6494d91e087970f2c90a841107922efa228c0c724563ffc228921d08262b4a228c0c71ffe) (q (ReplayFast.packedGroup 6 0x5240eb80e504aa08cc1718d490df6104e2d6956085c709540a480e504660454225840509260b8c32d84128dd3453c8ee81ed1ec5104e0eb84131e4a3e146d7933724f9196e3bd87890f3d104e0ac8e92880b45347b081ed23b50b8e2c880bd1ae108ce5e78d490fb105262028115253205242a485890ea505263a7840511021a6c2d695612532095408a8413029220d46628783196d052608a874f0b5a5584440844b03960044006829b0d36147c7c28e3b05c605249f28233035d112e7d98fdf03da3bca119c21522da29d20a4c49304660d74118836302b237eca48814907ce148cb0944139082378c37480bd0895101608a8c2b037638ec12a82271bce10142a487532c9e14942948589045253ec11294012742219c3ad84131bf60f7c2de85b388be1242209cda1157a069c5fc4405822a30ac12a82e3844e124c247822907724d4c20294912eba082212ac79b03ae039408a8255253210e43de8d710b66196c59885a32ac64b943ea81cb04521aa4027940309be4d143fa94f11b5d095661582291662164412a8439166250046158d4d05c6089c4628869088a35fc6bb42558f7235c43de80bd08260952441cad31f651e6e3cd8384908335bc6b387811ae51f9e0ac8f548f3704543a78225046630ac59885ad1f0a3d54391d56102b10b8e17187d88dc307e40f8913881e703cc779469f8d864f24119876e8b1314649d64413875e2b4a171d513179d0956581932d04aa07a488184131f4109567b084131de5074e2d686fa8363185437041afa25e45cc0f68f38822b04540d8922b045248b48a980a507c6031c94b804d0082089c2058255221248547b29051048e07a40d792248363045405287c5018e06c4072854919164ed20d8c11507c601040529297179d04560e980c72dc6102c8a9922b2ad2012c31d9299038e48940e592150b12091c08a85691eca1f440d842558e9e152431d82552211039666380e483a7074cab4804b27c21a7c31d874f1cce0b8a173d14d22961c8c8a841d79b52075a171cdfb047e0d940eb41d39082074c02080c10146023478a90570fb239ba0e9c79b13160b8c1188885179e074a171c98b0f362f3c4418233110a074e65e86d51942016415a81d30fce206417182e704c2052c0a8834f1961220e11f8c1306ca5c52420c7ad17465cfc42088830cb6156c48f488397465cfc02080c1018e100cb9d84350a92399c3d68b31110608fc1b285f097471eb44c580f31746290452187890f06291c6488a4897472e8c65f402b808200aa7adc491077e124a79ec22507091ed60f787b49e2b0fa41414cc7ae1e331a77ec3e90129331e6638cba8cb31964ad08bce977f08a41b28dfb16622efc65e4ed58b7e209a753d3470df614042d187d49ae335cc6b3877d1ae1112e753844b03da3eca762c1ef1fed0e263ec8bcf012a0fa41c44eb583522d42749cf051b5d1f1611482250f8939e64fa81a115dd38765a78b450f0e2d326d7cdaf16921dec5a54da99c3a36a46d2877b1b4538763bf878b0f0a369a6fdcdfb1c3939ae84f8e909cb3137c2de89b69c3b487c3259220977f56845df47c5aaea1f1232ad1db0caa47626fdc64f0caa489a6d6c0412ab119666a686591afb440c6b5d14d03ce476a6a6d5b923ad2e8e5818659174532fe2ad8ab0996341e4832820f213932868b991db041e43b2581cb031eb93126624878b0f0a2ad2624d6491565304e073884090ef121c43b4bcf979e5d4c89c4bcf979e07a4b2290ec979f3c540f38f4a977f2df43258ba3a20645340f48f6096fb453c88281e91ec5196e32d92190caa485a32dc6590cb6487a598cb312436192c90c4b318ca61964913488381d621023ecc7d9110647640f39100965343b40f49138960743fc0f491488f6b487c8c182151fed10463da92130f6a104257ed04b03d6408a569cfa103d63fda432c865243d262e78a8f61041e3ce249fc92121ba099c832492184ca09f4840488391061f623d6c7ad243107de0fb91011e2a07e487641f783ee07cc0fa8f5e83ef47640fb8f4a9113039c0758002910f0b6caf24885a2fe43f4107920a910707bc0f590ec90ff038c0768efc8f7b1ed490c87bd1ff110462088ff8901b3f7c10a91da8baf20342eb4869a09a3e0410d902290cf43f4905821b1fe11ee63dc914c8f371e6c8a64865a202083c8c1480d901a07ac0f88f149083413441ed023041e40d2406d1011ebe07a48a547d9a29642dc0fa91388f8b180c3b847bd8822484a3dccfb3043642da3dbd21921fe086c7fa47b5a422104c2078ff28f5b460410790fe8f3742dc107912e8137026c0708ba28dd32fe45fa878117d91ad63c08a0e8d3f55a40e381cb0d3e1bea1a6c349069a310233dc5a30f8919de4fd89f90efa27ca332c67104bd18e63be81a9169d185e0228e588c1b35bc6b387871ae117c655e8abb0efa2ac22f7c4d50a4a1db22e9c365164d039665f80e5196916d6b5b8cb48b672f545e8877d17ad165e2cb8bef17fa1df45fd4597ad6a51ea2cacbf517da1e1c5fb459197f22fb43be8bf68b0f45448a384a120e1112e7798f61082a3d6a213d45d2e062afa077c0ef16a50ef604880950a0a35321cec78117f109265588ab90f022af20ebceb5077a54146d641b395762ac43c38ab881ef3ae475484a11c3903bea3e8b4681cb1df466040bf81ee) (ReplayFast.packedGroup 6 0x53ca5d44ef911e04f418744a7894e1facaa244a78aa22b6a246cfe722ee0834879404d8f960272018c031009912066e2964a8883125c27743db9cae4c3a1e7d47f26b10f2e31493ba8793172caf0437185462d82187c295058d08ae319847517c1074e307853e822b0dc473240d38902184c2a740d18a76129a05fcef11a563cda04ec53b0d71020629d867d09da230a03ec4ed0c55016602b87f6806300c4107820d202901368ce8fcb04364352018d125042a3eaa016c22b0056454c7b28115009a48940f8807d245a00b48288227231200c41878ffe806300ac05f820d221202f494c83da805b07c402c802b2a6a00b43f4921d0f6203a41e7803080fb08d40158f6503e20164828807d243a03a41e780312e861ea203ec02b022a19547ff809d00563d9407081f100b204543af87e10fd20f0cb6287bb084a034c220848c809b00ac7b29153017e04542ce807d044e462411a922d01a24874040802b022a53949f080c72212013420583cb242903460158115044e46242ce80bf0caa02067ff820d2212072c02781d280fb04542ce802b22a63d948288081245a01f490e8b3f088a03a402c802b022a54ec3f487b10f7600c406983c9013e027490a91890f4e3ffa03ec02b167e00b60158115017e19547ff802d01c2027402c953b0fd21ec43dd80d100f9020608a859d254a020493993be810316e42fa864719224d9a018c02b022a501c0408fff00625394884430f861e031a015c22b0055175e54c8ab08b2b40d410690228a971ba442240f38c1a03c4079423ba15e05e2015c23b022a00ac2fa8c9106ca1914320862d046a4d9c30f854b0bae0b8c0d9859501d62eca2ebc1151cc622549d580950bae2b7a2a5c23b19220454311802b2b1e4d9c11a83650c8a19043168491085a152c17185ef0365152e361854a8c5b17d40db85a90c5917c607f82568bbf177c2f8460d9fea03b47ae43d7a85a33d467e878319dd08ee08a802b04760f5c2fa860d0fb218e2306c5a90f7a187a1ebc115005617d42ce85b9254a191c6c393be84770454015900323aa092411a83d7047617be2ca80e311050f5ea72859501d619545d9423b9a9606ba119c77b19e5011e1f280470bce08eca7a83d680573cf401581151a96183408a802b0bde08ca354cf5f03da4762119c6a9022a00ac2d481cb009e056411945df8e2a1e0c2ef46a98c1a00ac08a87bd022a00aca72860d0b5206dc97281cb25321a6c00a804f2a2a02e407b86a90d361e8c346879f099e1b1cb738fc106ae52723cfc69b266e147ca8c943d099a5b04248841d0f3e117a354d2e50d361ee457f88910a021aa426f95188f7b4d5ca6047b98a9250fc38b45ef8b52155c2f793cb279214642968be4836731240d947b59f223fcc2508ffc8f3751a45a3460d8c1a04540158d4b0f361e7e11883848f3708fc1b281af0491183608a94e500550926124860c8e2b2b0c3c485de8df300045868de48d1b1a3445246e98b4a5b7234fd1011fee08348c1465ba1fa45fc1068ff0805700ac31cc38506c639ba015c02b0fb111462288daf0f121e0c0d48ac288a317c431c8eb480572f3c0158115070a114432d8d4c88a308c4228465b8ab63fec3298ab101d60e1411880f11f0119665a581a317e516265aa878b0f022d42124c2490f061e2c560402b822a1f642ce802b0c464aa421685730afa15ec1728845179e5cfc6a6855b0b12177e55b85b595621dec55a402b822a1f642ce8c910b6a2f3cb9f943b071e114422e8d4d0ab6031c2198619005614042ef8659137e26c423a89048cb31a5cb734655885a031a2dad4e70bd20b94883842d077616d4b9f8d4d0ab618342c4c0eb0b111836a338ab28b6b2c0c5be83ed0ca6140c7aa459595fa40ba2c4d02f2046079c82144518b3a50ec6a483e9083a16ca068c19701a1045608a822b84560e12225d5690c761bea215c5a30396003402793712a9d10460fc91da87ff003453543bf814a4a5a1c4c19b14550b9e21580c680c7066c518405f80be018a0a4c04528910456173811502920e247ff922b017e4a6405b80bd148628ec30885892656291a1c4c149022a25ba173c14922a62cfc7b282e702925baa173d5630fa248920e9c17b214106be43f8f8101ce3bca0a4c149022a06bc17383bf03a630aa173c2e705c60522173c14905ce0ffc0a482e7022a0efc61542e7835e045417383892ac619546fd86f904521ed21c4c6590fb10b9e0d78149022a0e24ab095630b5a32441738595036602dc7628fde87131f64ad088ab0bd235341f28411087218320d7c1af0712052417183ff836e1a7c1b28715164e3a9c2d6885685c70d9465e41af85c604540d742e385c60e240a483ff1eaa560c72743ff822a112c1c483ff0b2a02dc0d943ff8e9e3e143f34389871204546158149177e0efe114822523910e265e782e3829232d45c082e30b6a196c52142e3ad9a5aca119cf551b5e3c943bd878926d62fca0a4c14903ae039408a82e3035e074c1194255812211441df41d3aac2558c0e9423384aa04540a480e504660b8c0d781d718561f641c483e90a0a12441ff8e590452089c22f41af8896101432586e9045208540d7465b9eaa069c0cc876318d10b8e0a4859101ca045417185f1016e3ecc7ef81ef03ce3fdcab18fa085c705242c880e5022a112c05b85f08467)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf42026c04d0f2220043b487a70e821e4436193ff017213a46f88aef15d21ec63c486368ed31e9c0cf87688f4f01343c889b90ba51c56a7e8be08c5b18b438a800a8f3f37c43b5d4830ed306a40d289fc8ebf067c0d28b6a8e5f1cbc3a0caf715b51cbe0d28ca28cc3125429d88488c6f14dcb3284711d190be633a867d05f10806082812326e602e207ac20101ea2fec6d181a7157d03d610080f517e213cc4ab8955009a2fdc3c58b3d16de0d9c9e98139032614b4b509315099e140c05c8775179614cc31484830aba21cc44f93628c1f066c57c450d834e2a0207ac04d040203d40cd8af9034e244c286453f834e2aea286c9110a7d0dfe5a18c6c81eb08040268d9f067634e40b589c9138e0c8c55a80b7168631b41b393d3027229e42968193262a1ddc06696a10172133c281853d0eea356431485cb090e198444d88a30f921efc0c193c701e90806026833b04020dfc5dc8bef17ea128e3c49665119621d45098489180a02e40d0931502722db2237c19b1bf90dfe100833b06fe29fc69b437f86fe150c100804d08de066c0d38ab9121a243c516966506ce4f4c09c819311965a8443a850325de2a3a237c7770f1211bc4e789d114f111be0d987890ebd10363c483fc86ff08045598201138627146ce8709009a0664635836727a604e40c98a790a5a5a843bb84cf0a061dd46ab8629090e44521a9cb5f0ed62ed2100c20106760d4c5db8a050c220cec5da84f30f0e14dc19184890aba21bc4268eff0e5e1cac286867d06fe02e21e4c105024639ec05c43538e120804026832306a614dc3c384f3079206841fe894d129e2dac1b393d30272064c98a96a10172140c35c8bc711961214a1343fd8a6e3d1cb3243c989e61e1c29b870914221844b32830f1196231c43a887b25de281c281888f13fe4d5450143538e1208040268bed141e18443c2830f07922da409c8159262a01c41a980b887930134384820117da18443c2830f02b201c41a98be326ca2e941a396f105aa2dfa1a9c785064613b429d86b9118e21ec60c8bc50a06223c5bf935517490c3e08281231caa02e217cd2c101710a56308908e8403183c2a1804d0676080414a94c506ce4f4c09c81930a364ca418781a711f223dc5308a7d2d421af428182a3905e29ca14ac33b064630fc4d189a11a6a0d9c9e98139032618443c2851b0a5a5a8499484cf0a061cac3ba8d29119218a41e442018c1e0134191846f04020a8c14a80b885470c8c27987870a864c5409c81a71456599439988cb144621d415192ef14410a5627987870a9a1c242a184950cfa39ec35c81a7020a230446588c702b2190443a885f10f60fdc2ae84a308c20e4c14a936d14324f4c09c88cd14b6146c0ae84370a06351a14acba7143a11c44668a64840313cc3c3854d0e1205ac2a1875906460abc6c2813d04820a5498a815d0172140c24a867d0d72069c41288c11196206c320887510be0be42ae84a3040207fc2068353105a0ff42389511151914fe1c18a7888df0134307853f0a860d9423780b902464c549bd81390e8231a45148c2d2bce231c464887b113e302c9e785cd189642ec1518c5488df0d94026860f0a7e0c8c23786bd0c6e04149bd8741058a0b54605813907064b523a0c7770f0a1dbc634852d27a518de0b5854306464dcc98881b310c202dc698446f86ca1c242a18323289e2664616899b14d24dcc35c81391b32233408288cb192a34544238c8f08de342a29fc53f0099183e0cd833b194e01340cc81b3033206141b2853f14d20d1c1c191ed05aa39ba29fc3831ac9019e33a867d248202e2026c06718a6019c19d804d15aa2b64566878709e62b5c20cc5372cca232c43a855d0912277a026c067067601343568bb486ff0cec5da8419211e2ec41518bae809b019c026876917dd01361bf8067009a06a429f437186e22d8a29fc7870a6e13e450889fd2cca232c43a855d08e22334505404d96d22fb43088709141e0d9c5f68785129625241e788cd17b611d40268be3024a52641c191f7029e429a026c785064639540a7804d0b9a2dfa1bfc0670e82019c0cf819c861f0e0c31b406786fe51d41bf889306fe019c19d8323061e27d44f994a913d10c3e1bf830f034e2d12187c30f06ff019c05e840b018e0cec1918623034606cc7aa81a51e4a183c53d816b2ade232c7f487cf0a7d019e7aa879f0676019c1bf81b313f227cc4fb89e90a8613ccb3288cb10ea15740cd92ef08e227841edc9eb0e5227ba1bfc30f034e2d22187c1a70f4e18442a1833b163a2d1caf388c90752227c4668b3708ea198c2e689ae80cf06940d181b31e4a1ec41bf86110a860cec1918ab314f6241c48283db2bce02e446382a30a8a21ec54595c514d21b3c1d4947f1ee205149d788d702e2064c187829700ce582c01447b1834a18442a1833b06462acc53d83db2bce02e446388c9054621ec44f8a8b0b96571453495dd2c391ea605287c48f4f1e143c48b468f3f3e344f647798d7a4dda3afc19918e11c56322961c8da31bec37e83e927851906384816b10c5074e3bd81d28c1b183463b463998e231cc3bc8c748c5b0ddc4a142c58cfa14eca0a82c52925183663c877b18e10ec61d886d08bdf184430a8c5685ef1c2c17b45518ce256721edc67d07b511265b88b6508922d82277c6c709dd153e9dd89ee8a7f) (ReplayFast.packedGroup 6 0x149c28d870b053e103c98a80b90a6613a42ac808114de1afc1a481311b9611841c186232dbe0ec46c38aa4813b020479289f9034e2b6a040c33b0792020416287070efa03d41919365081e02e41fe8447176e2dac5fa94ab0139111e3e883fda6ca02e4274877d0a6e0d7cb8983fd129e2fd44458c850c550ff61af971326ca02e4274877d0a6e069c55c890b0c56222c54685d114850f267aa808181ea020420783fd01ea020420782c5079259944608f67088e12046f8874089031df426084f5250e0d2c5624447833610660d281a713c10f2607a8f2b010303d4162808107fa1c1c3be853706464d9419d80b909d21a441e4867d0c56223c55585cd0a06325a1fec33b069b06241a64081858a1c1c3be80f50a6e0c8c0409365017213a420c83fd079219f4315888f155639c42e685030696301a1fec77d09460ff40cd8a2c88334d9405c84e9027a1c1c3be853706be3dc47b781930a5610641e4867d0d72056444788cb2e7e140c43a909b150a157220cd365017213a4251813d06be064c3be81a70c6e03745514081858a1df40408371283a599427988c107fa3d9c92c89e086e31df41b89473034e13cc383877d2cca18dc4608f67234e18a42a7437195b213cc20c4081858a0c8c0d281a906e202e450987070efa55c40404371858a069419184f50e661df429b819f088e11341b8444781ea0b140d481a509ea1df40a2835f032618dc1dac0dd14150b1602682c517f2013416281a715790b1602682c50676174a162c0f5058a0ed4207c50506ba13ba1dac04d02690b16384878901ea14dc0268323026a0ed416283c92cca232c43a92ef111e140c5e6819b18a10ed638487890a6e0d7cb899365017213a4b3283fd119621d497783b50792223c2818a92876b276c4458d5c826b04d456e82f7834e27ea09ac1a50352285a07ac04d01ea04d419d82f70f121df46a042f786760bdc3dd87bf067614dc19183b5173a2d7c308848126050ed619d83b51a2e02e427489190e0e14dc35f819b251623044658f6710ea12f43ae92ef295a30ec3148c3727b630e21dac19b15c90bde19d85d30f720cec17b893712720d8c73e834d8d5a2b3217bc33b26721c1c19d85370d7e062409c8763115a345c08280b909d24a2c46088cb1ece21d442f875d180a52b4252836320ae18a423083930326146c29593d12e7e39f421b899e8313069c0d289e8826b03d42a682eb0e121d7c3be82f7081e2e9c1a686bf1912234c46c88750fa61ef468b80b9092a13a460284610fa22dac0b681350312131c3308447076a0fdc3b28bdc8fa3066c3e7c1a714551ef63de954916d51ef60cd913e881f0bdc3be840f1a2e02e427486c307fa280c0cd8db8881f1b0c20788791595103e0cd950085ef1df429b83230f7a2e9c644834911a623643e493050bba3bfc43a964b0c123d5409c8763115a345c08280b909d2301425284610726103c17b8bd314b610e217bc16b05ee08540c147bd8efa0c8c3de8d17017213a439986c30f9e02e427488ad020a1d8c09c877d0a6e069c94588cb06c6415c43a885f0326146c295855d094a5cfc2308393086e298a3dec77d0d861ef456584f50f9f0ff450147bd8d86069c0d289e68d871df4361475f809a1d7c3c485912d7201343c489d713aa1ef40268789034a16423afc04d0ebe1f2e3e58b710342285a3e5c19b034e28c23afc04d0ebe2fe44ea89d7034a1ef66cd8b508ebf01343af8d17017213a43de81a706fa245448b8e7c8ebf01343af8add09ea1ef61fe8a168ebf01340d381a513f503d607a875f0f791f1648c8b9c8f7f341462047bd8676533a3ddcbbd0336311a3afc0f5009a075c29b83230f761ef43df8ba71912234c3af8eff1cf22014b2582f92ade17bc0cd8bd28f7f13cc384853706461ccc36186372cca23044658f6710ea49648d392ef184e30a431493db18491ef63de8c8911a63bfcb32890317e91ef68208c308f770b143dd8c7503362fe23ddc7bb175a066c61a47bb89e65994463887b26aa39ba162cf8317f903d602681d701ea0cec16287b9a5f22eda162c33b0a6e0c8c16285d30e0e1a4435d84f30c22592c46088cb1ece21d43ae92ef0aba18a423086510c5602e46c893a9163649c458b469194fe2ee22e9cbbd034e2a0a162c33b058a174c60b870709ea14dc19186bf0c22592c46088cb118e3d9c43a887b0eba212c2ae45d3834a2ee2162c33b034a2ef207ac0f50e1201340eb853706460b145d386910ba61aec279873307fa279c51a8a630b9a0be425f45d394da069c5d442c581ea1c2402681d70a6e0c8c2e982c51912234c77f87b90d7202e46c88f54858b2d446608dab0272348c16a9315058a02e22e9c5d30d8732244698eff2cc9174e36184f30ba659940d388c72a3a29223dccbf5034e2ae2361ccf917f903d602681d709ea03d45d386c32cca06944638b75175221ec35d87a785be4cd2361c1a517591a4653881a71759174eb3288c1118e3d9c43d8c8917fa4d545c340f582963d5427a966507fa06944609419142d013602680f51c9e1a4436191e32d561e442e98857129225b40cc89048d87013436180f48ed32c045b7474196d610344fe46c3a3c65aac73186c30f224ffc1b2800b27f61d0449481a111c51d060cd81a711d10136026833b0f4e50c4a42833b265d013602687a70752)) (q (ReplayFast.packedGroup 6 0x19846e488c7034e062482e89f885230a443d1877706d619dcba387b885230d343c687d1034e3d543d187bf0a8e05141b5835f13f61eec4fb87d313d60e9433a819311be23843c68327079e0f6c9ea92d1100e041414847d3828a0d7c0c985391eaa4bbc1ed886c8fa3069c4fd946d13cd1efe3dd81a70f1a0c9c4fc89fb13ee19fc38486bb264622323ddc7a309fa1e341b581a7026a51b45f589e68f73069c09a878113ed1e8e3d181350f063d5233bc1a70ced1e8e05c834d0f1a069c09a946d13ce3cac4fb86bb2646214a3c6c36b15591da65a68b4f162257423b2c79103291d7e198802a81df2d5c07746618a7202e43ab86611ce9172e24185cb28451b7e36f80b88e83146c96e406d8e1a1e349e5875100da1bea398c6a7256e4a6415646c39fde1b6c80c46b9a4464782356c32b00550dae0d3836a8d230cdc015436b86d606944fa436b834e0daa1e8c2cb0cb10dae1e8836b0f121e2c0d2836700361a445a943d1834a0dac29c86910d5a0f444fb86bd13cd1ab61b3801b047222f44fb89e913f227bc27987b08d230d0493b436b834a0daa320c5430c8108ae3bd822a8477028c11d4661893e2d0232cc34129dd18de1a093b08c570d043d140e98f06204a02cc0e900b110aeab1842a84ef09dc49041fd868207f21cfc341073d174e3bd928a8ba31dfc8ae42f98d460be22b2d2f32111154e1a092f68a9f0d0455742ab86820aaa156c34105590aa61a082a8854f0d04153434386820d0a29fc70f15d500ee1a0803a81070d04041453b8682470228fc3412a6113be1a0879c898f0d0428f44c189aa32ba252c7931029128e00f92448903223c84544478682499a14bc2972145110e1a0856486ef0ddc8b1404d809a5012207c04d189d0f2633a8ccc81ab037400580d486d70dac7aa437193ea52e4242847316561ca459c436b86d616241b88dae86d7069c1e4836b13f60dc429c8b1307a10dbe23894b92c4a0dba1edc0cd01ba13144f743d193c627dc4f385cd05aa508c238848307b652e21e4c36b034e0dc44fd89f7028a0d8c0c980cd01ba278c4f785cd0c6611c4262935086e30d043c9869b26ae5204a0883c90d1a4d321b5c36b07a2069c4fc89fb06e227a21e8c36b07a10dbe230847106de27ba1b5c17306d6069c1fec9f913f6279c383928b11823d9c25e945513dd0f4679581a713f227ec4f486c313cd0f2e6a087811a790f261a0869b28c20d640b98713063a414ca4a43ab868259fa015c77700550d061a0804c86771ff43e642f987564ada17ac19b145d0a7e6318bee849b04e44c9417182e22e92040c13d02320934b49407d8272296c37a815880cf3f3410d90d8809b0204033804d067634e2026c08100ce2fc403e8b49053e347c0268da706920dfc4e489c71b360d8c6d1879503ae47b416a8cb8853f0204033807d16922fc44e4837f06ba04f482b829f28b101f6792806781020134033807d067634ea03ec07d0e12013404080671b422fcc17a81d71b4a2a9c10088c710f60be4a10953d139636844e68c6f06c60f3c6c881590116363c7a48d5a85f354f44e58da1139a31bc4458d9102b2356c55b8d8f00e2306217ac067009a020403e8bf3139627346cd82c5aa7a31ba03ec067009a020432c8ab680cf01f4040806703a72fb404ecc6903322ac203ec33b00ce0204162809d00fa52f45da407d8ef60c8c03e8b6917de184492c88d31dfe074c39582f917a101f60b5877b0e0e0c8c94588c110363d9c644807d069649642a982f51a3a1adc120813d07630d74163407d8ef64a2c4608f671912150c6358c2d00fa4d9405c407d8ef60c8c03e85cd18150b163bd833b00ce020404e840f058a2ed461f8d032ae64a2a162cd17017214ec3bd82c516d22e94ab995e6858b1dec94588c11ece32240b8d55518590276033808107a202041d48067810202744e0806702720cec69a8bed1b2236240b88d9d25120d141a4905703262e9c14fc22d026105c64df89c11b35047628d9320813b019c09c80810676364405c811d06c6516482b80dd045a002c098809d0a761dec0b8844311a505c63bd8c891a3a4ea468a4131ae265a9c165411d80ce0cec09c8081078222b43b1811f053e02741b1945914b63d1406e800b1cfa15c42be87310c3e0d246e5409d8ef62ed4681928b1b8a0472033cf55067602040338b1d013a2ed208ec77b0e0e1afc25e96db079634ba04ec33b01022592033c081013a1dec1918611023a2fbc4a4894b141e0d8c09883cf23d21cac0338bd0823b1dec94588c111920d8c7b3889f1912526c0a29509045a0374165811d0d6e068cb6d8633153d02763bd808102e225244a58a0f06c602720b8c77b251623041b18f671912526c0a28810813b0f3c006800f013a04c63bd88c111923d9c44f8c8904562e94b648bda823b1dec4f9822b166d0276af385310a76047405c4081813a020407ac60f0ed10276040804d0762013407a81d7013a02040b88139262a02e409c813106c6064c06e80cd10262f7a098c139034e0d8c0c980cd1026037455240f58102013409882c501ea0ec65ff81a715850b1604081718a7e2fda098c33b0a1a2eea07ac783013a22b408f940f0ec604e498a80b90102415c1b181710326033402e881301ea069c4aa8957005103d604e876302720d8c0c9973f067622b408f8f4520ae) (q (ReplayFast.packedGroup 6 0x103e413840e87ef0024648850d0ace0d0405c84e9092a035429c854d145a28bc100867d065e1ccc45f8a231182232c320887510be0fdc2ae92ef2c5611842388a210726289428183b908ae120433d88ae8acf0024286819b1c9e19d44ba8e6323c632343c8834102d6035429c88ed11d228bc50e93fb065e0d1401691e1104a40b43ed406d86821a6c036438b83363102004c009071611360cd80d514550e2e3c1819b01aa28c2004c19b0f1a113405c800903360354515823d01aa286c088930d143108f606a8a2c8013066c06a8a310a1a113405c84e901aa28b45158009143a322446a887b03ff4d5450c400981aa28ac51680b901aa0cac15788eb11ce09840b58539143200245108503111e04141488c0510da21bc7b387c9047a52ec0ff429188e211f40ffc6df144900262e6870b092a15349778aab0ba23afc148886d0cf21a0430586130c5e206c431856710fa1a1c1c5800903fe19a2226c19b089a1e3606a8a1e889b066c286844d017213a406a8a1b14625034a368a2f1b2a28723b4cc2128da30ca356c0d5034a2782226c0d5298a143428280b909d2035422687931966374c35b87cb0d36113c06a8539033623b450e8a2b094a0d24511847d291d11360cd80b901aa14e43568a2f14561da42268a208ed303540cd84e9065e1ccc36fcd8714451ab60cd84e901aa28bc51287b1145519de0cd80d513c1143606a81a5167511de23b950c891b1f4c0ac444f837a06dc15442a38dde4dd2148d2ef0906173cafe40e9804e0e34a8a812e81ab03a414880d52d565b347e282a307fb0ff43c3878b1a7d0ff66718d42854703a406a96cd0cee0a447e2848d0546113c05c850d11ee26944cb89a709120ff2286c13927a6146cb5596cd06ce39740c9444f82221de46a88ba709122982151c0e905220354b5596cd1f8a04e41518987262a1ee2151c291027203541b381930546069c35642a3891a03a414880d506ce4f4c28d96cd1f8a1b7c227824d0a06143435e85392652069c1518a7c8dbf0a4407486771f8a4ce2246c0e905220354b558fc514fd03a6148813901aa0d9c0c996cd1f8a12340748069064e0d0c01546d3974e1e243c58d24891b0a4409c80d506ce064c2468069034e4f4c28d96ab2d9a1b7c3698779101602e44888e5c8da70a4409c80d506ce064c2468069034e4f4c28d96ab2d9a2afc48686d28dbf0a4409c80d506ce064c2468069034e4f4c28d96ab2d9a19dc47986df14de39742798ef701711b7e148813901aa0d9c0c993d30a365aacb6686771a4a2674369c7091cba1b7a246c29101aa04e498a96ab2d9a1ee433b8fc506f60dae08f804c81d309841b7404da62a05643e980190c6e55842b6825f009903661b183ce81ab069c1b1848d05223f1433b80d506d609243c681390ab251fc0c987f100ba036404585030da5036624682910272064c02e80cd1f8a035433b947f04ae4cc428d836b049203646c680912a82549402280b901ba03a43b4838318791da602e85e90fa2512caa08f731c8112361488fc50cee03541b5824901b2363409c816124fa056427f85e9012e02e452887d106c6516406e822d044e03343b4807d2c0a123479690d121c60bcc78b47d1a9fe57ba074ca5f01d2294a06cca33146e28d4a368a4881ab1f441488139262a02e433b8fc502720d8ca2c80d928fe03543e9c15d0a06024400880450c6d1f461488139262a02e40ac811901ab047ca2c80dd019a035448a890901d223f23dfd52501711eee77d8fef03f2404a3dcc1bd0ae206dc2c086ab05511e363dc88ee86d70a441b5878d122a1e0c484478d915a1d8c021836328b251fc06a436b85220dac33b8fc50f1a366c3dcc91511ee51b4479478d922e23d4a3688f886d71e341b587770682510a3c6c78d052223c44778d9a8f1b0a443b185050cee3f143c687a3aa323a7c34d86c11a9619623c6c29128b20a447e28677115a041409c9315017213a43c6940f0ec6010c06a478d836e160448a88f712221964197867501a11da65418a7d01d229da356cfc500d2293233bc2910cc30d7cb8986058c0a0054b7e460582720d7c0c9947f2e2603522ccc35f032651fc3ca83ab2a1d0a460d2829087970f2c67d878b19ed0f2e3c4878719e90f265d387830f16349a1d2ccd90f06334a1b8c3cb0f061e2c6a2436f83fa1ab21b5ca590f06297a17bc50125d90a461b5829106b20dbc17b83712d9a1d9470e437186e2069c148833d06de00ac1b5833113c90dc633b836e85ef0dbc148835906d61e243c582f72d9a1d945a942f78f060bda1b7c29106b20dac1e496cd0eca0e941b78371174e1da4582436f86d60f2414883a506b21d94b6681a713f227944fb89e706de0ff616895d087b7125c48e43c9826a069c1d283fd16260a441ac817307b60cf4389831d06d6156429c89e513ee279c3bc82d101724e9c30289f50e260dbc2e59425079227aa1fec29106d60f6c19e92cf0f261e34198859887b7069c1d28f55052205cc1fe43a59b8e0a461b5829106ce5b343b283a507b62c8c3c38b2087b70a441b58285074a1ddc1b388d107b50e961a683a506d60a441b383db8eca5b343c681a713f227dc40589e6874b0d341b582910d9e05143c696cd06ce1d941d284970a72069c7aa89f913ee1cb427988cb10ea1574977847113d654cc4f743a58172) (ReplayFast.packedGroup 6 0x3d3a437c3cb100d21ae4168cef059a3472434cfc501e90dfe07a837f17e1219e5cc800919e1218e137809704f51ace359870090c33b9476684a11c49215e15680fd055116660a2859890a74bbc50346d396523d2a19ac6d30669212e4258ad48f132eec5da8789176d140636285012ca921360f38f20908f2264afd47d59b5e2d122c8c7d50b22211c3c18bfe832f065c514484b99862b6a368c5050da121263178028846708cc67648478faa1e242c8484182ba140c50348358a065562417c4e50bd10e7e191839e905b0b6cad7482781ea31b2412c4cd2bb120565a18bf0902731b40048b6e9023510469d480799e220166ff8cee864f0c9c3b5480197522b640998bfc8fef018c19747f5805648923f8c76b064e295a3f5c7dd17dd1b9e35d84f3019a28442e686e7076a131445847e99eaa17343f48a0f15aa2fcc27c808701ba2f6a3f4c5cd019a04d427986bb0dce22c426283b50352037456847e786960d245ae47e1901e29a23eec1a915b11f6e0d48ada8fab2fc45f6877b17e518e669a87851a6d0cd631c8d1c865f1dac1978d39064e33c2197c335065e3342034c06917150c4646e83108fa32b5456b878315b91a1e05c90030fa200243438cb68fa7521c56447d196e62dfc5c18b7b24f62de23cdc5890f351f266e3819c8f7b06845f6478da5fa4e8a3bcc56d04b51dae01581668ed31d042378c628e83376c5f74733996e00245c1472f96d61cb60d08a108d5b2d6c0d08a008d0f320c647877916fd0ea62388489141506761d48df1163e067456a46818f7a50ba33dc67b2aaa2e9233dc19b10d518e636996ba87531dac1d48b688c1f0e745fe8bef0f062fd21cec39d17e61dfc5f6439d8f160e72306c60d17f62fbc3c48bf48c1b5a945f8878517d913c66358cab18dd11de31c860d0f0a1dfc63d42d798fe321c67a85cf19c1092e09184ff0496233c9b882a705ae5582226c3372bad0f5615682ab05325cc2031c063047b03543074063892a0cbc0cd83d500c603540d3823d09e6288c3998a2a847b069c11e43d580120f54036c06d092907fe43a847682bf4b2c93a860b02bd01b60cd84f100da1ddc004844d1a6607fa036c19b09e2035403180090e5e345c1d7806c89e3066c0d384f08a1b2b84571946d15e913c603184f10cf6143406a8a3101aa25f450e467b89e2002435683af827a13f49ec93170d8e125c1ae83f90cf24b2cace86ff0ada0ebc2f384e50a265d02286c0d5143513c600484f101aa069468b8af515c62b9c80d8aee89e3002464c86ac80c7069c03180d50c1e03543c4838883ff0d0c3af81fe83070d843b2406383361e340cd80d5145e143403180090a8a035429c81831456364c50e880b0d7a286c41781230fca28820c1c0090a1a018c2a280d50a724d945158d9314361cb4463887b2b8e2862031c0630306115e00483d5ae4e115a194c0d515c9018e0318183833608f2031c0d500c6066c0c1414189fa05020c1c0d5143e03543568a2f001203540c192bf0cea22fc4608f67191219ea0c1c0d514560cbc0048545180205ac27e80d50a72286ca368a21143a13c49778483262e21bc4388329020a1f2477f935f0c12060c98d80b50cea58e41c986c707aa4f6233dc7e52596287433cc13d17b117762ee92db18f11906577878b15e1182e00c87dc85230d544a34009834e00220ffc3430d220dbc66b4009817200240ff860b0522518c0cd86408cd31524b00464181aa286c5168a3102221a0c93282db14310a4630581ff001202e42dd819b01aa286c5168291145e4cec19a8dc9118e1cac3088a2a8c17066c05c81ff01aa286c0048c81146213a4305940d145e0cf43c98cac8bbb1e043c18c708acf066c2b386410f0e31c2207c19b05eb0bd463d878318e50fde67f8c8107950a4651687870f0228bca318a3083ff0fdc00481ff0492518c0d941ff833602e400483f7052219a428681030682035429c8a2b145a23b45188a1d06b61c64a3186bd145e19f44178a2103fe1774988962b020a0e4c366928f040a022c20795b683ff13a445981fe8cd3143406a933300c50a4606a838907ee00240cd82908c5f047c317815885232a7406a8539145a287450c86bb05aa17342e5942305222882320c78b0f12159ca318c788c5f011402182ac87ef002464080d507ee066c305ca2b0f0628c21fbc0090172066c1a080d507ee28bc34d8a271d3e1e4cb23874128221524ae143f7990203545188a2b09d2035429c85d30c222864465965910ea2884148855c85eb1e243be8c74831351b450e406d8ed231ea004c0d507ee002417a819b18821e2c621400987ee1ddc004806d050a234405c80d503122e9c17a819b183a51c4638418987ee002403682f503361e2c3c480d5183e06242b342f5801201b422b4189864e5d5c015406d87ee002406a806d03120e2c17a80d50f16554217ac0d5191a066c17a418980da062217acc410f123112036c3f7068200ac00480d5065e01b417a819b145a1e2c51542f581aa323417a406d87ee0354036854c8acf297463b454d8f7a1e2ca0e406d87ee0d04015832f00120354036872e892b0354a6243f787ee066c3c643f783360fdc00480b901aa12542a69319145a286c3bc8a1c8a9b02e406a8a2f09d2035477b8a1a892b00241fb845786ca1d92226c0d52aad0fde226819b07ed)))) (q (q (ReplayFast.packedGroup 6 0x284c33087dc819b035c1af814503265c4c06e800b019a5bf47aa40cd81ae0d7c0a2819301ba033406a8661075204645688ac70c6613144234119835227fc16f86e681af0c3c09894cd029a06743d387691cde0c3c11e80d702d20a1c192888681af053498c87cb0e1606743d387690d76370c737830f25e602e4299872f0b9a0d7406b971301021334281843f03ba08bc116811903420d2ca838a06823327f45b084891556112433a8f191091035e299870b0d7613cc9ec888f020a046408f91b50cea113c06b834b13fa1224602886d10e63d9c44f939d234e42ec5b2862916c6361c12a40d78e16523ca83848908fa0ea45038a0901ae49ca187c79f06ba002427f814d25e6151c2a0813d2cba08f4098931702365d6c9498b8f034e5314737876906560e240e085cd220108f63cf814d047a0d040b487a712620e0c147ce6f27661da211ec79f06fa053400484ff262e046c09e83410a8e5974098975b25260d0400485472e9207f40d38e6f0ed20e240e082db0b9a43ca0a6c13100c6053411e8c1115b508f60a6823901e904c654e87c91f8a0a3c389833d047a0d540b487a70ed20a1c73782db038239bc3b48dc3027a38cc718813103422dac24485cd21e243ccad093c3105d04c6877813d13fa061c810822d0262587a147c23d029a28543ed814d10d108f606a819d001208f42a385652cba0cf409e800909fe0d5406a83f9252611bc0d3819b1cde286c51585cd06624ff211ec23d029b053409287770e421b3c630956d0682018c015832d0f110536092877d0eee05341a0869100560cb45448bbc829b0494390814d00c60d0c103802a829b04943be8135024a1df47e287ca8283053478482131e0904963908141047205141af8125017213a4004828f069a3d540c987b1081a0ed2147cdc7028108e61af83c11f8a0d0c1c281070f2905060ce8141024a02e427480090a6e04f4147823912ea1da41b08a11140a18448478709061e21021b0c1a116d610345af428f82820d0409280b90e4200243e5872f051e1e543b483850cfa0d14738428f824a00240a08a9d0e5e18443e5813d017213a436385051eea041406886752cf61bfc2e4926b0a0a1b1c09e838105965bec1168d19045e0f7422e83a91d6e3012068c70701a2300c1968611176d057e33e8685172d050609280b90012067409e8141051e232c42f828702be17b4bb2428f8d5a1a141998c9f06e9081e199832d1715057e3b482871cde1f2c1998206824b057c092828f020e1c842cc428f9b8e057a125d2990c3908ae2a295f482bf057c3cf41838452089c1c7415f82be13fc09e8125092e14dc0c1822b06c24d94367828526f24e6c314872f1bb60ea427987150ab908ae9b2815f024a1c843ca86ad066608ac1a187411ce60b6c8f0422b824a057c1aa87210f2a0e141918769050e1f2c73782078cfe0b6c9be418389fe04f424b81830aae0d849b286cf212a0a143f786452735060e9b2815f024a14dc3b482870f9613cc199867f0e0e1aec25f90671142232c0d0887510a628420afc1250e42018c0af824b030507fe895924f043640620c1c46f034e066c3e58e6f09e657dc50d415f827a092c0a0c285116d04960af835f028a2aa4092818306be0f047b78140830751fc480415f8e4204940c1815f00c60d5427e86c7092e14dc103813d0cf20fe4120819b045631d460e8c0d0666070414786750dfe4b9435086230bde315c722964b09ca232c0ff8c4c851f0ccc9c988c71012574c147422b824a060c0af820703361c840318355027a0fe427e86c7034e1844115967b0dfe4b9435083d5143508ae0d383370cf2090427e8675089a231c4048a1b027a0574082828f038239ba103c1250306057c20c81250306066c0afc1250d8e14dc0ce813d106619d40af8b6b16b62dc45ac89fd0c2257a4b2c88c916c2227c204822b16c9057e092819d10661a3c33a835d0d8e04f416581dd07f2362c33c971309fa081c0af8ceb0aaa1cb435695e911820ea43e581a12d96282a0afd57702bd081e092835d2e26067409e8d8b07f220cc347869d0b0a31f439680c70e42188c1ae86c7027a0b2c0928611075e081c6158dcb045a0e0c82c483386ba067409e83f90d8e0b2c27e86ff0d4210acb3d81250e421ab41ea86110c2a2f4a350c89717cd0f5631183831d290dd68338bf8824b236427e8833028a1a8422786c706ea04941ea48d999320672400c8011771235e09e8ec1058514364ae895f00510ca606a82610652069428648d1a83e23446a847e78fce2eb41a38b7091a71514ba044f589ea542a197cb891f262e52036c06d065d23465d38483173d11ee5ce9099175d11e623d8a85151611e45584279ad1e4bac12c4277aa3609dc13c826320c1233e9c48b9a918b2dc45b4878316d5230e5b5878b16d122fe12488bf0c1d19063208aec87930f2468e48bf833213c62ee84f09023204469b48bd92b600244e647f18fe2002450048b39412035454b4327864e33b2457ca0301aa29a2455cacb01aa2c3a452cd2101aa2eb244ad2eb0cb1224e5a580d515b9222e50980d515651fc650787f114f51e9e7078d9489f313e43d348838e7a196243fcab71462035450b47bd83321ef243bca1103362ac223dcaa110ee355423d8d6680ef052c03b966290fb451479981f3218521e689e91f103e2) (ReplayFast.packedGroup 6 0x2e46c8802302b724bc06c414d8046023c35d86d501d23f142998027029a056c5d785cb05aa2dda0adc6bb0e160d24a8383d50912281a0a6c00b0046030e4a680d88047023c3ac86d501d204e47e28185019a06c406180b90a66056c0a6868300462e9a0adcb8917162e343858349065d030e27f81212a4a35d40ad85470c4611e40618493008a1e544bc414d89e614cc3418aab08f62e7c16892fe811f1b540748139019a023c0a6945f114a2fe45e681b117360b442e585310a661efa0d8c00d02723f1408f848c829b1b5409c8fc5019a5b341b5813927a6146ca9280b906ce064c7e296cd0686004436a80e9019a095c03486af11a204140b4826c81d31834b66860e811f002c06680e9011e1b5409c8fc52d9a0d9c9e98343032651fc28d806904ae053427f854100160934add8862829b04bc35781c704d903a600586d51b2203a4b6683670f720f3a074c00b011f256406c407397522ee46448bfc804f002c066801d9266036200bc01d25e602e429987810d7a005c0828c15264e216416a8f6716b232247e28b76802f002c00e92f3055e02e429983410f02056428f807301d2009c047814d002e0dd2074c6bd055e011404586371f8a03a20a6c00b0d7a00a409d928f25c203a65ac8b6113fa0b542429424811f18dc0e5856d0d4a1032039c2af0032040c09b848c804f1c3c389863704be072c35282aa803b00743c084f316b63f145c58c8911aa21ec9b694de803b0074011c78109e64f7c4588f67191222ec43a80b9180a008c7e28a0509122eda00ec547004e04e4a92801c804f002c3c084f327be22c47b38c8905a21af44948b5f0e26009c28485350eba2d8c3148d7516d612f45b283db01b6229a013c781284a008e5b5848913f90076005878109e64f7c4588f6719123f1400ac93701b1002e005855501d2086c0a68547070e00544a580cd1c0224ac47281a9123613fc8c84015811e066c10d814d0a8e0e340d897410cea4bcc047853901aa03341c38073052a03a400a8027004600744bd896312e6143435d82d1155650944b48461072d06c61e9808f811e40fa0c1c33102cd023e10d814d0a8e0e1c14a839f00160054011801d1af6268c06089070656060c0b3845301ba4bcc04781ae829b06c40a682950af615bc31294ed1392252c4d583370c2a02f4a5090168363005401180c10399053600a8027004600740a6895701aa066c4bb414d829a01cc2798295036224d46fb81cd1282253ca56887110f64d5449641cd843615ec2b781cc8363005401180c1043615ec2b781b1039b151422441b181aa0cdc0a680150af615bc3128391039a0d040cd81b112d50e4606a83370a6e01cc279829508320d040cd903d12d6257c35e82d10dc501ce0748072852b03a40398295043615ec2bf85830aee15bc49289c113a61e042a3838713ad0a5614a878707f50a56074857b0afe160c2bb856f124a274210dc21b129615ec2b783910c3e119c10d801500461174060853701d2002c1c684390916254c4a782951279117622e857b0ade0e4430f8023002a031423389ad097e0e0c24c44bf8afe03a42b783910d5600549278989068212660e5841888cf086c1c8895684370e440748009138a272410d83fb8f0a270210dc3910012272419b80e9138a18c405c857f0ade1aac00a802707f60d04097898d039a4cec0888dc920d6119c463821b0e550fee1c8800913920cdc07489c50c6215fc2b786ab0af6270430f922887230fec1c884be87f70e441fd44538e52002a1c8c4c508ba03a4005838d002a0e4424c80230aee15bc05c88bd0182141c06a839f120e02dc0c18ead0e2e268c245832b1c12178c7fb4183816e03542bd856f1356060c4d1832b138218842294507802a008c06080e912a6252c066893511ca141c602886d10e23d9c43d8c8920de24e45c881838e260d640b981830639141e1c6839108c211fc38b8940898b5b341fd96cd097f002481f446f86b241ca22ec56f0aee160c2bf857b124a27042bd857f0b0615dc2b789250012253a226c359293903a622e857b0ade03a425f861f002a009c1c695150252002c310849907223ab43c980dd06c615fca84819304be134427195190ade00540e6857b0afe160c2bb844d08de2ab225fc00b01ba005401180c10af615fc01385830aee15bc0e5841906820e0c0939385089a2ab412e846f924a30f222ec0e90339113649189c10352242a074c44d1b86141400585551b9a00549e08fc5115a1e8c074444d889a255c4e481a7122511362268df71b8615ec2b7861f066e03547e2890713820d0c05b86111ff111366fb857b0ade187c22683431c02141a226ce3f0831112630f964e8833060c615440d84be0aaa204c2dd0cfe22321eac4f31c8d0f061b483f91e0d0ebe09e909513ba0b2a1d3c1e722950e3e03192f300110e26b7183892252084c86c4389841608648cf437586ae08121b0d04320961b6c82743558a8e1a8c59a83a70b610c3e09e83f8806b39347b692b50069095606a8166847b3774ab34131aaca392a066c0cd029a4c6409887a70c1e03540cd85dc83bb084c80f41358ed21e043e54131829a4c64066819d01aa3cac09a87810fba222a08cc1910339035e7cd8fbf03ea3f1a066c0d701aa053498c80cd12b60d7cb89818510fe06a4b7e8adc819b035c06a80cd1e56)) (q (ReplayFast.packedGroup 6 0x18240b583290486058c4498cbb021207048308e2d07ea3e72194c0bd064622ac64781090382585c19d822082c70c8c0b1880f10422bec16ec7fd2b0d0aeeb668b9106822ed45f980e916fe3cac0e08259174a090c1a4837d21bd059eb668b9106820c8c0b38bb515aa2fcc0998ba52a123cac5f782dd0fd22dfa135c341298209aa14ad2e50df509b62ab84db0dfa183a135c26d04d60d042e29453019a09643118b910e8e1d2c1c18e5f052a005447d8a512eae5af430786e92cf6188426a84db03c50a565c883411dad09b6311874b0e8e1cec1c182bb228612cc2fd84b7020a09b40c28345092e09ac1a085c528a6033412c823317220ca45db8ba704860d1c1be916921be083414a432987062e4472f80cd08fa1e0c1c18b911cbe5d5c5de8b9107060df4bab8bad0fce183c12186d123750aee13681850c461d2c3a3834506821714a2980cd04b22e441c18e5f2e8e1532136c6230e961d1c1a2826b06821714a2980cd04b22e441c1826d16d6005472f974701d109b6311874b0e8e0d1413583410b8a514c066825904662e4439d838308fa0aec2d386210bf2397c3c58329002a09b2194c8c517d22db215dc6230e961d1c1a2826b06821714a2980cd04b208cc29a8b9107065d04418951509f60aec0748e5e85772d745628b6d11420b3c35e88c3284509b61a0855901d24e9c27e8c6684d70334119862317221d1c3a585c50c1202f400480d504d62e9c23e819b184605ac0d28ae3096e5d040828393082e585a135c19b0c4617143a380cd00120df400d8b9104d6041408484b725be1624194426b8c4617143a382330682514c06682590e9600241a2826d06fa006c23e80d5017a2e4430482bb02d60694135961715ea1f34ba0884f2b810aee31185c50e8e08cc1a09453019a09643a58009068a09b41be801b01aa2e441c18c470f06397a14acfd31d0a0fd4841426d81aa2e4447d8105071603540b596170f8e206c0cd8163192231d2119c6230b8a514c1a0823305760abc12c82952eae0df45c887470e960e0c1978009068a397c3c1826c868b11acb06432f9a5a35b41cf8243101e20743bf8349165a194c3278d69237646f4b3d8d4927850aee311975704661d1c1c18aff05760cbc6878d6d073e1dfc6b492e70dd21bec99b84c90996133440b432f819a03540cd8c268577359c0668ba6852b359c06a819b18ad09b606a819b18b109ae3c1946c8467188c2e2945306822f4c5e88bb1019a09645c88bd1019a2e84121838306fa5d5c5eb87830692470a0e6d739016e2c520dec1cd037a08cc23484731acd08ce2eb81cda86e07342388475152d0736a1b8a950912357a0decd77153211fc6b0416580160d04009837d197a1bec37487472b1e52c4072415b899e137c1f8842507e5051e8be9201042a3fba012c0432c21008613b893e8027056c1c1815b039a0cf45c881bb036e06f400980cd0466397c3a3837d1c52008487591cb22e100860dd81b70372333ca6e89968027056c0e68b91001616042be8025002600842b8837d028e26640b2898084670334119815b039a0cf45c8837d02ca25fc5c8837d02ca5d5c121826b06922612135c37d037606dc0de90df22d2156c107820d237646fc32a8fd2839b056c0e6800b0afa00941be8013004215c42c08147133208ce47981a7126507362b8857d0c3e056c1be81cc8437473c1589200839b06ec0db81cd0c7a0b020e6c63d037606dc0de8fd90562372a0b2c1b7037206f40e082cd21de3ca485a415bad5a07340dd81bd04660c5c135857d036e15c410d815b02ca4374107861f22d909ae1998325134d07360e68233ad5a0e04119863d037606dc0de94f3037606dc131826b218e08447cf4233836e06f4015910923720994a9f41cd837606f418b96ad039a086c19889368437086c0dd81bd062e06dc0dc897f038243f485b82bb2e26265a10dc1bb037a0c5c0db90dd038225fa0e6d6ad037606dc0de832502b6059486e820f22da00ac411873d04dd05960ad96ad064a06ec0de8317036e0bcc793415bad5a0c940dd81b7037a459c864826522e5053667f823319e10346a6a8cec811f1464a4640698056483a013c21721a1008e1958cd0803b196431596a90395005e3968b6b002a2b5c0d48a10802b03347e2801d01d2005c00a8bb7174e2fd45ca880b01862fdcb668bf8802b00747e280271772005400585031f8a24dc0114027802e007407480cd004e01a40478b9b172e3224279966f11a9023e00580cd003a005c013806901d204e47e280c317fa256400a82d10a0605741268169012e0d14047406982723f14b6683670686064ca3f806904ae0c9412191b123460ad41169134811f2e6c5c396f12d01009e00e80cd175200540058503019a24cc011c3630499005e06680171266008a00bc00b019a06c400e80d91b2206144a887b9089e5b3433a801712b1008e00580cd0362036200ec00b1f8a033428288ad0ec65aac082801d1a2e1e8c05c859109d2366c4ac844f12aa19d4068401d801622b43b18043019a008c00e800b1f8a009c005808f0f061d8c456804302b6030e0e6816520ad023e00596ab12b2366a013c9371b35008e005894d1b35005600580230186008c04786d501d23f140a6802700161aec16880150b9624ec06c40158016142c00a81cd864a26420a6c00b029a) (q (ReplayFast.packedGroup 6 0x59c3cd80cd1632184c79842f58542086a0e7c14f02a63ba2056c21b0542073c01c821b01760bd4056877706820a5c29d92e50c4e056478486fb18c21e6a056c2f5007202ec05682fb052d02b619e82f5039e1ddc01c8341043616bc05d82970a764b94182830302b23c2437d82091096155c63093a32aea144476384cf0c8212e405c8009015a25845a442f5aed2086a14bc29705d246ac13a91fe85d30a5c14082672399073e01c821b01760e0c0e7920105d2493c7c28799215a099c8e742e9850209a48569261239d073e900833d039e42b41408267249e473c1498fe523d63dc47b5819c839f0cf41a083231f0a073c8fd924f0ada492c37d82690db6473c9298667019a087c5f74297a156421c134909284fb57344a2403984fa00e2042c34110dd00e6063834117220344673821b01762e441a085af070614ec97292012476492c80b8f770072163407681f902a60f3404287ab0f5e20ec40c839b05d2127c36a86db0d5e493a10dc0c704350a361a0819484370e0c06483411722034467380bb043641fc13ec1fd172205341a083f71902201a10dc38306fa03241a08b9101a2339c05d827d246a405c14681fd0602033410d8b89017a3322146c34119ca02f45c9427d87060df45c88341029a0a34678827d10090a361e5827d84522c9a0a6c3410299090698b86ae839b2e9c30986111a210326064833d06fa07341208cbd19020392120c241039a032419e827d0d960a343ac8c810ace1832146c40f0b2109f60e08241039a0e0c064833d017643d4166827d0b22103c146427d867a0d04630827c851b0cf405d8591018e2f0c7d44241839a0e0c1be80c9067a02ec28888030b22039406a81c10d961f5416c90f4839b002c1c1837d01920cf405d83410026031c14681cd1b8e51e406c8297048230f20e6c0bb0192031c1c1833d1cde07047d79129039a1b2c30880f4852f4b84bb084d109c2123c012428d892611e44bc427d99020cd2120c00b0682004c12d90910ada15e433782890f1a075c2ef85912cf6068c104cdaf1ea907fe0ac88d703be4692064c0c7068203240ff90a906ba08240e080cd252a02ec1a0822704525244652868b01a62902104c1ff252a02ec120827d044e08a4104427d8f260d0a120c38301920d040ff90a904823ebc889822721f6542481580e3030e39bc16d8a2c84830d0400981ff019242a4906862d055e4a5412080bb05ba075c19d8315073a09f47b7854701720a3416d8e6e84fb1d3414b92cb1bae05ec70a41ff819202ec1be838305820bd40ff963704fa0b6c16682f70676041c6b2941c867702ec066860f1ad2367405e86131f510bde1a094a3079109f605d83832c6e0df465e41ff85820df41c18341038209fc13e81ff067649d4a3f8e6e83ff4b2c65e81fe85eb02ec160837d070603241a082f5038209fc13e834525960bda1a2c37d06820cec93a968f28fe0d0c3d38ade867741ec1068f9485eb0b041c1837d068258dc19d82f5068604140a7801b25be02e408887d11ed639a219dc2c10cea0a0417b83298652417a17bc6fb012e567492d92e70ada0bda197c33b21ad0bd617a832925960cea194d069042a3e2217ad05f2596435a064c0bb0192031c7ec82c104ca099c13482f5068602ec160837d1b960ac41a0832905e60cbc34c833ba24e08547d6432f81760d041978a751f510cbe10a8f8902561e9c5d386131a010ca6005801b1b96004c8698f9b20be435c3818699219a04ac20a87a71cfa3404613834b1a250bd605d80c9018e0e0c7ec82c104ca58dc1be8dcb05620b7417983431f3602ec1c1963706fa006c30780b704910b764c782bb0036033440842bb87fa18e469c4271857609c413e90e5041e459215dd06d041e41dc1329074836706cc75885de84d70bd40cf8e76819303241358739068509ae05d826b0452089c1c181c106fa4a543b880c72a8652440de89792e2a26bc136d4591cdd09ae94a80bb0706089c11480c7041108ceacc8e311c26099c7164209aa8652440de911f1f4a446488d864b0399058e7198e2f04ce3852064c00b252a02ec1a0801306860e0c0b185470e9a180c00780ab01b208a4064416391f60d04528812b01760d0c1c186030e9a146c82b82090c024a5411380c9aa8652440de8e6f0382438488e826921e102ee13582330c462e443a383830b8a182419181632eae02ec873832906fa032472f88fb0c1e204408280bd02d6585c65e82dd0f9903261be862302c602ec19487470706439ca2985c52eae08cc5c8834104ba567406484b7051202e43078111017a32f40e08f8881770d042e2945304b2188c0b1975704d608cc5c887470e961cec1c183291cbe23ec1be826d065e0aec05d432f8016188c3a3816306821714a29825906520df45c888fb2eae09ac57f80131cfa093427f850302ae4e1cade868703ca21ac7c540bba5c60cbc05d80bd141d0cbe7e98fe104ca3e8a136c4cb0ab209b497180bd018e37a2194c34108d65c74a1a42bb81060fd20b3cad50f360e7a0b1c19d0c46514c2e2826b02ce0d04a6082bb065209640b14329ad9a3cac145c79b034609220b1c2330c46514c2e2826b0682530415d80bd172218241918163163a326c08494d1038208843fd880909d60a2a0b1c2330c46514c2e2826b0682530415d80bd2d9a15645c8874b0e76) (ReplayFast.packedGroup 6 0x1bfa092c1f31e7d044e0898fed04e63f3a089c26504fe3f6a087c0b900122342042c34129821d841a0810f2ca20df41c180850646044c72f8289020a494c0668c61017204ac10f8bf3128e2fb45f8885b17dd044e3b08341021e59441c180850072102c0898433085a10c4092912b240648f49238131007e49342ce814a807f166c01f81f5078e4fc4b69414b86861d841a0810f2ca202141c192031dca3b9c1be923701a2187c5f285f5060649448e88651056249343e082c3298504c63b08341021e59440428383024a480c7728ee706fa48dc01c84330dd22f941a1830323a246b415894c2824b00e421184330682043c3b0965106fa0e0c0428131024a1ba499b87a502960d0c5c982c502ea1f4ca5f8f74829709f437482ff17c9044e1a0810f0ec2594404281130bf64aa41c186fb06320df411381910682052c91b901920b6061c0718a1a82970df41c1812582620d0405c815f10cd044e1a0810f0ec259441be8383010a044c0928131068602e4433815f266e497c1434125a256083480c4113810a0e0c3b08341021e59441be8fcd21b2468401b8113026204940a5812a82630d041918009043e573c0ca8cee824b0d041be83431592200c1434113810a1d841a0810f2ca20e0c8d08fcd22fa00e4205907d02f6053c089937b2cf604948c78425232a03c42dd4125ac5a10ba089c3411591043e1c18085251a1d8401c8341092e151408981252b021f94087861f0f4a16bc2fd813108420534969832109c626da190c039258a3f947ba8383187a0d04556414d868216bc1c184ff09520a245564125822600e42a2837d070602142358125029a134427f82f7831e06720a6d5f50882187c2fd8130824b002c08980390a8a0df41a080130a5614b418c80fb06860b140bb8125086e067446984ff024200a4ac7800b0682004c632808902765a847ad4125801603ec29585450026109425884ab00a21764a4f80290bea04ec0b096a100c208fa089c76100720d04218810f00924f841f18112821f151408794a50975044e01c8431084610b42a28383251a044c2fa958f254e1334267834308b255b43234113868200e421885450ec2044ca5284bb11a60d3a089c00b007210b422d84310a8a125c1be8383010a0d0400986e909fa39fc6e887a5292e4a0c1a181130a423b8c7648ecf1c220c840c384452d8631740928c5a822715141e2408580721d841a081132ca215143bb80850dd2187c2fc82f7068616442fb837d029a0b16a4592fb0316497a0a6c5df0332069c1628c690ef631b2089c777010a1ba430f85f90bee0bdc0a6803906821bec13e811306760cd2089c777010a1ba430f85fb0bee0bdc0a6928d0ec20d041a2811328de0b8a1a2c3410eee021437486fb05ee4b942c89337029a3dd4072935d04110cd619a92e511f50cd63bb80850dd2187c2fd85f705ee0534946811306850bfe7b484d50df9044e23593370df600e41a082e3099e0cd417f817502250cee1a085530baa158a19ac37d0641044e08980510d4204ba171c7f32cf604aa13ec4cb09b61bf20b2c16522f609948b7416584fe09cc8b24085810a05940e082e303ad05961a281d706821d840428777067609f42fd92a902c909f61a281d706821d84a5280850eee0d0cab695750cce1c641ad860d099e138c2fa861f0b4e044c92984b901720024088827d20d5044e1a0832111f6146c0ba92a7025e044c095416586ee05941668334868b002c0eb83410eee4a3400985a90c3e4b242fa83650ee10cee0eb83410ec25294042877721f20cec1be834521ee146c29683190bea1dbc863861f099e138c1a595f524be02e4203860d033609f21a2c1d706821d84a52877706760df487b93671f6a08a4863834b0a220d121a5d0ef03ae1ddc1a082bb05e6436c1bb94a2868b0d04ab686671cca5074929937a8677002c3148623251a0d04009838306fa43ec877875b06761ba42a585df068a193c32990f321e2179c21683e91f3e03b478943458016177c1a080131b4206842288d9b18e90cee87d8629251a1d841a082e5010a52940eb90f31f6a0ddc937864f174e09649cc8d3c862b21f418a81ed10990c567ab81e921f50bee195832d18a50bde005928d0c3e15f42fa884485eb0e041be802b02ce0894b8c414787020df40a3421b83e63d020d4d0d5042e3f2a0a3c14702cf059c105885c82cf44241088fae817702ec8848faf043a44a205dc971043202ea0a3c38106fa3f3486c82172e3102ee10b9016815b446410b900a807302b410d8341017646a419e86cb0072052c0d48f550c263c8a01cc21b0176088c17a838306824b9437d853b06fa02b401c8167067a0c0418386cb165e0b0c99893c3028e073205dc2f507060d0410d92e50df614ec1be80ad00720bdc19e86cb019a073405d8b2f1f8a4f0c0a3c0f50ed255b42f792f10f2d02ee17b833d015a1b2c06681cd05ea0e0c1a0821b25ca1bec29d80390176052c0d282cf0c1a55f4963814685ef0bd41c1834104364b9437d837d007216bc0b3814b06865d5c17b82fb208a51fc0ce42fba56e317c05c42f7815a00e417b8d690c26367217bc14b019a0694307880082cf002c17a83830682086c97286fb0a760df401c85af00260d0cbab81670aca05647038a51270e02e40278493005211e4a3f87690d061b720b3c0ad0072))))) (q (q (q (ReplayFast.packedGroup 6 0x17c412b8097003200443a2819c81ff03fc33685750222057c1be805307060cf45c88341019a05ac46b937f04460594172829f1cde070416d8fb482d7014c0ce40ff86fa014c19e834104ba567412c801101fe067446b8159106a05720b2c2c11cde067416d937f0ed104460af9757067a0d040e481c72c1204420afc05302be0124020816382b206720afc053067a08ec1ff90af018e154c1a0879d2eae004c1c18b911ca200a4053815f04ae058c0b2816b025e09c411980e882d70e0c5c8834101925d1a0b2c8bf051d058e1a0873b0e8e10c47b488fb106252fa0afc341002642bc1ff8029014e014c19e823b018e154c1be815f0e761d1c2188f69106204bc0ff819c82bf0d0485783ff067a3944063855306fa014c1c1819d0f3a004c0ff88d7297e077c11784ff06aa0f1c3a686070d260e4a074c8fb02c61ce4297407d935e1122029c15f2d9a0e0c19e8b9100a60d0400980d90092003c00683630f3a08b403e842f187a54240c980e92a9e13449e6405382be0d0400980d90092003c1b1947f067a014c3ce96cd07062e4403e842f11f6249c61e8f550e8e03a434c80b902ca192c87282e881d30a2c074416584e230f44d481ad23ea224c455881d0fa1014e1a08013000a029406c85730dea003411b805282bf0cf41a08165044e057c111805282cb5b3419e834106fa10bc0888b9103561d1c0b58165218a435c13490c682d70cf41a0837d085e5b340888b9103561d1c194815f04ca0b74197834106fa10bc00980d9045a010c0b590b303da3c42197c20d02250b767e7820d21b5099619e834106fa10bc1c196cd02222e440d587471cbe0ca41328d8105e61d1c1a0801307060cf401c834b0c32186c20382e284cb0cf41a0837d085e0e0cb668111172206ac3a38e5f04ca09a488882f3056206b41a08013067a0ff416e41abad9a0cf41a0837d085e04445c88fd905820994134832f067a0d041be842f2d9a04447ec8dcb05820ac45c8832902be51fc00981ab05e60d34095812f07fa09340b5959705b6341a1a6c37d0682004c19e84ad049a06b61a6844683570d041be947f250210bc7ec82c104ca06140098f9b219a434c228849f095a20dc126883f024e11540218f0f01da054c0d580d5035911461be947f068204bc021816b045a0dd2194c8fb0e8e3f64160827104ce0ca2088c383067a2e441a09299054246a4a6092e5238258140b492b70df649a414b80b9042a2ccc088810d15aa2b745638ad90f021eea11bc2372a120792224ca4101aa27fa223c9671769057e009837d28fe06441e481930a3614ac02884d10272057c3a38445887a00e20b5c4452c0a05ac5bb8b7f170e033404b8b7504860d241be822721be3f4c106916882d7010c19180d5193629040b580b7135e04843b180b926b61cca222d0af00921bd49f0812701465bda220c3ff0dea5cfc9c180a302aa0632217d47f2a2e095a174d08721260ba413282a120d110865c8874e883300ac91540ef81de3f221e0c3371a71002e00583c0882f002c33440d980160362207c00b2ba90936005824c879f002c1e7440d80161302204c00b0949101e00592d887fb002c73e433f80160cfa1fdc00b16cd0fde00595ca87eb002c9fc43f38016457a102c00b04090f6e005844687ab002c2fe43d380164e821e5c00b114d0f260059282878f002c38843a780161a5a1cec00b25f90e6e005871c872f002c931439380161612014c00b00510e461c18067a0fe58dc107806682cf059c8c48fcd042e43621c6c6bb0e0e0ccc204438b873e0cdc3b5438783062fba064d2f30aca1e4c34c92cf0fe6218c37d80c90d8a1a821bbc5712bd50dd678790b103da431a1b8c21d21ea42fc0f68f1c83d308640f48f5303ce3cba0f4c1f303d245021b5d45b2ecd0d961ad82191df207cc7f4435b9dd63e640f68f9e869f183c1b7834b86e22042092c20b02490d161a291210416465a1a2c2190426434219dc1ef1f310cd60fa81eb1f610c8619081f528250c8685b81ef21d9035e7fb8fa71fce082c0f380d704463eda18cd1d9074e4402181d04b030e482213ec27d00120c0c2e785cd1aad02b605687b6862748fc8ad81ef23e50c2e90b821d20110c0e9848d9c815b02b410c821d1f490bfe28293c302b20584b3d8137250109f66428bf50b9e2f22139cba50656340a137cd850f29087e271813d0b861dd2103c337040d05ee00d8d81026a1da4168817082bf049c09580511061043e1308863195a09ec130815f09a201441379253008605ec3b08831025604e43c987770aea041427184dd09ae01ac172948904c21da4737810f105a3e2a0bdc26110c609bc13d815f009230ac189830b001a05eca2694b5185505ee130886304de09ec0af804918560c4c26e82732e02494c2ba821f06163a54021856d09c2048409c838502ea089c0bd845f1cde15243c9848f037a179401a427384c2218c28b926d04f6057c02884d1254e012410f8e95008604ac09c817a830709840c1417b9cde07040bd82cd174e19ec308881282f705ec369421f844630aa0afc26104f609bc07e815f024d065610c817b843a3e7a0bac2291855057e005826110c609ec13792530e3603f409d8374829f55b40eb40658016137426b8065114e303c014414b82963a8a0a6cea31c960994747414b9c9609fc77341318a0a) (ReplayFast.packedGroup 6 0x71608981c483a74244b61971683a319c438f41c59f3a09a47d64093812622d20dad17723f208547f3411b823600a20d5c341155a0d040d58a5703fa2e4c7e294d8835706ac0c2819b06820a1a0d8c34105420a520d5c1fd035603541a08fc5137a2b220d5c34118362c1c5ad418faac200b20bdc5a9115105e621c84370b52100430f416f82de2f6c2368bc482df120c2388bc082d70cac69c416580563aea081c20d1e85005e02680170206013406a87ce82bf1bd40418a510a8a495204ec02b23c101365f68f55013a367c0818c69009a3f141a18690828b149c290852d01460f1499f8158813b05140af8d3504c22fb41b78f5517da013404e415f97da057c7e2809c82bf1a040a283590682014c0b994b4828b03445f6833102be0df40a294630ed5057e0688bed0662006c018876a828b034469a832500560e0401691c10d16442209cc369040a0da4ac6411181a6040e3de887681e70ffc06083cb014a0c72069c77701a601343e78c68809b03544df8fc51a6a01341cf832701d318140d880d8809b03547e28d3506562ac405b81390ab25aac9e983670036367428d852b0a5a05bc11c83431b3e2e9c2a186bd009a0344a0d82d1048651c4a0b8fd11b12139c7ea404d84020132069cb6b002a2fb2065c5cd0ed103263c987c0814303241088f371e063cd479d82b105da0282064ceef1dda3bc47748ef505e20ac4050c1b5067102067b28f4304223bea03ccefb200e3eec123901280ef34dc1958bee80e721e40f681f922b1014e389846e801b01dc94c803100a616a4a6094e503965584006800f009e05640ce8363070a1cd4a14873102b200c40ce8363070a1e4c3ab873d0eee3d5405c8609192226a40d6801d083615d446e945303ca02840408191032608fc29594890c521c5c13e865d08c201e444c88a3113a3d9c43a887b00e630149aa8272814305640ce80d50656526c78292050692224a040c19d01021fac4454081833a1fa416a82df115501e6354858680a7014c03c8169155901e603c8c9100ee4a640db80311d3e020406480a101b206c40278045038a3d5439880b9019603a414994b7135206b40698075087a4a54a75916d01e63c144498349115503ce109821d05da3ef2069d3bb0c7e190c1fb40759eaa123c0de800300ea184c06990a524323c240be89de80eb22cc079807506562b3a074d26d0eaa1c3c00e40cb8062146c2a4873f031e515426884e1091e06f41f692430bd2184c64e830a8143020401880c9098e3a7c6488077253206dc0ce8e6f25e602e405087130206032c07480ff24da4d843178515293a556c19f8229044e4dec09d80892a865244231827d248620bc18540ff9f0a16b439140e98e26145c18d829b0ea9032e38985490eaa10f4149831a81430284a7592950452089c9809543292206f48009207043a48c2064ce9f192201dc94c81b70062012c15b95690c760efc9f080c707fe42bc06c833f0ad215ac2b68417011e07940ce8e6f047e4bcc323848b04fa03fc050d2e3071e1f9c1a94081870201e601883850e9e0d8c7c285ad0e46067203bc0c9010216a40e594c1009e55840ac824f019a4a640db8031033a06b42ac8f71028a0d7c1d595091e56149c39e80970c5610fc1fc80dd2c260e5c24781bd07de032c03b807925a101de78280770656283a040c0c901021e647c285ad2ac205641ae82c3012f06741169508810300c49b08f71012e1d3c1c08081044604d40ce408180621d3c1c080a126c23dc404b80c9036e0674040862f01d204d4116806100524f749dc80b2814300c49b08f71012e06dc15b856901420f6c06340a1a53200c4064874f0f264d847b88097252e0674063808f01420adc2b580050ad255a43bb80cd070203a40888135858610fc14c888e822301c423087691cde06fc0e891a51eb204442e681d2822307ec3f6889d01fe044409a91b30606538461f413584260bbc3318d34822345ac81b94e1030e30fa07fd2332316084c90440e982b24f647ac95968193371c54e809780a605a49594053836e00c4130888129824b940e481c72c0a31f43bb878f0f2615a42b6801105f202e4029825d04b61c4c0668417070e060c5e8868316fe2fb430989ba80a709840e3800f039215ac63e96050f3a5304018929900a646a49db931324d9014e14b9269042608543da403180a60e0c19e8b9106fa044404b8031058639bc0ce81c1027a4dfc1638769051e08bc16d90f703aa43ba018c053033a0444bab837d00a60e0c19e8b911cde07040188769051e0b6c09a92e321dd00c606487490e721d1c0298e6f0222057cbab837d0682004c1c1833d0a0a03a424e81371eea058407d860b0a020e9caa58031252a14bc713851d007100c61c88dcb047a4b8c2ff87cb0eb600c2074c50501921d2439c87471722014c73781c1012e04440af975706fa0e0c19e80ff001a003c0bc80e900864f0c09681612a421374aa7852f252a372c1608fd906ea4b8c16682f30f8903a619e8b910652532c94a80e881ff1a643a48747012e04440af8383067a2e441a0812f06524dec0ac92952a42544c22240c9812e0444bab837d00a60d041c18b9111f603fc29f86fb05c61b149e181650086032409741658682004c1c180192a8217841fd803881ff0e0c5c88e5f067a04d4971817a812f014c19e834101fe)) (q (ReplayFast.packedGroup 6 0x16fc0a1806b28122b7c4c581f302a643f40e19022821f039c4f0406b8b7e0e0c11180290406043c9e1806b09961344282882e821f30ac2df820300b20fa41f2954d234a140c09e86f5080610d4289854905461e52082c223070600a4106822d045e172408294591cde005c0fa91030c924412082c20d185650244c581f702a64b42064d21f08223d8202ccdad2ab201146154029821e03240d7954b070208b40a18d4b033a04f40ab82bf00524c5c7ba84430f2a0a141284029821e06bcaa580c9044604141c0822d028606e40308623033a055c021805901fa58fc01441578cf209ba02cc223020a0e0c0878d4b070208b40d7814303720184064819d02ae5be4021954b027a016437c85210a5a0f2c45b87950d8e0a8c09892cb0cf103261c0822d035e050c11181050706043c6a587930192058c01341af844604141c1810f1a9608b41c0928d0b7e1e4c39e8027024a058e3b48e6f0b9a005a092c575291651640ef8e0c821f041402c822d070606bc087928d0b7e00340fb84490249043e1c0822d028604943e086f7021d04961c18059020a08b40d78223070204941a88162824b196c0fb8a19030e16541944105818e539402c822d045e0e0c216843108b60784082928d0f261e3c39e8125281236b4281835e824b07dc1f78a4506c222245218a49147a174451c410583c204141c1805929ca07dc1c0822d028639ba082c381045a050c0f08431085a10cc02c860903720e0c3bb94091b5a0494aa591a50a0604140a280cd07d6013426984d906c64ae42d295f50c361c140ea80b90ed239542e6830318d90786216843300b208b41c083830f8203242df86f70de24aa435081430bee0784a04954d215e05140668a0d098e4ae47558ea51c0a03ac0c38a2883c316fc087c06b033902ce1e08bb48127031c06084330146495439a8be480b308b41c0834d28b2016404980b32df201849bd810f2df6079494687930e7a12dc07c40b381260164116834d28b202cc087c4ff0a0a03e613e8e6e816705640dc8381070601ac0b093d9251a078407c8793001a1cf408782d70c5e0cfc0ef409380b217241a6850301264dbc703806b084a2bfa049c34d00b2172411580890a0608b4a2c822303720e041c1808b024a0d541a980290806087c059835f085a10c40f283eb019a134c02683630b9a1694049421f8112022c281822d28b2149c290852d02ee0d943f2815d046e087c09e85f1049e0da614987f086cb1724116945902aa56d41b2801725961734049c0930ed10d4e1c1834d011201640928503045a51641118381026e057407e831706ca07941a9928c86cb033433c804d0b9a01da1aac125045a516431183538f26032c00b422ba532352c703405980b208aa1a8c5a92ecd08ae1a68125845a09b202cc34d045a08bc11181b907020e0c3bb835300360fd431187c104a608ac1a88825278604949e28251092217dc41591e51e36409c89190d1222e0bbc02c422b8c464a343b081b907ea08b4a2c8609045e140c04481e52b7e103c1b6813d0e0a08ac0ae8105019a02e43b48e551a720cac5f84353869a08b4111838107060d4c281808906aa1f042ce80c90b7e10acaa786790ec2187c035813d1ed603f42fb83e901160814ace80cd098e0a8c000820b1c7a37e471c80eb05de29ea1aac0890a06088c0dc838306aa352c045802706be0794063842d08620fac26983630c361694049879486c7140c2168431084610cc1f5814509b20f4c5f2435f95fe171c216843107d50d56111838304a604b40ac806b06aa4a321a9c223070626d4129822307060d44096815906a61b543ca83558e86003439a80271b6e0f121a9c22d28b20d4c94687930ed10d4e1c1822306a208b4a2c806b0a0a1da21a8cd4b1b5a009a035c12d02c24f0c9ec84dd00d5050ea848193028607921a6c34d0339077e2b4857503be00721a6c22d07021564a4595090322064c0d6852709a2138c195832d064a01ac6298aad0aea0034441434583720dec08393f2864f0c9c7e3821d232d0c9e1098211201d094e8bb91d90422082c7f394e521e506560ca8252804f1a7c0138211064d0ce68638fbf042e45ca197d19d244e082c89243299efa3dec1058f80864f082c7d3431d8c4617e4a3085a50c410c6e2138597033211da17cc0c718550bce1a2886485d33be40f68fb885c7038c0768f0085bb0b748088fe70db2404a16ec6c30dae0d42168c0c71bca39acb994195832a3fa410b90f4858f3efc1058f9e856f1ae491191d90dae477a145c28b179d009e0138fc68563071c0e480110ef10a7e0fa90bf042642c214ac2950426082c8864295a19608648c64293850e069ca6c428f808201240ac428b86ca07a41b8420797260e2c678406d835601b41038b9880e71224500407180e201ca13bc2611c3109ce130886284cb0bac1b742598682214212bc3911855005606a80148497092c730424f864609da121c44f002508f626d840c84731274251423786821202037c06f005108ce92a9296841b328410690c7043245e2106c20b042643d2101ce4300023acc1078e3483f7149429181fb08763aba100cf51064208040f481f103f242d2100c1e91ea23c4c0f78f0c813f17cc04f820283ff3a2c1338e2283fb36c46d9852e83f73b4c768852e83ab1b1c098415f82be031a023c5a1008d) (q (ReplayFast.packedGroup 6 0x326737832101be03e40f58f9f21de032481040f9a16a085c7d840df83de07d485c8f99203a03260bf80e281533a441228eb880cb0164035802907020e0c701806528b2005406e80a9004e02cc248850313020932054c49107d24d3a032c38300b201ac70180290702032401380650e861e4c39a94e723aa17a4ad0841d047e02242818d87025a058406f84dd015214ba032c59d00d600a41c083770ec24a3431192a926ce0ebc17285e7085217dc11f85050de202241f48d87257e037c0ac8161001e007c528806504be0aa2064c38300b201ac0148e6f01670c84059821704220ce40f790b081670b1c19a833a815b1d841bb8029070601ac190838102b202b44ec83e127165944379940f02223dd411f85f7046e173c032808b01660324409833716c103260cc81a1178902ce5488337140d02b6156827b00db0a4c1438a5703360772035cd4b06a2056202cc059036e4a64006806b00da02b407f80e9136618bc0e585a3016603e41c183810052016400680ad01fe01ac0368135036e03a431781cb0b4602cc11380c9253226cc07a40c9823a032490f923323f2458482a817f056a061c5ae40c9819205fc09281ef23ce038c8244125a2aa40c4071c0e3030e27f207cc029070603d408e81250192084407c4125864e487a08ed00f1fd207bc7dc40b380b201ac03680ad01fe4a644d981b701d2003405980f58222184407a8815102502ce02c806b00da02b407f862f0396168c014831305ce00a402c806b00da02b407f862f0396168c18980b5253226cc1c084c7001a06fc1c1814501720efc9f0823f0c52047414c831722da1ddc088865f1136228c3fc887504423014059411da6f6532c098841f0ece1e52082ce9d03de396a07cd13103de45e2064d1db03de4532056cf5500b2003494c81b701f2184430980c9023a129c08280d9044e013c02284a707060504056411d965e2f540d18a9a820b0e04253811d032103260db8381019103e61c1802900b201ac03681b7070203e408280c980960322082c105080a05fc092821101da0b8c1138f40824b277c78482990586280c1698982820b0ba47f440f980b206dc1c0804501930f3c0ce406d82d23d541c191c102d24b94006819d155a01b479280ad98a603545a4406d8c220ccc064406b80b226a40b481b701d239ba02cc0f900b2089c11480290706041403680ad032a0a2c092811100d6130c1f48d491eb61244aa09751278904967aa806b1dfa130a036c10501f21e443c98059044e00a41c08383014a0f8c99f86f5051e2f3c100819d0de2522ca848273055a01b2087c06b21ea07ac8a0410580b2089c08740f980b2089c11480290706041406280f9021f09b44d4410580b2089c0148381070602941f1933f051e06744d4948b0402569c002406f89ae134c24e806e81f302b40ca806b0986568414540c582223d5203ad5b106320864879406b83de07d485f8649218101661c18075005201644d4820d00c202541f482f3064207bc14f4059870600a403a806b041a30ac1019459051e03140828213043238ac8588e6f00b207bc07c82f2820b0e0c03a80c5005201aca2c8c2b041a39bc02c83ff03b20bcc073c1ef03ea42fa062c38318560a3c014806b28b2083410180e7220603148a640e780520e0c0738e371cde2f3c190831901f30fa4ad086ef0779039e107912f018b079c7374097852a221203ed185107a08640d7406b98565cfc03089a9051e4f82030c20d179e01660f481c306ea07b410990be80530e0c111822f045a00a402c806100d630ac14780c5014e550ca4881bd00eb1eb403a82130432433a03ad19304164462035c22d00c2516402c802907064a640b480ff01ce26cc76a806b00c205a407f862f039615a4006802904460e0c0ab406b9c0e031c249847901f20c2c91f406180b200a4116822f03720e041c180610c2e0674a4583c9277601f406381ad009e01d2030c0590052088c1c182f880b300a4116822f044606e41c0838300d6006c1db81051856016404b82eb033a0dec083813f068a0494024863727cd0166014838304460414117806b076e155c116945900b24f0c73781111856080c3b483ff0b9a0bccaa785e9027a139202cc0290706088c082822d28b2080c117806b076e018402c810f0ed204442e682f32a9e0f749924105845e01ac1db8381003600a4116822307064a6476a810502d203fc31781cb0ad2050c0abc0592a96140c447829902ad050e116822f104a4f0c70393c504a212440474105a53206e430b819d06f606440c9804b0a365224b1c4097833a0dcc0d6406b80520e041c1806b001a1e540738617045a088c082804f00960504a75819d012e22aca458893069206b2082c0e7037203640ce40e782d203fc282862f0856072c0ea81310ad24e3a035c029045a08bc1118381070630ac1068105052a01ac1798143035e061c07381c300b250246c3945901a6058c3c988270c220cdc1978b710c662d920eec9fd066e28ba073c1f901cd050e111822d041608640fa9039030e043c7a080e782a6039c4f194591431043e1118c2b045a09b4a04406b84460e040148105052a0e0c1068c2b045a16fc035814328122b7c087820b0432086a087c1af030e070c0a9810e83873c3c1098f1c835f07748c2410584460e0c014820d185608b41c0810505e6) (ReplayFast.packedGroup 6 0x28942388a28809b01c43268613009a017402f90c1220a07b410e82131e3e3eacb6b90d480bf08a411a809705e601f42dc85e92b4e03ac0c386df0c8d0176107821903ce453c114912e809b0834030822904324772023c01d000600a41c08383008e01741d7805f009a1934308806d010e07041668060810f293c6784061841a08a487b404d80520e041d7838301a2034c5d3804d038206841668abb066643b202fc05f01a22e9c0e082cd21e9017e03090f5221a42fc02f82b500db1f7c68f406180da35aa02fd10321ea443485f8333056a332c2448a4a80bb1a0425392b30c224fa2023c19d00be215c156824300ba131c00e800300520e041c1862f0a0a044468b807101ea56c437780470452080c03083bd02aa0a8a023c047185608fc03ad73f00c1011e230822707c60de41458047087206f202fc05d098e0074001802907061bcc37886eb0fb2017c08880712b620bcc10c864d012501c632b810f0452039c106405f84021a0425386112b62043c082817500be4e0a02ec01d00520e0c3ca805d00e253e43668099010e1a04a0e94330b9a01d2043c029003a000c1c1808a80e3017400e800300520e0c0388087011704443ec808b0426086432b864d21a2024e11491228117032cad840878bd24e042818123046d017600e802907020e0c156805d00e20ebc091865902221da407a88dd0b9a56c2038c681094e5114308832d1af901760ce87950e32215c156801d00520e041c1862f02460814088876901ea02242e685e92b610076001802907020e0c0ce801d06ee1d8431183af0222021c04580710f2a1da42e68f51012618bc32c88570e320172049c62313b24e2c091931509fe35d42fb8237027604dc1024071833a00740148381075e021c045811100060e0c2828d1700e20f849c585fb047e024c11b811f27c202cc0134093a71617ec1c08383062e59f4a4e829d028a02b40134071a81e14142638623251a1d841bb8461026218bc32c84df2786017428c85290bee0e6c2ec93bd00e101763ec820501e60174064802701ae08a4078817f01b60162045d28d0ec20e041c180f905ca4aa404486f1281e17dc31782050cb1021e0ce801d00520e041d7928d0ec20e0c03687d90b3a0b949548f4d0de217ec2fb8d5304ee1fdc143406d80da0cc41998c0880e30a3c1ff83e327c20304048823f01be0564096809280cb0194236848319d1019666e847119b500760ce800300520e041c187430f261cf439a801d0fb2389c00b846102c63d44032847905064cfc01380d70452089c0bf845b02dd01962308503011601c41f5806509663f542fd802680e3140c044824309c2137c26983b9077605741e281bd072e009c33980af01fa0812032c2e10ffe361c06b80f102fe01661d48a0e803b1cf439a878f0f261d0c001846107020e0c2ce80f905ca569c46e85bd0966007413d82ad050e0156149800914ad007628180890486009400e83cb040a03f4983401d84ee01540aa83f9003a0da202ac50327b249f400e938c806b0034a054003800600d4032805900520e041c1819d13521564a3f80e300e2028402a8095001a188c3b0817b105610a420e823f0bee4bec1628527031606b4043815b0596097c08e81f103f21b8489d82ef2259047612994e103da44da050c38101c60e0c248849301f24eec06e88cd085210941f0819309a2138c37f92a70f2a09f40068026812b0e0c014805900ca00d400189a907020674071807128fe156402a800d105653041a8862302f61d842fc85f704c210a411f92fb058a149c0c581ad010e056c165825f07460cb419580a0810f23fcad34055870600a402c8065006a000c4d48381033a038c0388f550c121ddc0598bcf004e198c1ef83d907ce228c43a80550f261e3c39e8053106247543ab94e7035a02e49ed832b180a283c56a8bdb17e62fbc16f808680ab01642ce838101c61564001803500ca00a41bb8761251a188c9b392a901b20b94214841d047e17dc02a86f11cfe4bec162812b0a4e062c40b865880e3352c04a80b307d2009a001c03500ca01641c0838300e2000c6a58e0301c60672038c03500ca01640148381070606744d480710b3a038c7019299001a20aca6086230ec2569c0bc86f1089a3dbc00e40e3844e522c28740358706016403294e5018e19541ff938301c6012421886090eee00d43f283ef017217247aa8663114621d4602811d0f261e4437882ad04f6081a08ec443155a0c4413d40358052016403294e50caa0ffc9c180f9006a26a207cc5e925421e4c94640e380ca0ffc9c18059018e195431e94e500520e041f193e1079e08fc0719273254a00d456f40e380b24f84014838107c608fc1f0863d079e030403294e50706038c3eb827b2565019602c802907020e0c0358065051e0f8c06093e1018e195411f840308620f8446980df01c629440ac8283075a140c1f584e102b9038e1f0863d098e0ab404984d709aa126c29280f307a1024e2fa80c70866024c1e285690ece191a06fc40324e61164141882480cb037c032822728b201642fd806b0c1200a41c083830eee39bc08886631146227443a887b01f20c6406b821702fe442c071902681f30444737805907021ddc95487430f261cf43b485e905ca12cc05c8c0509da4d54187817081bf0194113945900b201ac01483810706)))) (q (q (ReplayFast.packedGroup 6 0x3aa475c8dbf082a09a46848d1119920f3405781fa80d7125c01a88291bd6025c68883951a1900f605684d509ae0b242918515092e00d44148005087a1494264853b1f0a1d54ab180b306d600f4045821d0e4e01aa056c005017a14ec20980ac817b148c28a8497006a20a4002843d29c6135426b82c9092e00d441480bd068206ac97280c51d2e37846de8e1b1d3210541e6810d1649031606282cf019603246ef40cb84ce0acc70b40c9892e00d44148e871b763a2420a83cd1649031624b803510520314064810d04ce2c2474340c9892e00d44148e1f1c4236d420a83cd1a11031624b8035105237ac6ea810d161102f6a7184d509ae0b2429385250a46145404180a901660acc05e8e6b043a37540a881fc817b125c01a882915962c2c58480bd1bd502ce6f0821d1d2102a6741821d1bbd020e729821d1bb100160db85270a4a012c0028083019213bc18f8223014a4f840374083810602ca002c005000203140418f850196084c01a80831d2255a475780d309aa13247c286ff0151034e0fc81ef1b7e36b472940cb89aa1324ab486ff0a4a14543aa800500023a2c2af8eb31dba0bc46a1872500063b7a062c005000255a40258497006a20a406494e301963b2c74e8e231d1615847688dcf2e6a0f340a880c505e22c5a065c4ef04260312064c63b05564702002c04b036e088c0528005044e15acab0806e818b125c01a88290c7603da059c5270a4a3a6a056c497006a20a40494035a53200d2050c0ad1d6608546f24095868216ba045cdf3043a3b72035cdf31bbe37b46ec82b30db6349201ec4d509921bfc7548eb91d223abc6f28e53082a1b6c0f78ca8806b00f40358299054a134c26480af07e2352c264803d00d60a9414c80af09aa1bfc1a080350116025410e82151d523ae47488eaf0002105436d8223195207bc7294095807a01ac1528299015e02541a08eb3014202b41118000815f168c31540a1807a01ac74e82991d16396c15984d509ae0b2415284c90dfe157c76881051925022e01e806b054a149428a83410eaa025414c803509aa135c6f28ddf1bc237bc056800104460b246ec82b3039901ae04580a109ae49fc006806a815b084c1088dee80d7135c03540a1807a135c045927f068200d4168408b8826022c04ac035018d022e04a84c909a602841f885a3007a00d4057808b006a00f426484d301420fc42d18341015a03da057c34101ee37cc056c0932556084400040a19a9600f41a08092813337bc75981811c45025e6f287271be5024e04a80f70ac2024c10e8df2812b125c05c409381ee158410e808b9baa12846f540459baa37cc13a8dde807b134c26491c1007900d626984c9006a01149fb85a323820fc2022c0350a46134c28a84c9087a50d4022803da5ca0fc201ac52309a614542648093007a10f401a8d4b07e100d61a081b70a4a125c26a84d72ac6001c001803500fa003405c876d000208444158dd51bea569c2c882b90216082201ed569011610b404983c30682098429284d50a2a132431d875500061c040b28497007a084c00087a903ae3a8476c8ee510c21b6c3938d96807b3b2c76e855f1dbe388c392803c81270d0404584d309aa135c26482990126000404a83ff085a55a41f884412ac2000c2b483b102ca07947378213020a3b4204ac2991f0a148c28a843d0b5218aa049c5230a2a0efc1a8843c8117134c26483ed2ac60faa035c19d25c201aa026c04d04220ce2043c3a519a101f6001802b005a352c0b34075838a044c7cf40719c92392c297406d80063cf2013c003004e00e479e406b85f606b2030ca670339009e01380390c46031c001800d02cd017e9e1819c804f009c0068622804f00e401580c7004e4efc02f80170ca6380c9df80390eee0c741c282312921009e06380390b3a009c063803900561ddc00b864f1cce017e0d4821104163eaa02ec003031e0bd202cc5a5294a4f8c95c957e809b0b1c7ef40479f8639ba014d3e108b1007602c83a908ea2f6a001c0290702000c230801d00be1ddc062804708ea12244d88d790f1e2f6c0c181a319d203a459b4047818a0e040018461003a017c0de80290ab206143bb80471482241454f8ab501b211b43c9800d0f1e152402c8a8b111621fc0c183a10b9a1aec3198a5701d25c944f989f105be13e429e810b0dca22e433a889f055a197430484b4808f03541d44029803a061402683810006118400e805f005211d4244848717b626c46a781a3166e140c12640298702000c00e846100be00a43bb804700b201743c880d5156d017e06e9455032614ac9b4405d8e0e016406a85d3153e23043198f672db612f435b8dc1115d011e00e8185008e01360698f54808f000c00e87210f2a233408383830c221c84224888b115e173416a8059066e476c8ec928d05c90076737800308c2007494c8047033a01ac0b480ff0a0a18bc0e585a328b6137c9e1937b07d6550423c83ff0871011e0ce801d001a011c94c800300520e0403583af02d203fc31789b30396168c3b480f50b9a45848fc80b9249248cc15a867d00d9011e0888680803b000c01483810706007402387930f1e005c03a8071009a56c42f4807d00c20174075818700be11f45144075844e01d4615405d88c24a1403080eb030e017203ed155221a079c8f34061a09240a40f3903080bb) (q (ReplayFast.packedGroup 6 0x1b14030401f9f5e03b47904019803200c400f8c810685007e28280312786058426e926b0706548409686350f8620940ac834100ea31f43b180850072004c04182ff003e0a3c9f080c102be029c335839b0152023c28085b2803f00c41c1801f062a39ba00fc1ab0b2203942ef80b703820d6a00cc083190200c401c808501063f141a080750292005c04b80ad003e00640449387250212bcb1c401f868201d401c8031010a020c056801f00863f140a4850500260e0c048850100d64bd4148954b015e10e42d583e50d6502be00b8031010a00e41f4848b0c8e00c40d58e6f06fe0704308810f2241007e00f8a51250239b2056c0750682004c1c18041215e0ffc99f83cb0122029ca5f869d095e5c2411e8d1a812f01d404b861106fd01d6282838303560d040188e4f2cf61bec99b86c525ca02b472f85df00720584350951306fa00e40d583831cbe23ec1a0806901324cfc05b8074815b0e0cb3d86c1266e439c1a092531ee902a62cf83d481431ddc146803c813f0cdc196801481374f841e4406580ca034204cc7d711a6294204bc1ab06823dac0e99588800b00141194093879a265430985da81170d0495d9741255d020e0188342802b2ed450281a1035a00545af407f82ee495429780b100cd01ee24b963280df06ac0a68ee11c960c04740406b8242046a034c3410b221d943064061878e0e5c3a9405ba22601a410c9234806f3ffc0b39109044e088c01b858f20a2576c8a94051878a0a9a026c04d0dd9013e0058a168067002c55b4011858206d40278011017e14ec0198fbf04263f7a019c215043a45ca008c04f00a20b0401983cd00b6004410a8593043a44b442191730f6606acbb49077045a40cc07080570136042403f40119f623efc1098fdf068206ac15097690392071c7f68f8f0ada004413a858b045a3f3c41c822f1efe09749588feb05d6027a02dc04f2a5201461608051042a08748ba809522e501461608fe31f7e0254109880c809f0b048bc8fe90422476c29d80bf009e0a848ff404f8422476c04a91ef03560d0433a97690392071c84982970ada00442c5825d056220e417582af0d124ac4b9e9141045a08bc824809f23f9011611d92b880430084a8d402593be00944f0819b13e500f60018384806b1a6c44a402593e603544ef400b808a00d4005867713bd002e0058035008a00f419e81ab06820c8c0cf81a513fa28540b983590e0e0e3427b8a1313e213f4970947903221384027812700a20094b1e90670c2a19d473f8a08804b14dc005819f13fa232c43a84f5076a1184a888025140d013e01e800b006a067c0d581a513fa0d640b9819106460cf450a84f713e20e3450984fd0682004c02788cb10ea13d41da80d908ca01ec504404f807a0cf450a8707006a0c8c005963d20ce185433a96431411011601a803d008a013c06a833d06fd013e01a80cd008a00d406a804f03362872027c03900160114383803503361afc06a8539009e23044658f6710ea4e7c3148a2b097a4bbc51293db1441013e3838aa7002d011601e80350356002c19e8fc5019a28544fe8a030a6e0af43088016807b011401e80350356002c02d804f01aa22bc09980c313bd016e022803d006a06ac191800b02da066c4c88a02809f002c0c489fc808b00d424a8a04807b033401ac00b0eb20e7c507400b807a005c3c18a0f0016005c3bf8783006a295c4f98ab30ebe0cf402d8f2b032d002e0058027002e1dfc3c1854904c22acc13296470089002e01a87770016098474f8421009e1a9c00482610eee09940308a7a809f1ad4509400b8016013c507405b93e6283c3f08a7a808b29f43c18a7a806b00d43ac8248806b14140058035007a2414022804f94ae00c43af40459d3e1024013403d801616d201aca0f00171e0c00b4005892e02e4002800b06825302005c00529ca002c02280051a96538c24b80351052000c1c28165044a000401e82110f3237846ea8ddf039e05f41788acc808b149c26b8005009e0114113818d1a96002ca71819c809f00146a5800b29c6149c26b804b27c206340ce4045801600142d48497006a20a42938525093613542648001063e00f4b30829b0d621cf49728700807b03dc1088deb00b63752005c005009e352c24b849d025a04a2002c497093a001401e8005092e00d4414806b00160a6c049806b092e00d4414800500160a6c07b8045042600040528223009606dc113933f00dd002e03580050a4a126c24e84d509ae175412d800b009604e2005c49d0936001412d85d500d6125c01a8829036e149c26b80930b5a002a035c045000a125c01a8829093612741a084ef0a9e000410a8deb1baa31f402dc4a11be501160028497006a20a424d80450ac216b4b30829b0d620a8429285150f261d4a022c497093a00f60278299025d001601e8e9d1d1600140d581ff04d23e1476e4005807a3a2c74e8497006a20a476585230a2a001421e84d509ae3acc050800104460b2472d82b3008a0264b038b9e808b088c72d8e9d1f0a022c1598229044e3b6c70585b700b6076c3f1929f10aa08941768ec2807b001401e8223000202840d5976905420854022403d892e127426b84c9015a013c01e806b0682045a035c03d015a135426b82c90a46145424b80351052001421e85270a4a020c05480b31f0a0acc3aa806b043a) (ReplayFast.packedGroup 6 0x5401883310eee009c30c861b000232440dd841b0696101c007808700161a6c65983f315e5006e005802b0eee0c94195801b001a00740108023004a009c2a48035119d009600587770e9e3a7c01c4023819a2e4c1ae8d628043002c00e802b064a0d3a00ecc910037002c015809f003a006c012401d801600ac195859080370d9c1bf40018016324400380030042008c26382610a92006c1c48001003a1c4c95c803d061a014200ec00b000e098400180210046324400d83890002131c2a48029028a4ae439b801c8053002c01e84c70a9200a434a87372572495401d82a7047259a4080403b8092015a014c00b0006152444a83ab0339008e00585491d3e591c34d8431112a0ab4a8a90e721090086648800b0006059c00382610a92006cb23869b003b096444a401b80160d3c307805309e206641244013801600f2000c03b0001001e00580070026008c029828700360f5c96780548037002c01080130006007439b802300a60a1c2a481670846536c005801b02ce014c00493a7028a207a011c00b0042007439b80030026001c00b85490072059c21684230066006c022849724aa4cfc016802306564b0a00ec00b0006004c003854925ae00740b388cf04ca021a00ec00b0a92000c96b946100260084003842d086200a401983d7119e39fc00e4029886210b42a48045147e4afc418804900ca13340144045802e0074011c07317250076005800900461daa009c0030016013402e8021002e186c0098167085a108c0198045002a0c940168ebd1d764cfcb9f801d0146116c22c85c107a50116005805d02ce013401080070a92060c1988255019a3af475d827907320112026c0030a924b5c389804c80bb002c2a4877700561d7c192801525ae1c4c005875f00560c9400a8777009b002c1ab88512e35008600580070042000c38983890e9e00ac030803987ae233c34c826500123342010c00b00064caa00dc00b0a4230bc038400780161c343c785492af2186400994f7073a1db498c946304f21d4400d83670aae008402680450992125c03d800700710136005814729e60a1c149943904ca1252010c00b0042018c026805d04c653ca031d0af008a012466f40618ebe0c9400a405781f604a43539672805f002c013840b04464a641a8808100b2013c03083cd2cd6084411688431f2e3e1c3d980570f7600bc7f740618016009c205822306a202047e6918f009e41f41e6858d045a060481d80e12c75017e108807880b3401c108918e809f466c1089012808f2afc6c180cf18ed0106001800b083100ee0058e4904163aea019c00b223e48741059194804b028400d80248063018c0b54025801600ac15d832b0c19007e04f807700c62fea008c011233e08747e640118422084c80b400b8016004429d8383010655b4288805e801700c41a1800b067a075c008838303610066046933e802301ac03081ab06fa020c00882c1008e0b3416d82d900323f146e388aa8033067400c87688023020c018800b00c20e0c1a090af00221bd495680a30032075cab686c902290046005837d006201a404183830022007c00c937b029d0046005837d006201a4041806b00c20e0c0d58271008e418c0128fc500210096041803107060674012937b2ad9009600581d7003209ac25386810ef6511a00fc34300160e0c18281b30686002c1c1819d0346004628882088017002c01d801100c20e0c03397570109002e00f800b06820c8c019804f04aa1f2a008c01f007601041c1834100223bec7f7802502a611ac80b809525ca3e1480390130f760b74049402582b200940a9957c80230d0400894c100b10046018837d06860d04972803b00c20e0c0378609042a00448cd81f9008d01be1be834306824b9401d806107065304023801103f2492a02cc04100c20e0c7a182151eed007e0208061070606ac1a0801f00b203b47a182151eee567c78580851eae1d1c1408f7880b3007c018803b07060d04972804106860df43dd8046803f00ec02080610706007c0338059010a00ec1c181ab0e8e406413f8fee80b30104030838301da040a01dc0c700b201041a0803b238e16bc94b809902b100ee06390af00b20064020838303560d0403a80490dea52fc05380a309fe15149ec816109ba5c0472f803b00dd01d602c804102b101661a090af255a067402c838303560d041448c3d1fca3dc484840598682004c025837d0135010602c8061070606ac0208fef0a763ebc12b827f00ea4062020c53b011201041c181ab06824cfc037814b0512397c0af83050aa101be1c1834100260df404d819d0032028c05390af0356022cacc8a51095e01bc0a6852f07664f8c1bf859f02c6005c308924a80df0e0c1a09275060a01bc03f408b80320e0c0d58341187a49d4848833d048102260138433086201d41c181ab0512022c72f40758e8e021202cc53b016a01841c1806b00cd00ee1a0874700760162030c06100d700c40424061870606ac041830105fa0c1c184808900c201ac19e8e5f011e01d2044c08306120bf41c18089011f08a43b8408981060cf417e83830356005c11393850542011c1bf819d0382184400c831b225101d62cb8427034e06640d196d9266203ba035c30705fa14ecbb48159044e0462030c2fd060e00641c1933705ed010e2d287a08073004c35987010d1a))) (q (ReplayFast.packedGroup 4 0x6c00a8bf1019a2eac0038349068e2ffc3b98b6e800f48d410e9004800b002c0008009071202ec05282250f524cfc301805b005a031c04f932b00622ffc00a8bf1069203345d540018006002c000800504c2002401680070836003c055943522120704136808c800f002c0048001000a3aec75e802d04c2009c03e933f1a9610cc00380a324aa078c142959503a2236a002c32506620052000c00b004e1824004800100060074010809f00362e645f88015098e033450a800502ce352c0408023004a1094214928d17ee0164014802b0b920f9c331824b1146295405c402b801601640b38d4b0102009c205802f00be013c12391328053002c0b38bcb11220f340274025a32a08448064005885a10cc00590af142a008c01991c50cca0012011c48917ed00860058027081600b475e8ebb00fa4cfc6a58431085a10cc0519109242a00cc0f1809d007e4aa43fa401d8016000c00080090bf64a8c114876110564aa4021801d244a00dc916401d813e006c5cc8bf1019a196200dc09f00610006006800b004e01b40004009801600ac04f801b002a00c4006801d0016006c00a802b013e00c43bb874f0662008401186a700120d3cb6694bc804703442f58cd48043002c015809f003600540188331004a3a7c22b8cd0803b002c015809f0036) (q (ReplayFast.packedGroup 2 0x12cab4800d0c76112c06383ff27c20044020802d20a2006404894591b0e0adc5438611008d004600280010012001c007844b001a55a404f801b003e2fdc5c285cd2336084c925400f801600449f74007801600140008009044e08a41df8225001a001c020802d245a558c9128649002d001e0008009013e) (ReplayFast.packedGroup 0 0x835700250006001800b000a00040048007001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36775 : (runProg 6 (evenMask 217) (s36775,get4 s36775 0) p36775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h72 h78 h87 h88 h92 h96 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u84 := (R u96 (R u88 (R u87 Z1232 87) 88) 96)
  have u120 := (R u96 (R u88 (R u87 Z1236 87) 88) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,Z7010,(R u1 Z3 1)⟩,⟨(R u22 Z1051 22),(R (R Z4755 u72 72) u78 78),(R Z7765 u92 92),(R u22 Z1051 22)⟩,⟨(R u109 Z1924 109),(R Z5195 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),Z6120,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z164,Z3773,Z7239,Z164⟩,⟨Z1323,(R Z4857 u72 72),Z1323,Z1323⟩,⟨Z2065,(R Z5345 u84 84),Z2065,Z2065⟩,⟨Z2960,Z6448,Z2960,Z2960⟩⟩,⟨⟨(R u65 Z449 65),(R Z4026 u72 72),Z7456,(R u65 Z449 65)⟩,⟨Z1497,Z4985,Z1497,Z1497⟩,⟨(R u107 Z2276 107),Z5655,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3103 u92 92),Z6744,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z688,(R (R Z4294 u84 84) u112 112),Z7599,Z688⟩,⟨(R u96 (R u88 Z1660 88) 96),(R (R (R Z5084 u78 78) u84 84) u120 120),(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,⟨(R u113 Z2519 113),(R Z5849 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3270,Z6892,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R Z7072 u92 92),(R u65 Z29 65)⟩,⟨(R (R u22 Z1121 22) u24 24),(R Z4775 u72 72),Z7788,(R (R u22 Z1121 22) u24 24)⟩,⟨Z1975,Z5245,Z1975,Z1975⟩,⟨(R (R Z2783 u86 86) u120 120),Z6214,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,Z7264,(R u65 Z221 65)⟩,⟨Z1351,(R (R Z4885 u72 72) u120 120),Z1351,Z1351⟩,⟨Z2175,(R (R Z5385 u84 84) u112 112),Z2175,Z2175⟩,⟨Z2988,(R Z6566 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z500,(R Z4104 u112 112),Z7479,Z500⟩,⟨Z1518,Z5009,Z1518,Z1518⟩,⟨(R u109 Z2321 109),(R Z5701 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z6792,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z786 16),(R Z4534 u112 112),Z7632,(R u16 Z786 16)⟩,⟨Z1770,(R Z5130 u78 78),Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R (R Z5865 u112 112) u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3324,Z6937,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,Z7127,(R u65 Z62 65)⟩,⟨Z1254,(R (R (R Z4794 u72 72) u84 84) u112 112),Z7835,Z1254⟩,⟨Z1996,(R Z5264 u120 120),Z1996,Z1996⟩,⟨(R u87 Z2831 87),Z6332,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3873,Z7408,(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1404,(R Z4902 u72 72),Z1404,Z1404⟩,⟨(R u43 Z2213 43),(R (R Z5414 u84 84) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3028 107),Z6613,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4160 u78 78),(R Z7527 u92 92),(R u107 Z554 107)⟩,⟨(R u96 Z1558 96),Z5045,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u45 Z2338 45),(R Z5749 u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3197,Z6814,Z3197,Z3197⟩⟩,⟨⟨(R u22 Z894 22),(R (R Z4696 u112 112) u120 120),Z7709,(R u22 Z894 22)⟩,⟨Z1833,(R Z5158 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z5996,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3412,Z6962,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,Z7191,(R u65 Z117 65)⟩,⟨Z1307,(R Z4838 u72 72),Z1307,Z1307⟩,⟨Z2049,(R Z5298 u112 112),Z2049,Z2049⟩,⟨(R Z2865 u24 24),(R Z6410 u92 92),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z354,(R Z3976 u72 72),Z7438,Z354⟩,⟨(R Z1434 u32 32),Z4924,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u107 Z2239 107),Z5622,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3074,Z6700,Z3074,Z3074⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4206,Z7557,(R (R Z616 u80 80) u92 92)⟩,⟨(R u96 Z1605 96),(R Z5064 u78 78),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2493 49),(R Z5819 u120 120),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3235,Z6852,Z3235,Z3235⟩⟩,⟨⟨(R u87 Z981 87),(R Z4734 u72 72),(R Z7740 u92 92),(R u87 Z981 87)⟩,⟨Z1876,(R Z5177 u78 78),Z1876,Z1876⟩,⟨Z2668,(R Z6062 u92 92),Z2668,Z2668⟩,⟨Z3498,(R Z6993 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,Z7022,(R u1 Z12 1)⟩,⟨(R Z1093 u86 86),(R (R Z4760 u72 72) u78 78),Z7771,(R Z1093 u86 86)⟩,⟨Z1939,(R Z5201 u84 84),Z1939,Z1939⟩,⟨Z2734,Z6140,Z2734,Z2734⟩⟩,⟨⟨Z176,Z3800,Z7246,Z176⟩,⟨Z1327,(R Z4870 u72 72),Z1327,Z1327⟩,⟨Z2069,(R Z5351 u84 84),Z2069,Z2069⟩,⟨Z2970,Z6514,Z2970,Z2970⟩⟩,⟨⟨Z471,(R (R Z4034 u72 72) u120 120),Z7460,Z471⟩,⟨Z1501,Z4993,Z1501,Z1501⟩,⟨(R u45 Z2300 45),Z5672,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3115 45),Z6760,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z750,Z4448,Z7604,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5115 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z5853 u112 112) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3278,Z6902,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3599,Z7078,(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z4779 u72 72) u112 112),Z7792,(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1983,Z5251,Z1983,Z1983⟩,⟨Z2787,Z6298,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z231 65),Z3845,Z7285,(R u65 Z231 65)⟩,⟨(R Z1355 u92 92),(R (R Z4890 u72 72) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2195,(R Z5394 u84 84),Z2195,Z2195⟩,⟨Z2992,Z6574,Z2992,Z2992⟩⟩,⟨⟨(R Z507 u78 78),(R Z4122 u78 78),Z7485,(R Z507 u78 78)⟩,⟨Z1526,(R Z5024 u112 112),Z1526,Z1526⟩,⟨(R u109 Z2325 109),(R Z5720 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3179,Z6798,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z795 16),(R Z4604 u112 112),(R Z7692 u92 92),(R u16 Z795 16)⟩,⟨Z1775,(R Z5135 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2555 113),(R Z5869 u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3351,Z6942,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R Z7133 u92 92),(R u65 Z66 65)⟩,⟨Z1278,(R (R Z4798 u72 72) u84 84),Z7844,Z1278⟩,⟨Z2017,Z5279,Z2017,Z2017⟩,⟨Z2841,Z6346,Z2841,Z2841⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3877,Z7414,(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1410 u92 92),(R Z4908 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2226 107),Z5590,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),Z6628,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z559,(R (R Z4170 u78 78) u112 112),Z7533,Z559⟩,⟨Z1585,(R Z5049 u112 112),Z1585,Z1585⟩,⟨(R u109 Z2363 109),(R Z5791 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3203,Z6833,Z3203,Z3203⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z4704 u112 112),Z7725,(R (R Z931 u84 84) u86 86)⟩,⟨Z1850,(R Z5162 u78 78),Z1850,Z1850⟩,⟨Z2628,Z6007,Z2628,Z2628⟩,⟨Z3452,Z6967,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7198,(R u65 Z127 65)⟩,⟨Z1311,(R (R Z4844 u72 72) u112 112),Z1311,Z1311⟩,⟨Z2053,(R (R Z5303 u112 112) u120 120),Z2053,Z2053⟩,⟨(R u49 Z2902 49),Z6418,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z360,(R Z3982 u72 72),Z7442,Z360⟩,⟨(R Z1439 u32 32),Z4930,(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u43 Z2243 43),(R Z5633 u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3078,Z6714,Z3078,Z3078⟩⟩,⟨⟨(R u45 Z627 45),Z4220,Z7580,(R u45 Z627 45)⟩,⟨(R u87 Z1609 87),(R (R Z5068 u78 78) u112 112),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2506 113),(R Z5829 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3241,Z6858,Z3241,Z3241⟩⟩,⟨⟨Z992,(R Z4740 u72 72),(R Z7745 u92 92),Z992⟩,⟨Z1882,(R Z5181 u78 78),Z1882,Z1882⟩,⟨(R (R Z2679 u84 84) u120 120),Z6072,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3505,(R Z6997 u92 92),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7029,(R u65 Z21 65)⟩,⟨(R u22 Z1103 22),(R (R (R Z4764 u72 72) u78 78) u120 120),Z7776,(R u22 Z1103 22)⟩,⟨Z1956,(R Z5207 u84 84),Z1956,Z1956⟩,⟨(R u22 Z2749 22),Z6168,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3821,(R Z7251 u92 92),(R (R Z190 u72 72) u84 84)⟩,⟨Z1333,(R Z4874 u72 72),Z1333,Z1333⟩,⟨(R (R (R Z2100 u72 72) u112 112) u120 120),(R (R Z5359 u84 84) u120 120),(R (R (R Z2100 u72 72) u112 112) u120 120),(R (R (R Z2100 u72 72) u112 112) u120 120)⟩,⟨Z2976,(R Z6534 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z478,(R Z4042 u72 72),Z7466,Z478⟩,⟨Z1507,(R Z4998 u120 120),Z1507,Z1507⟩,⟨(R u45 Z2312 45),Z5685,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3139 109),Z6782,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z774 u80 80),Z4460,Z7618,(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5121 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),(R Z5857 u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u96 Z3297 96),Z6908,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3610,Z7091,(R u1 Z38 1)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z4783 u72 72),Z7804,(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1988,Z5255,Z1988,Z1988⟩,⟨Z2793,(R Z6310 u92 92),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z239 65),Z3858,Z7398,(R u65 Z239 65)⟩,⟨Z1361,(R (R (R Z4894 u72 72) u112 112) u120 120),Z1361,Z1361⟩,⟨Z2201,(R (R Z5404 u84 84) u120 120),Z2201,Z2201⟩,⟨Z2996,Z6584,Z2996,Z2996⟩⟩,⟨⟨(R Z511 u78 78),(R Z4140 u78 78),Z7497,(R Z511 u78 78)⟩,⟨(R u22 Z1536 22),Z5034,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨Z2329,Z5737,Z2329,Z2329⟩,⟨Z3183,Z6803,Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4654 u112 112),Z7697,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,(R Z5140 u78 78),Z1781,Z1781⟩,⟨Z2574,Z5954,Z2574,Z2574⟩,⟨Z3357,(R Z6949 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,Z7144,(R u65 Z70 65)⟩,⟨Z1286,(R Z4830 u72 72),Z7852,Z1286⟩,⟨Z2032,Z5284,Z2032,Z2032⟩,⟨Z2846,(R Z6364 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R Z321 u23 23),Z3881,Z7418,(R Z321 u23 23)⟩,⟨Z1417,(R Z4914 u78 78),Z1417,Z1417⟩,⟨(R u107 Z2230 107),(R Z5603 u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),Z6674,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z579,(R Z4178 u78 78),Z7537,Z579⟩,⟨(R (R Z1594 u23 23) u32 32),(R Z5053 u120 120),(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5798 u120 120),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3207,(R Z6843 u92 92),Z3207,Z3207⟩⟩,⟨⟨Z936,(R Z4712 u120 120),Z7732,Z936⟩,⟨Z1858,(R (R Z5167 u78 78) u112 112),Z1858,Z1858⟩,⟨Z2648,Z6020,Z2648,Z2648⟩,⟨Z3458,Z6983,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7206,Z141⟩,⟨Z1315,(R Z4848 u72 72),Z1315,Z1315⟩,⟨Z2057,(R Z5307 u120 120),Z2057,Z2057⟩,⟨(R u113 Z2937 113),Z6428,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4000 u72 72),(R Z7447 u92 92),(R u16 Z368 16)⟩,⟨Z1471,Z4934,Z1471,Z1471⟩,⟨(R u43 Z2247 43),(R Z5645 u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3089,(R Z6721 u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u109 Z659 109),(R Z4238 u120 120),Z7587,(R u109 Z659 109)⟩,⟨(R u87 Z1613 87),(R Z5072 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2510 113),(R Z5833 u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3261,Z6871,Z3261,Z3261⟩⟩,⟨⟨Z999,(R Z4745 u72 72),(R Z7754 u92 92),Z999⟩,⟨Z1887,(R (R Z5185 u78 78) u112 112),Z1887,Z1887⟩,⟨(R u49 Z2688 49),Z6088,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3519,Z7001,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,Z7036,(R u65 Z25 65)⟩,⟨(R u22 Z1113 22),(R (R Z4768 u72 72) u84 84),Z7783,(R u22 Z1113 22)⟩,⟨Z1967,Z5241,Z1967,Z1967⟩,⟨Z2768,Z6182,Z2768,Z2768⟩⟩,⟨⟨Z194,Z3826,Z7257,Z194⟩,⟨Z1341,(R (R Z4879 u72 72) u120 120),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5366 u84 84),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2984,(R Z6550 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z488,(R Z4050 u78 78),Z7475,Z488⟩,⟨Z1514,Z5004,Z1514,Z1514⟩,⟨(R u109 Z2316 109),(R Z5694 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3147 109),Z6787,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4494 u112 112),Z7625,(R u16 Z779 16)⟩,⟨Z1754,(R Z5125 u78 78),Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z5861,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3318,Z6932,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7103,(R u1 Z42 1)⟩,⟨(R u87 Z1187 87),(R (R Z4790 u72 72) u84 84),Z7819,(R u87 Z1187 87)⟩,⟨Z1992,Z5260,Z1992,Z1992⟩,⟨(R Z2810 u23 23),Z6318,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z262,Z3862,Z7403,Z262⟩,⟨Z1369,(R (R Z4898 u72 72) u120 120),Z1369,Z1369⟩,⟨Z2205,(R (R Z5410 u84 84) u112 112),Z2205,Z2205⟩,⟨(R u43 Z3002 43),Z6594,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4148 u78 78),(R Z7522 u92 92),(R u107 Z545 107)⟩,⟨(R Z1542 u32 32),(R Z5038 u120 120),(R Z1542 u32 32),(R Z1542 u32 32)⟩,⟨(R u45 Z2333 45),(R Z5745 u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3191,Z6809,Z3191,Z3191⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4684,Z7704,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),(R Z5145 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),Z5978,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3382,Z6955,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,Z7169,(R u1 Z91 1)⟩,⟨Z1302,(R (R Z4834 u72 72) u120 120),Z1302,Z1302⟩,⟨Z2044,Z5291,Z2044,Z2044⟩,⟨Z2854,Z6384,Z2854,Z2854⟩⟩,⟨⟨(R u87 Z343 87),Z3885,Z7422,(R u87 Z343 87)⟩,⟨Z1427,(R Z4918 u78 78),Z1427,Z1427⟩,⟨(R u107 Z2235 107),Z5607,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3065,Z6686,Z3065,Z3065⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4186 u78 78),Z7552,(R (R Z612 u80 80) u92 92)⟩,⟨(R u96 Z1601 96),(R (R Z5057 u78 78) u84 84),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5809 u112 112),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3211,Z6848,Z3211,Z3211⟩⟩,⟨⟨Z960,Z4724,(R Z7736 u92 92),Z960⟩,⟨Z1869,(R Z5172 u78 78),Z1869,Z1869⟩,⟨Z2652,Z6046,Z2652,Z2652⟩,⟨Z3489,Z6988,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z160,Z3765,Z7218,Z160⟩,⟨Z1319,(R Z4853 u72 72),Z1319,Z1319⟩,⟨Z2061,Z5311,Z2061,Z2061⟩,⟨Z2949,Z6438,Z2949,Z2949⟩⟩,⟨⟨(R u65 Z434 65),(R Z4008 u72 72),(R Z7451 u92 92),(R u65 Z434 65)⟩,⟨Z1491,(R Z4946 u84 84),Z1491,Z1491⟩,⟨(R u43 Z2252 43),(R Z5649 u120 120),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3099,Z6727,Z3099,Z3099⟩⟩,⟨⟨(R Z665 u78 78),Z4248,(R Z7593 u92 92),(R Z665 u78 78)⟩,⟨Z1617,(R (R Z5079 u78 78) u84 84),Z1617,Z1617⟩,⟨(R u113 Z2515 113),(R Z5845 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3265,Z6883,Z3265,Z3265⟩⟩,⟨⟨Z1009,(R Z4749 u72 72),(R Z7759 u92 92),Z1009⟩,⟨(R u45 Z1892 45),(R (R Z5189 u78 78) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),Z6110,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3528,Z7005,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,Z7012,(R u1 Z5 1)⟩,⟨(R Z1068 u23 23),(R (R Z4756 u72 72) u78 78),(R Z7768 u92 92),(R Z1068 u23 23)⟩,⟨(R u109 Z1925 109),(R Z5196 u84 84),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2725 113),(R Z6132 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z165,Z3793,Z7240,Z165⟩,⟨Z1324,(R Z4858 u72 72),Z1324,Z1324⟩,⟨Z2066,(R (R Z5347 u84 84) u112 112),Z2066,Z2066⟩,⟨Z2962,Z6498,Z2962,Z2962⟩⟩,⟨⟨Z455,(R Z4028 u72 72),Z7457,Z455⟩,⟨Z1498,(R Z4986 u112 112),Z1498,Z1498⟩,⟨(R u107 Z2277 107),(R Z5658 u112 112),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3104 u92 92),Z6751,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z696,(R (R Z4296 u84 84) u112 112),Z7600,Z696⟩,⟨(R u96 (R u88 Z1666 88) 96),(R (R Z5085 u78 78) u84 84),(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,⟨(R u113 Z2520 113),Z5850,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3272,Z6896,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,Z7073,(R u65 Z30 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z4776 u72 72),Z7789,(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1979,Z5247,Z1979,Z1979⟩,⟨(R (R Z2784 u86 86) u120 120),Z6218,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3831,Z7270,(R u65 Z225 65)⟩,⟨Z1352,(R Z4886 u72 72),Z1352,Z1352⟩,⟨Z2176,(R Z5387 u84 84),Z2176,Z2176⟩,⟨Z2989,(R Z6568 u92 92),Z2989,Z2989⟩⟩,⟨⟨Z501,(R Z4108 u120 120),Z7480,Z501⟩,⟨Z1519,Z5010,Z1519,Z1519⟩,⟨(R u109 Z2322 109),(R Z5704 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3169,Z6795,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z788 16),(R Z4536 u112 112),(R Z7688 u92 92),(R u16 Z788 16)⟩,⟨Z1771,(R Z5132 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2552 113),(R Z5866 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3325,Z6938,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R Z7128 u92 92),(R u65 Z63 65)⟩,⟨Z1255,(R (R (R Z4795 u72 72) u84 84) u120 120),Z7838,Z1255⟩,⟨Z1999,Z5265,Z1999,Z1999⟩,⟨(R u87 Z2832 87),Z6334,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3874,Z7410,(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1407 u92 92),(R Z4903 u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2216 43),(R Z5415 u84 84),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3031 107),Z6614,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4164 u78 78),(R Z7528 u92 92),(R u107 Z556 107)⟩,⟨(R (R Z1570 u78 78) u86 86),Z5046,(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u45 Z2339 45),Z5750,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3198,Z6817,Z3198,Z3198⟩⟩,⟨⟨Z907,(R Z4698 u112 112),Z7711,Z907⟩,⟨Z1837,(R Z5159 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6000,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3417,Z6963,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R Z7192 u92 92),(R u65 Z118 65)⟩,⟨Z1308,(R Z4841 u72 72),Z1308,Z1308⟩,⟨Z2050,(R Z5299 u120 120),Z2050,Z2050⟩,⟨(R Z2866 u24 24),(R Z6412 u92 92),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z3978 u72 72) u78 78),Z7439,(R u16 Z355 16)⟩,⟨(R Z1435 u32 32),Z4925,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u107 Z2240 107),Z5623,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3075,Z6708,Z3075,Z3075⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4208,Z7561,(R (R Z617 u80 80) u92 92)⟩,⟨(R u96 (R u87 Z1606 87) 96),(R Z5065 u78 78),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨(R u49 Z2495 49),(R Z5823 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3236,Z6853,Z3236,Z3236⟩⟩,⟨⟨Z982,(R (R Z4735 u72 72) u84 84),(R Z7741 u92 92),Z982⟩,⟨Z1877,(R (R Z5178 u78 78) u112 112),Z1877,Z1877⟩,⟨(R Z2675 u120 120),(R Z6064 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3500,(R Z6994 u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,Z7023,(R u1 Z18 1)⟩,⟨(R u22 Z1100 22),(R (R Z4761 u72 72) u78 78),Z7772,(R u22 Z1100 22)⟩,⟨Z1943,(R (R Z5203 u84 84) u112 112),Z1943,Z1943⟩,⟨(R u22 Z2738 22),Z6154,(R u22 Z2738 22),(R u22 Z2738 22)⟩⟩,⟨⟨Z182,Z3811,Z7247,Z182⟩,⟨Z1328,(R (R Z4871 u72 72) u112 112),Z1328,Z1328⟩,⟨Z2076,(R Z5352 u84 84),Z2076,Z2076⟩,⟨Z2972,Z6518,Z2972,Z2972⟩⟩,⟨⟨Z472,(R (R Z4036 u72 72) u120 120),Z7463,Z472⟩,⟨Z1503,Z4994,Z1503,Z1503⟩,⟨(R u45 Z2301 45),(R Z5675 u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3121 45),Z6763,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z761,(R Z4450 u112 112),Z7607,Z761⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5116 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5854 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3281,Z6903,Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z35,Z3601,Z7081,Z35⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z4780 u72 72) u120 120),Z7793,(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1984,Z5252,Z1984,Z1984⟩,⟨Z2789,Z6300,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z232 65),Z3847,Z7288,(R u65 Z232 65)⟩,⟨(R Z1356 u92 92),(R Z4891 u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2196,(R (R Z5398 u84 84) u112 112),Z2196,Z2196⟩,⟨Z2993,Z6578,Z2993,Z2993⟩⟩,⟨⟨(R Z508 u78 78),(R Z4124 u78 78),Z7488,(R Z508 u78 78)⟩,⟨(R u22 Z1527 22),(R Z5025 u120 120),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u109 Z2326 109),Z5726,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3180,Z6800,Z3180,Z3180⟩⟩,⟨⟨(R (R u16 Z798 16) u32 32),(R Z4632 u112 112),(R Z7693 u92 92),(R (R u16 Z798 16) u32 32)⟩,⟨Z1777,(R Z5136 u78 78),Z1777,Z1777⟩,⟨(R u113 Z2556 113),(R Z5870 u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3352,Z6943,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,Z7140,(R u65 Z67 65)⟩,⟨Z1281,(R Z4826 u72 72),Z7845,Z1281⟩,⟨Z2018,(R Z5280 u112 112),Z2018,Z2018⟩,⟨Z2842,Z6348,Z2842,Z2842⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3878,Z7415,(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R Z1411 u92 92),(R Z4909 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2227 107),(R Z5593 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3041 107),Z6638,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z565,(R (R Z4172 u78 78) u112 112),Z7534,Z565⟩,⟨Z1588,(R Z5050 u112 112),Z1588,Z1588⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5792 u120 120),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3204,(R Z6839 u92 92),Z3204,Z3204⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4706 u112 112),Z7726,(R (R Z932 u84 84) u86 86)⟩,⟨Z1851,(R Z5163 u78 78),Z1851,Z1851⟩,⟨Z2645,Z6008,Z2645,Z2645⟩,⟨Z3454,Z6968,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,Z7200,(R u65 Z128 65)⟩,⟨Z1312,(R (R Z4845 u72 72) u120 120),Z1312,Z1312⟩,⟨Z2054,(R Z5304 u112 112),Z2054,Z2054⟩,⟨(R u113 Z2924 113),Z6420,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z362 16),(R Z3983 u72 72),Z7443,(R u16 Z362 16)⟩,⟨Z1466,Z4931,Z1466,Z1466⟩,⟨(R u43 Z2244 43),(R Z5638 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3079,Z6716,Z3079,Z3079⟩⟩,⟨⟨(R u45 Z628 45),Z4224,Z7583,(R u45 Z628 45)⟩,⟨Z1610,(R (R Z5069 u78 78) u120 120),Z1610,Z1610⟩,⟨(R u113 Z2507 113),(R Z5830 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3252,Z6863,Z3252,Z3252⟩⟩,⟨⟨Z993,(R Z4742 u72 72),(R Z7746 u92 92),Z993⟩,⟨Z1884,(R Z5182 u78 78),Z1884,Z1884⟩,⟨(R (R Z2680 u84 84) u120 120),Z6074,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3506,(R Z6998 u92 92),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,Z7030,(R u65 Z22 65)⟩,⟨(R u22 Z1104 22),(R (R Z4765 u72 72) u78 78),Z7778,(R u22 Z1104 22)⟩,⟨Z1959,Z5236,Z1959,Z1959⟩,⟨(R u22 Z2750 22),Z6174,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z191 u84 84),Z3822,(R Z7253 u92 92),(R Z191 u84 84)⟩,⟨Z1338,(R Z4875 u72 72),Z1338,Z1338⟩,⟨(R (R (R Z2101 u72 72) u112 112) u120 120),(R Z5360 u84 84),(R (R (R Z2101 u72 72) u112 112) u120 120),(R (R (R Z2101 u72 72) u112 112) u120 120)⟩,⟨Z2978,(R Z6536 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z480,(R Z4044 u72 72),Z7467,Z480⟩,⟨Z1509,Z4999,Z1509,Z1509⟩,⟨(R u109 Z2313 109),Z5686,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3141 109),(R Z6783 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z775 u80 80),Z4462,Z7619,(R Z775 u80 80)⟩,⟨Z1731,(R (R Z5122 u78 78) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R Z5858 u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u96 Z3303 96),Z6912,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3612,(R Z7097 u92 92),(R u1 Z39 1)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z4786 u72 72) u84 84),Z7808,(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1989,Z5256,Z1989,Z1989⟩,⟨Z2795,(R Z6312 u92 92),Z2795,Z2795⟩⟩,⟨⟨Z244,Z3859,Z7400,Z244⟩,⟨Z1362,(R (R Z4895 u72 72) u112 112),Z1362,Z1362⟩,⟨Z2202,(R Z5405 u84 84),Z2202,Z2202⟩,⟨Z2997,Z6586,Z2997,Z2997⟩⟩,⟨⟨(R u43 Z522 43),(R Z4142 u78 78),Z7500,(R u43 Z522 43)⟩,⟨(R u22 Z1537 22),Z5035,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2330 45),(R Z5738 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3184,Z6805,Z3184,Z3184⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4656 u112 112),Z7700,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,(R Z5142 u78 78),Z1782,Z1782⟩,⟨(R u49 Z2576 49),Z5956,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3359,Z6950,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,Z7158,(R u65 Z71 65)⟩,⟨Z1292,(R Z4831 u72 72),Z1292,Z1292⟩,⟨Z2038,Z5286,Z2038,Z2038⟩,⟨Z2848,Z6366,Z2848,Z2848⟩⟩,⟨⟨(R Z323 u23 23),Z3882,Z7419,(R Z323 u23 23)⟩,⟨Z1421,(R Z4915 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2232 107),(R Z5604 u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3047,Z6676,Z3047,Z3047⟩⟩,⟨⟨(R u16 Z582 16),(R Z4180 u78 78),Z7538,(R u16 Z582 16)⟩,⟨(R (R Z1597 u23 23) u32 32),Z5054,(R (R Z1597 u23 23) u32 32),(R (R Z1597 u23 23) u32 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5802 u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3208,(R Z6844 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R Z957 u23 23),(R Z4716 u120 120),(R Z7733 u92 92),(R Z957 u23 23)⟩,⟨Z1862,(R (R Z5168 u78 78) u120 120),Z1862,Z1862⟩,⟨Z2649,Z6032,Z2649,Z2649⟩,⟨Z3465,Z6984,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z151,Z3761,Z7211,Z151⟩,⟨Z1316,(R Z4850 u72 72),Z1316,Z1316⟩,⟨Z2058,(R Z5308 u120 120),Z2058,Z2058⟩,⟨Z2942,Z6430,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z371 16),(R Z4002 u72 72),(R Z7448 u92 92),(R u16 Z371 16)⟩,⟨Z1477,Z4935,Z1477,Z1477⟩,⟨(R u43 Z2248 43),(R Z5646 u112 112),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3090,Z6722,Z3090,Z3090⟩⟩,⟨⟨(R u109 Z660 109),(R Z4240 u120 120),(R Z7588 u92 92),(R u109 Z660 109)⟩,⟨Z1614,(R (R Z5075 u78 78) u84 84),Z1614,Z1614⟩,⟨(R u113 Z2511 113),(R Z5834 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3262,Z6872,Z3262,Z3262⟩⟩,⟨⟨Z1003,(R (R Z4746 u72 72) u112 112),(R Z7755 u92 92),Z1003⟩,⟨Z1888,(R (R Z5186 u78 78) u112 112),Z1888,Z1888⟩,⟨(R u49 Z2694 49),Z6094,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3521,Z7002,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z7051,(R u65 Z26 65)⟩,⟨(R u22 Z1114 22),(R Z4771 u72 72),Z7784,(R u22 Z1114 22)⟩,⟨Z1969,(R Z5242 u112 112),Z1969,Z1969⟩,⟨Z2777,(R Z6194 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z195 1),Z3827,Z7260,(R u1 Z195 1)⟩,⟨Z1342,(R Z4881 u72 72),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5368 u84 84) u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2985,(R Z6552 u92 92),Z2985,Z2985⟩⟩,⟨⟨Z489,(R Z4052 u78 78),Z7476,Z489⟩,⟨Z1515,Z5005,Z1515,Z1515⟩,⟨(R u109 Z2317 109),(R (R Z5698 u112 112) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3150 109),Z6788,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4496 u112 112),Z7626,(R u16 Z781 16)⟩,⟨Z1755,(R Z5126 u78 78),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z5862,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3319,Z6933,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,Z7106,(R u1 Z43 1)⟩,⟨(R u87 Z1190 87),(R (R Z4791 u72 72) u84 84),Z7829,(R u87 Z1190 87)⟩,⟨Z1993,Z5261,Z1993,Z1993⟩,⟨(R Z2813 u23 23),Z6320,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u22 Z263 22),Z3863,Z7405,(R u22 Z263 22)⟩,⟨Z1371,(R (R Z4899 u72 72) u120 120),Z1371,Z1371⟩,⟨Z2206,(R (R Z5411 u84 84) u112 112),Z2206,Z2206⟩,⟨(R u43 Z3005 43),Z6598,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4154 u78 78),(R Z7523 u92 92),(R u107 Z547 107)⟩,⟨(R u96 Z1546 96),(R Z5042 u112 112),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u45 Z2335 45),(R Z5746 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3193,Z6810,Z3193,Z3193⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4688,Z7706,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),(R Z5146 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z5986,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3388,Z6958,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z7172,(R u1 Z100 1)⟩,⟨Z1304,(R Z4835 u72 72),Z1304,Z1304⟩,⟨Z2046,(R Z5293 u112 112),Z2046,Z2046⟩,⟨Z2857,Z6386,Z2857,Z2857⟩⟩,⟨⟨(R u87 Z345 87),Z3886,(R Z7434 u92 92),(R u87 Z345 87)⟩,⟨Z1428,(R Z4919 u78 78),Z1428,Z1428⟩,⟨(R u107 Z2236 107),Z5618,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3067,Z6690,Z3067,Z3067⟩⟩,⟨⟨(R Z613 u80 80),(R Z4188 u78 78),Z7553,(R Z613 u80 80)⟩,⟨(R u96 Z1602 96),(R Z5060 u78 78),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u16 Z2455 16),(R Z5810 u112 112),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3220,Z6849,Z3220,Z3220⟩⟩,⟨⟨(R Z962 u23 23),Z4728,(R Z7737 u92 92),(R Z962 u23 23)⟩,⟨Z1870,(R (R Z5173 u78 78) u112 112),Z1870,Z1870⟩,⟨Z2653,Z6050,Z2653,Z2653⟩,⟨Z3493,Z6990,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z161,Z3767,Z7225,Z161⟩,⟨Z1320,(R (R Z4854 u72 72) u112 112),Z1320,Z1320⟩,⟨Z2062,Z5312,Z2062,Z2062⟩,⟨Z2956,Z6440,Z2956,Z2956⟩⟩,⟨⟨(R u65 Z437 65),(R Z4020 u72 72),(R Z7452 u92 92),(R u65 Z437 65)⟩,⟨Z1493,(R (R Z4947 u84 84) u112 112),Z1493,Z1493⟩,⟨(R u107 Z2270 107),Z5650,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3100 u92 92),Z6730,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u16 Z682 16),Z4252,(R Z7595 u92 92),(R u16 Z682 16)⟩,⟨(R u87 Z1618 87),(R (R Z5080 u78 78) u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2516 113),(R Z5846 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3266,Z6886,Z3266,Z3266⟩⟩,⟨⟨(R Z1012 u24 24),(R Z4750 u72 72),(R Z7761 u92 92),(R Z1012 u24 24)⟩,⟨(R u45 Z1905 45),(R Z5190 u78 78),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2714 113),Z6112,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3530,Z7006,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3559,Z7015,(R u1 Z8 1)⟩,⟨(R u87 Z1082 87),(R (R Z4757 u72 72) u78 78),Z7769,(R u87 Z1082 87)⟩,⟨(R u109 Z1930 109),(R Z5197 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),Z6134,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z166,Z3794,Z7242,Z166⟩,⟨Z1325,(R Z4868 u72 72),Z1325,Z1325⟩,⟨Z2067,(R (R Z5348 u84 84) u120 120),Z2067,Z2067⟩,⟨Z2965,Z6504,Z2965,Z2965⟩⟩,⟨⟨Z459,(R (R Z4030 u72 72) u112 112),Z7458,Z459⟩,⟨Z1499,(R Z4987 u120 120),Z1499,Z1499⟩,⟨(R u107 Z2278 107),(R Z5659 u120 120),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3105,Z6755,Z3105,Z3105⟩⟩,⟨⟨Z724,(R Z4310 u84 84),Z7601,Z724⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),(R (R Z5086 u78 78) u84 84),(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨(R u113 Z2521 113),Z5851,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3275,Z6897,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z7076,(R u65 Z31 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z4777 u72 72),Z7790,(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1981,Z5249,Z1981,Z1981⟩,⟨(R Z2785 u86 86),Z6230,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3842,Z7279,(R u65 Z226 65)⟩,⟨Z1353,(R Z4887 u72 72),Z1353,Z1353⟩,⟨Z2177,(R (R Z5392 u84 84) u112 112),Z2177,Z2177⟩,⟨Z2990,Z6570,Z2990,Z2990⟩⟩,⟨⟨Z505,Z4116,Z7483,Z505⟩,⟨(R u22 Z1524 22),Z5021,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u109 Z2323 109),Z5705,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3171,(R Z6796 u92 92),Z3171,Z3171⟩⟩,⟨⟨(R u16 Z790 16),(R Z4538 u120 120),(R Z7689 u92 92),(R u16 Z790 16)⟩,⟨Z1772,(R (R Z5133 u78 78) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R Z5867 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3326,Z6940,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,(R Z7129 u92 92),(R u65 Z64 65)⟩,⟨Z1275,(R (R Z4796 u72 72) u84 84),Z7839,Z1275⟩,⟨Z2006,Z5266,Z2006,Z2006⟩,⟨(R u87 Z2833 87),Z6336,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3875,Z7412,(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1408 u92 92),(R Z4904 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2222 43),(R Z5416 u84 84),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3033 107),Z6616,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4166 u78 78),(R Z7530 u92 92),(R u107 Z557 107)⟩,⟨Z1572,(R (R Z5047 u112 112) u120 120),Z1572,Z1572⟩,⟨(R u109 Z2360 109),Z5751,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3199,(R Z6829 u92 92),Z3199,Z3199⟩⟩,⟨⟨Z929,(R Z4700 u112 112),Z7722,Z929⟩,⟨Z1840,(R (R Z5160 u78 78) u112 112),Z1840,Z1840⟩,⟨(R u113 Z2616 113),Z6005,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3418,Z6965,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,Z7193,(R u65 Z125 65)⟩,⟨Z1309,(R Z4842 u72 72),Z1309,Z1309⟩,⟨Z2051,Z5300,Z2051,Z2051⟩,⟨Z2893,Z6414,Z2893,Z2893⟩⟩,⟨⟨Z357,(R (R Z3980 u72 72) u78 78),Z7440,Z357⟩,⟨(R Z1436 u32 32),Z4926,(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u107 Z2241 107),(R Z5627 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3076,Z6710,Z3076,Z3076⟩⟩,⟨⟨Z618,Z4210,(R Z7578 u92 92),Z618⟩,⟨(R u96 (R u87 Z1607 87) 96),(R Z5066 u78 78),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R u49 Z2496 49),Z5827,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3237,Z6855,Z3237,Z3237⟩⟩,⟨⟨(R Z986 u84 84),(R Z4738 u72 72),(R Z7743 u92 92),(R Z986 u84 84)⟩,⟨Z1879,(R (R Z5179 u78 78) u120 120),Z1879,Z1879⟩,⟨(R (R Z2676 u84 84) u120 120),Z6066,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3501,(R Z6995 u92 92),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z7026,(R u65 Z19 65)⟩,⟨(R u22 Z1101 22),(R (R Z4762 u72 72) u78 78),Z7774,(R u22 Z1101 22)⟩,⟨Z1944,(R (R Z5204 u84 84) u120 120),Z1944,Z1944⟩,⟨(R u22 Z2743 22),Z6156,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3818,(R Z7248 u92 92),(R (R Z188 u72 72) u84 84)⟩,⟨Z1330,(R (R Z4872 u72 72) u120 120),Z1330,Z1330⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z5356 u84 84),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2973,Z6524,Z2973,Z2973⟩⟩,⟨⟨Z475,(R Z4038 u72 72),Z7464,Z475⟩,⟨Z1504,Z4996,Z1504,Z1504⟩,⟨(R u45 Z2309 45),Z5678,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3134 109),Z6779,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4452 u112 112),Z7608,(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5118 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),(R Z5855 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3291,Z6906,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3608,(R Z7085 u92 92),(R u1 Z36 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z4781 u72 72),Z7795,(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1985,(R Z5253 u112 112),Z1985,Z1985⟩,⟨Z2790,Z6306,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z233 65),Z3848,Z7289,(R u65 Z233 65)⟩,⟨(R Z1359 u92 92),(R Z4892 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2197,(R (R Z5399 u84 84) u120 120),Z2197,Z2197⟩,⟨Z2994,Z6580,Z2994,Z2994⟩⟩,⟨⟨Z509,(R (R Z4128 u78 78) u84 84),(R Z7491 u92 92),Z509⟩,⟨(R u22 Z1528 22),(R Z5031 u112 112),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2327 109),(R Z5727 u112 112),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3181,Z6801,Z3181,Z3181⟩⟩,⟨⟨(R (R u16 Z802 16) u32 32),(R Z4636 u120 120),(R Z7695 u92 92),(R (R u16 Z802 16) u32 32)⟩,⟨Z1779,(R Z5137 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2557 113),(R Z5871 u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3353,Z6944,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,Z7141,(R u65 Z68 65)⟩,⟨Z1283,(R Z4827 u72 72),Z7848,Z1283⟩,⟨Z2020,(R Z5281 u120 120),Z2020,Z2020⟩,⟨Z2843,Z6350,Z2843,Z2843⟩⟩,⟨⟨Z300,Z3879,Z7416,Z300⟩,⟨Z1415,(R Z4910 u78 78),Z1415,Z1415⟩,⟨(R u107 Z2228 107),(R Z5594 u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),Z6650,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4174 u78 78) u120 120),Z7535,(R u16 Z576 16)⟩,⟨Z1591,(R Z5051 u120 120),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5793,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3205,(R Z6840 u92 92),Z3205,Z3205⟩⟩,⟨⟨(R Z933 u84 84),(R Z4708 u112 112),Z7728,(R Z933 u84 84)⟩,⟨Z1853,(R Z5164 u78 78),Z1853,Z1853⟩,⟨Z2646,Z6012,Z2646,Z2646⟩,⟨Z3455,Z6970,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z7201,(R u65 Z130 65)⟩,⟨Z1313,(R Z4846 u72 72),Z1313,Z1313⟩,⟨Z2055,(R Z5305 u112 112),Z2055,Z2055⟩,⟨(R u113 Z2928 113),Z6422,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z364 16),(R Z3984 u72 72),(R Z7444 u92 92),(R u16 Z364 16)⟩,⟨Z1467,(R Z4932 u112 112),Z1467,Z1467⟩,⟨(R u43 Z2245 43),(R (R Z5643 u112 112) u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3080,Z6718,Z3080,Z3080⟩⟩,⟨⟨(R u45 Z634 45),(R Z4234 u112 112),Z7584,(R u45 Z634 45)⟩,⟨Z1611,(R Z5070 u78 78),Z1611,Z1611⟩,⟨(R u113 Z2508 113),(R Z5831 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3258,Z6869,Z3258,Z3258⟩⟩,⟨⟨Z997,(R Z4743 u72 72),(R Z7747 u92 92),Z997⟩,⟨Z1885,(R (R (R Z5183 u78 78) u112 112) u120 120),Z1885,Z1885⟩,⟨Z2681,Z6082,Z2681,Z2681⟩,⟨Z3510,(R Z6999 u92 92),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,Z7031,(R u65 Z23 65)⟩,⟨(R u22 Z1105 22),(R (R Z4766 u72 72) u78 78),Z7781,(R u22 Z1105 22)⟩,⟨Z1962,Z5239,Z1962,Z1962⟩,⟨(R u22 Z2754 22),Z6176,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3823,(R Z7255 u92 92),(R (R Z192 u72 72) u84 84)⟩,⟨Z1339,(R Z4876 u72 72),Z1339,Z1339⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5362 u84 84),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2979,(R Z6540 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z483,(R Z4046 u72 72),Z7468,Z483⟩,⟨Z1510,Z5001,Z1510,Z1510⟩,⟨(R u109 Z2314 109),(R Z5688 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3143 109),Z6784,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z776,Z4464,Z7622,Z776⟩,⟨Z1742,(R (R Z5123 u78 78) u120 120),Z1742,Z1742⟩,⟨(R u49 Z2529 49),(R Z5859 u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3311 u112 112) u120 120),Z6915,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z7098,(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z4787 u72 72) u84 84),Z7814,(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1990,Z5257,Z1990,Z1990⟩,⟨Z2801,Z6314,Z2801,Z2801⟩⟩,⟨⟨Z247,Z3860,(R Z7401 u92 92),Z247⟩,⟨Z1365,(R (R Z4896 u72 72) u112 112),Z1365,Z1365⟩,⟨Z2203,(R (R (R Z5408 u84 84) u112 112) u120 120),Z2203,Z2203⟩,⟨Z2998,Z6588,Z2998,Z2998⟩⟩,⟨⟨(R u43 Z531 43),(R Z4144 u78 78),Z7513,(R u43 Z531 43)⟩,⟨Z1538,Z5036,Z1538,Z1538⟩,⟨(R u45 Z2331 45),(R (R Z5743 u112 112) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3186,Z6807,Z3186,Z3186⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4674 u112 112),Z7701,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,(R (R Z5143 u78 78) u112 112),Z1784,Z1784⟩,⟨(R u49 Z2579 49),Z5962,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3373,Z6953,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3683,Z7163,Z87⟩,⟨Z1293,(R Z4832 u72 72),Z1293,Z1293⟩,⟨Z2041,(R Z5287 u112 112),Z2041,Z2041⟩,⟨Z2851,Z6368,Z2851,Z2851⟩⟩,⟨⟨(R u87 Z340 87),Z3883,Z7420,(R u87 Z340 87)⟩,⟨Z1422,(R (R Z4916 u78 78) u112 112),Z1422,Z1422⟩,⟨(R u107 Z2233 107),Z5605,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3052,Z6680,Z3052,Z3052⟩⟩,⟨⟨Z593,(R Z4182 u78 78),Z7542,Z593⟩,⟨(R u96 Z1599 96),Z5055,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5807 u112 112) u120 120),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3209,(R Z6845 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R Z958 u23 23),(R Z4718 u120 120),(R Z7734 u92 92),(R Z958 u23 23)⟩,⟨Z1863,(R Z5170 u78 78),Z1863,Z1863⟩,⟨Z2650,Z6034,Z2650,Z2650⟩,⟨Z3472,Z6986,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z7216,Z158⟩,⟨Z1317,(R Z4851 u72 72),Z1317,Z1317⟩,⟨Z2059,(R Z5309 u120 120),Z2059,Z2059⟩,⟨Z2946,Z6434,Z2946,Z2946⟩⟩,⟨⟨(R Z376 u24 24),(R Z4004 u72 72),(R Z7449 u92 92),(R Z376 u24 24)⟩,⟨Z1489,Z4936,Z1489,Z1489⟩,⟨(R u43 Z2249 43),(R Z5647 u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3092,Z6723,Z3092,Z3092⟩⟩,⟨⟨(R u109 Z663 109),Z4244,(R Z7590 u92 92),(R u109 Z663 109)⟩,⟨(R u87 Z1615 87),(R (R Z5076 u78 78) u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2512 113),(R Z5838 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3263,Z6873,Z3263,Z3263⟩⟩,⟨⟨Z1004,(R (R Z4747 u72 72) u120 120),(R Z7757 u92 92),Z1004⟩,⟨Z1889,(R (R Z5187 u78 78) u120 120),Z1889,Z1889⟩,⟨(R u113 Z2708 113),Z6098,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3522,Z7003,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,Z7068,(R u65 Z27 65)⟩,⟨(R u22 Z1115 22),(R Z4772 u72 72),Z7786,(R u22 Z1115 22)⟩,⟨Z1972,(R Z5243 u120 120),Z1972,Z1972⟩,⟨(R Z2781 u120 120),Z6198,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3828,Z7261,(R u1 Z200 1)⟩,⟨Z1343,(R Z4883 u72 72),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5382 u84 84),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2986,(R Z6554 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z495,Z4070,Z7477,Z495⟩,⟨Z1516,(R Z5007 u112 112),Z1516,Z1516⟩,⟨(R u109 Z2319 109),(R Z5699 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3151 109),Z6789,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 Z782 16),Z4502,Z7627,(R u16 Z782 16)⟩,⟨Z1756,(R Z5127 u78 78),Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R (R Z5863 u112 112) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3320,Z6935,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R Z7118 u92 92),(R u1 Z44 1)⟩,⟨(R u87 Z1193 87),(R (R Z4792 u72 72) u84 84),Z7832,(R u87 Z1193 87)⟩,⟨Z1994,Z5262,Z1994,Z1994⟩,⟨(R u87 Z2828 87),Z6326,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u22 Z267 22),Z3866,Z7406,(R u22 Z267 22)⟩,⟨Z1383,(R (R Z4900 u72 72) u120 120),Z1383,Z1383⟩,⟨(R u43 Z2210 43),(R (R Z5412 u84 84) u120 120),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3009 43),Z6600,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4156 u78 78),(R Z7525 u92 92),(R u107 Z548 107)⟩,⟨(R u96 Z1549 96),(R Z5043 u120 120),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u45 Z2336 45),(R Z5747 u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3195,Z6812,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4692,Z7707,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5147 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),(R Z5990 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3395,Z6960,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,Z7188,(R u65 Z115 65)⟩,⟨Z1305,(R Z4836 u72 72),Z1305,Z1305⟩,⟨Z2047,Z5296,Z2047,Z2047⟩,⟨(R Z2862 u24 24),Z6392,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u87 Z346 87),(R Z3954 u112 112),Z7435,(R u87 Z346 87)⟩,⟨Z1429,(R Z4920 u78 78),Z1429,Z1429⟩,⟨(R u107 Z2237 107),(R Z5620 u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3070,Z6694,Z3070,Z3070⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4202,Z7555,(R (R Z614 u80 80) u92 92)⟩,⟨(R u96 (R u87 Z1603 87) 96),(R Z5061 u78 78),(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨Z2456,Z5815,Z2456,Z2456⟩,⟨Z3232,Z6850,Z3232,Z3232⟩⟩,⟨⟨(R u87 Z979 87),Z4732,(R Z7738 u92 92),(R u87 Z979 87)⟩,⟨Z1873,(R (R Z5174 u78 78) u120 120),Z1873,Z1873⟩,⟨Z2654,Z6052,Z2654,Z2654⟩,⟨Z3495,Z6991,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z162,Z3769,Z7226,Z162⟩,⟨Z1321,(R (R Z4855 u72 72) u120 120),Z1321,Z1321⟩,⟨Z2063,(R Z5341 u84 84),Z2063,Z2063⟩,⟨Z2958,Z6442,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z440 65),(R Z4022 u72 72),Z7453,(R u65 Z440 65)⟩,⟨Z1494,Z4980,Z1494,Z1494⟩,⟨(R u107 Z2271 107),Z5651,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3101 u92 92),Z6739,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4263 u84 84),(R Z7596 u92 92),(R u16 Z683 16)⟩,⟨(R u96 (R u88 Z1653 88) 96),(R (R Z5081 u78 78) u84 84),(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R u113 Z2517 113),(R Z5847 u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3267,Z6888,Z3267,Z3267⟩⟩,⟨⟨Z1042,(R (R Z4751 u72 72) u78 78),(R Z7763 u92 92),Z1042⟩,⟨Z1913,(R Z5191 u78 78),Z1913,Z1913⟩,⟨(R u113 Z2718 113),Z6116,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3531,Z7007,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3563,Z7021,(R u1 Z9 1)⟩,⟨(R u87 Z1083 87),(R (R Z4759 u72 72) u78 78),Z7770,(R u87 Z1083 87)⟩,⟨(R u109 Z1931 109),(R Z5199 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,Z6136,Z2731,Z2731⟩⟩,⟨⟨Z167,Z3799,Z7244,Z167⟩,⟨Z1326,(R Z4869 u72 72),Z1326,Z1326⟩,⟨Z2068,(R Z5349 u84 84),Z2068,Z2068⟩,⟨Z2968,Z6506,Z2968,Z2968⟩⟩,⟨⟨Z466,(R (R Z4032 u72 72) u112 112),Z7459,Z466⟩,⟨Z1500,Z4991,Z1500,Z1500⟩,⟨(R u45 Z2299 45),Z5660,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3108 45),Z6758,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z732 16),Z4426,Z7602,(R u16 Z732 16)⟩,⟨Z1678,(R (R Z5087 u78 78) u84 84),Z1678,Z1678⟩,⟨Z2522,Z5852,Z2522,Z2522⟩,⟨Z3276,Z6900,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3598,Z7077,(R u65 Z32 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z4778 u72 72),Z7791,(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1982,Z5250,Z1982,Z1982⟩,⟨(R (R Z2786 u86 86) u120 120),Z6296,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3843,Z7282,(R u65 Z227 65)⟩,⟨(R Z1354 u92 92),(R (R Z4889 u72 72) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2178,(R (R Z5393 u84 84) u120 120),Z2178,Z2178⟩,⟨Z2991,Z6572,Z2991,Z2991⟩⟩,⟨⟨(R Z506 u78 78),Z4120,Z7484,(R Z506 u78 78)⟩,⟨Z1525,Z5023,Z1525,Z1525⟩,⟨(R u109 Z2324 109),Z5706,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3176,Z6797,Z3176,Z3176⟩⟩,⟨⟨(R u16 Z792 16),Z4546,(R Z7691 u92 92),(R u16 Z792 16)⟩,⟨Z1774,(R (R Z5134 u78 78) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2554 113),(R Z5868 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3333,Z6941,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R Z7132 u92 92),(R u65 Z65 65)⟩,⟨Z1276,(R (R Z4797 u72 72) u84 84),Z7842,Z1276⟩,⟨Z2009,Z5267,Z2009,Z2009⟩,⟨(R Z2834 u120 120),Z6340,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3876,(R Z7413 u92 92),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R Z1409 u92 92),(R (R Z4905 u78 78) u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2225 43),(R Z5417 u84 84),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3035 107),Z6620,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4168 u78 78),Z7532,(R u107 Z558 107)⟩,⟨Z1584,(R Z5048 u112 112),Z1584,Z1584⟩,⟨(R u109 Z2361 109),Z5789,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3202,Z6830,Z3202,Z3202⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z4702 u112 112),Z7723,(R (R Z930 u84 84) u86 86)⟩,⟨Z1849,(R (R Z5161 u78 78) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z6006,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3451,Z6966,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z7196,(R u65 Z126 65)⟩,⟨Z1310,(R Z4843 u72 72),Z1310,Z1310⟩,⟨Z2052,Z5301,Z2052,Z2052⟩,⟨(R u49 Z2898 49),Z6416,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u16 Z358 16),(R Z3981 u72 72),Z7441,(R u16 Z358 16)⟩,⟨(R Z1438 u32 32),Z4929,(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨Z2242,Z5630,Z2242,Z2242⟩,⟨Z3077,Z6712,Z3077,Z3077⟩⟩,⟨⟨(R u45 Z622 45),Z4212,Z7579,(R u45 Z622 45)⟩,⟨(R u96 Z1608 96),(R Z5067 u78 78),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2505 49),(R (R Z5828 u112 112) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3239,Z6857,Z3239,Z3239⟩⟩,⟨⟨Z991,(R Z4739 u72 72),(R Z7744 u92 92),Z991⟩,⟨Z1880,(R Z5180 u78 78),Z1880,Z1880⟩,⟨(R (R Z2677 u84 84) u120 120),Z6068,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3503,(R Z6996 u92 92),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z7027,(R u65 Z20 65)⟩,⟨(R u22 Z1102 22),(R (R (R Z4763 u72 72) u78 78) u112 112),Z7775,(R u22 Z1102 22)⟩,⟨Z1955,(R Z5205 u84 84),Z1955,Z1955⟩,⟨Z2748,Z6160,Z2748,Z2748⟩⟩,⟨⟨(R Z189 u72 72),Z3820,(R Z7249 u92 92),(R Z189 u72 72)⟩,⟨Z1332,(R Z4873 u72 72),Z1332,Z1332⟩,⟨(R (R (R Z2099 u72 72) u112 112) u120 120),(R (R Z5358 u84 84) u112 112),(R (R (R Z2099 u72 72) u112 112) u120 120),(R (R (R Z2099 u72 72) u112 112) u120 120)⟩,⟨Z2975,Z6532,Z2975,Z2975⟩⟩,⟨⟨Z477,(R Z4040 u72 72),Z7465,Z477⟩,⟨Z1506,(R Z4997 u112 112),Z1506,Z1506⟩,⟨(R u45 Z2311 45),(R Z5682 u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3137 109),Z6780,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z773 u80 80),Z4458,Z7617,(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5120 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R Z5856 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u96 Z3294 96),(R Z6907 u92 92),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3609,Z7086,(R u1 Z37 1)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z4782 u72 72),Z7796,(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1986,(R Z5254 u120 120),Z1986,Z1986⟩,⟨Z2792,Z6308,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z237 65),Z3854,Z7292,(R u65 Z237 65)⟩,⟨Z1360,(R Z4893 u72 72),Z1360,Z1360⟩,⟨Z2200,(R (R Z5403 u84 84) u112 112),Z2200,Z2200⟩,⟨Z2995,Z6582,Z2995,Z2995⟩⟩,⟨⟨(R Z510 u78 78),(R Z4138 u78 78),Z7492,(R Z510 u78 78)⟩,⟨Z1529,(R Z5032 u120 120),Z1529,Z1529⟩,⟨(R u109 Z2328 109),(R Z5733 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3182,Z6802,Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4648,(R Z7696 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,(R Z5139 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2558 113),Z5872,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3355,Z6945,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,Z7143,(R u65 Z69 65)⟩,⟨Z1284,(R Z4829 u72 72),Z7851,Z1284⟩,⟨Z2021,Z5282,Z2021,Z2021⟩,⟨Z2845,Z6352,Z2845,Z2845⟩⟩,⟨⟨Z309,Z3880,Z7417,Z309⟩,⟨Z1416,(R Z4913 u78 78),Z1416,Z1416⟩,⟨(R u107 Z2229 107),Z5601,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3044 107),Z6672,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4176 u78 78) u120 120),Z7536,(R u16 Z577 16)⟩,⟨(R (R Z1593 u23 23) u32 32),(R Z5052 u120 120),(R (R Z1593 u23 23) u32 32),(R (R Z1593 u23 23) u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5797 u112 112),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3206,(R Z6842 u92 92),Z3206,Z3206⟩⟩,⟨⟨(R Z934 u86 86),(R Z4710 u120 120),Z7729,(R Z934 u86 86)⟩,⟨Z1856,(R Z5166 u78 78),Z1856,Z1856⟩,⟨Z2647,Z6014,Z2647,Z2647⟩,⟨Z3456,(R Z6982 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R Z7205 u92 92),Z139⟩,⟨Z1314,(R Z4847 u72 72),Z1314,Z1314⟩,⟨Z2056,(R Z5306 u112 112),Z2056,Z2056⟩,⟨(R u113 Z2934 113),Z6426,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z366,(R Z3998 u72 72),(R Z7445 u92 92),Z366⟩,⟨Z1468,(R Z4933 u120 120),Z1468,Z1468⟩,⟨(R u43 Z2246 43),(R Z5644 u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3083,Z6720,Z3083,Z3083⟩⟩,⟨⟨(R u109 Z657 109),(R Z4236 u112 112),Z7586,(R u109 Z657 109)⟩,⟨(R u87 Z1612 87),(R Z5071 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2509 113),(R Z5832 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3260,Z6870,Z3260,Z3260⟩⟩,⟨⟨Z998,(R Z4744 u72 72),(R Z7750 u92 92),Z998⟩,⟨Z1886,(R (R Z5184 u78 78) u112 112),Z1886,Z1886⟩,⟨(R u49 Z2682 49),Z6086,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3517,(R Z7000 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,Z7033,(R u65 Z24 65)⟩,⟨(R u22 Z1112 22),(R (R Z4767 u72 72) u78 78),Z7782,(R u22 Z1112 22)⟩,⟨Z1966,Z5240,Z1966,Z1966⟩,⟨Z2755,Z6178,Z2755,Z2755⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3825,(R Z7256 u92 92),(R (R Z193 u72 72) u84 84)⟩,⟨Z1340,(R (R Z4878 u72 72) u112 112),Z1340,Z1340⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5364 u84 84),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2983,(R Z6542 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z485,(R Z4048 u72 72),Z7474,Z485⟩,⟨Z1513,Z5003,Z1513,Z1513⟩,⟨(R u109 Z2315 109),(R Z5693 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3145 109),Z6785,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z778 16),Z4470,Z7623,(R u16 Z778 16)⟩,⟨Z1745,(R Z5124 u78 78),Z1745,Z1745⟩,⟨(R u49 Z2530 49),Z5860,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3317,Z6916,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7102,(R u1 Z41 1)⟩,⟨(R u87 Z1186 87),(R (R Z4788 u72 72) u84 84),Z7817,(R u87 Z1186 87)⟩,⟨Z1991,Z5259,Z1991,Z1991⟩,⟨(R Z2809 u23 23),Z6316,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u22 Z261 22),Z3861,Z7402,(R u22 Z261 22)⟩,⟨Z1368,(R (R Z4897 u72 72) u112 112),Z1368,Z1368⟩,⟨Z2204,(R (R Z5409 u84 84) u112 112),Z2204,Z2204⟩,⟨Z2999,Z6592,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z542 107),(R Z4146 u78 78),Z7517,(R u107 Z542 107)⟩,⟨(R u22 Z1539 22),(R Z5037 u112 112),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u45 Z2332 45),(R Z5744 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3189,(R Z6808 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4676 u112 112),Z7703,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z5144 u78 78) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),Z5972,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3375,Z6954,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,Z7165,(R u1 Z89 1)⟩,⟨Z1301,(R (R Z4833 u72 72) u112 112),Z1301,Z1301⟩,⟨Z2043,(R Z5288 u120 120),Z2043,Z2043⟩,⟨Z2852,Z6372,Z2852,Z2852⟩⟩,⟨⟨(R u87 Z342 87),Z3884,Z7421,(R u87 Z342 87)⟩,⟨Z1423,(R (R Z4917 u78 78) u120 120),Z1423,Z1423⟩,⟨(R u107 Z2234 107),Z5606,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3063,Z6682,Z3063,Z3063⟩⟩,⟨⟨Z606,(R Z4184 u78 78),Z7545,Z606⟩,⟨(R u96 (R u87 Z1600 87) 96),Z5056,(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5808 u112 112),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3210,(R Z6847 u92 92),Z3210,Z3210⟩⟩,⟨⟨(R Z959 u23 23),(R Z4720 u120 120),(R Z7735 u92 92),(R Z959 u23 23)⟩,⟨Z1866,(R Z5171 u78 78),Z1866,Z1866⟩,⟨Z2651,Z6044,Z2651,Z2651⟩,⟨Z3488,Z6987,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3763,(R Z7217 u92 92),Z159⟩,⟨Z1318,(R Z4852 u72 72),Z1318,Z1318⟩,⟨Z2060,Z5310,Z2060,Z2060⟩,⟨Z2947,Z6436,Z2947,Z2947⟩⟩,⟨⟨(R u1 Z414 1),(R Z4006 u72 72),(R Z7450 u92 92),(R u1 Z414 1)⟩,⟨Z1490,(R Z4939 u84 84),Z1490,Z1490⟩,⟨(R u43 Z2250 43),(R Z5648 u120 120),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3095,Z6725,Z3095,Z3095⟩⟩,⟨⟨(R u109 Z664 109),Z4246,(R Z7592 u92 92),(R u109 Z664 109)⟩,⟨(R u87 Z1616 87),(R (R Z5077 u78 78) u84 84),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2513 113),(R (R Z5843 u112 112) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3264,Z6880,Z3264,Z3264⟩⟩,⟨⟨Z1005,(R Z4748 u72 72),(R Z7758 u92 92),Z1005⟩,⟨Z1890,(R (R Z5188 u78 78) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2712 113),Z6100,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3524,Z7004,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,Z7069,(R u65 Z28 65)⟩,⟨(R (R u22 Z1119 22) u24 24),(R Z4773 u72 72),Z7787,(R (R u22 Z1119 22) u24 24)⟩,⟨Z1973,Z5244,Z1973,Z1973⟩,⟨(R (R Z2782 u86 86) u120 120),Z6206,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3829,Z7263,(R u1 Z206 1)⟩,⟨Z1350,(R (R Z4884 u72 72) u112 112),Z1350,Z1350⟩,⟨Z2155,(R Z5384 u84 84),Z2155,Z2155⟩,⟨Z2987,(R Z6560 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z499,(R Z4102 u112 112),Z7478,Z499⟩,⟨Z1517,(R Z5008 u120 120),Z1517,Z1517⟩,⟨(R u109 Z2320 109),(R Z5700 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3153,Z6790,Z3153,Z3153⟩⟩,⟨⟨(R u16 Z784 16),Z4522,Z7629,(R u16 Z784 16)⟩,⟨Z1768,(R Z5129 u78 78),Z1768,Z1768⟩,⟨(R u113 Z2550 113),(R (R Z5864 u112 112) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3322,(R Z6936 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,Z7123,(R u1 Z45 1)⟩,⟨(R u87 Z1200 87),(R (R Z4793 u72 72) u84 84),Z7833,(R u87 Z1200 87)⟩,⟨Z1995,(R Z5263 u112 112),Z1995,Z1995⟩,⟨(R u87 Z2829 87),Z6328,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z269,Z3868,Z7407,Z269⟩,⟨Z1401,(R Z4901 u72 72),Z1401,Z1401⟩,⟨(R u43 Z2212 43),(R (R Z5413 u84 84) u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3018 43),Z6612,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4157 u78 78),(R Z7526 u92 92),(R u107 Z551 107)⟩,⟨Z1552,Z5044,Z1552,Z1552⟩,⟨(R u45 Z2337 45),(R Z5748 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3196,Z6813,Z3196,Z3196⟩⟩,⟨⟨Z883,(R (R Z4694 u112 112) u120 120),Z7708,Z883⟩,⟨(R u107 Z1828 107),(R Z5157 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),Z5994,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3397,(R Z6961 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,Z7189,(R u65 Z116 65)⟩,⟨Z1306,(R Z4837 u72 72),Z1306,Z1306⟩,⟨Z2048,Z5297,Z2048,Z2048⟩,⟨(R Z2864 u24 24),Z6406,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R Z348 u72 72),(R Z3974 u72 72),Z7436,(R Z348 u72 72)⟩,⟨Z1433,(R Z4921 u84 84),Z1433,Z1433⟩,⟨(R u107 Z2238 107),(R Z5621 u120 120),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3073,Z6698,Z3073,Z3073⟩⟩,⟨⟨(R Z615 u92 92),Z4204,Z7556,(R Z615 u92 92)⟩,⟨(R u96 Z1604 96),(R Z5062 u78 78),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2490 49),(R Z5818 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3234,Z6851,Z3234,Z3234⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4733 u72 72) u78 78),(R Z7739 u92 92),(R u87 Z980 87)⟩,⟨Z1875,(R Z5176 u78 78),Z1875,Z1875⟩,⟨Z2662,Z6058,Z2662,Z2662⟩,⟨Z3496,(R Z6992 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z163,Z3771,(R Z7238 u92 92),Z163⟩,⟨Z1322,(R Z4856 u72 72),Z1322,Z1322⟩,⟨Z2064,(R Z5343 u84 84),Z2064,Z2064⟩,⟨Z2959,Z6446,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z446 65),(R Z4024 u72 72),Z7455,(R u65 Z446 65)⟩,⟨Z1495,Z4983,Z1495,Z1495⟩,⟨(R u107 Z2272 107),Z5652,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3102 u92 92),Z6742,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4270 u84 84),Z7597,(R u16 Z685 16)⟩,⟨(R u96 Z1655 96),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2518 113),(R Z5848 u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3269,(R Z6891 u92 92),Z3269,Z3269⟩⟩,⟨⟨(R u22 Z1050 22),(R (R (R Z4752 u72 72) u78 78) u84 84),(R Z7764 u92 92),(R u22 Z1050 22)⟩,⟨(R u109 Z1918 109),(R Z5192 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),Z6118,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3553,Z7008,Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36775 ok36775)
