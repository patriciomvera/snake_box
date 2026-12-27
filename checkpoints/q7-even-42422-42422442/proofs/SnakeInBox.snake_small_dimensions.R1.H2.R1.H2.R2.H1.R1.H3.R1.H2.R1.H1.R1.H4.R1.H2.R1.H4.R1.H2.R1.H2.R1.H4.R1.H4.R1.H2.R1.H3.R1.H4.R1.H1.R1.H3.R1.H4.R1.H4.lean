import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s15424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1004403882979688484) (lf 57349) (lf 57349)) (node (lf 135802102669491) (lf 8781713131959281877052) (lf 135802102669491) (lf 135802102669491)) (lf 7315726437) (lf 107212584681496)) (node (node (lf 5301854223) (lf 7674728314962298044424) (lf 5301854223) (lf 5301854223)) (lf 2105535) (lf 13503521126143666995278) (lf 123158389456992)) (node (node (lf 12550627475) (lf 6272631656766815633428) (lf 12550627475) (lf 12550627475)) (lf 8781650092016033906830) (lf 114852675792889672121417788) (lf 954849988058710046)) (node (node (lf 1053944578863022218) (lf 9445777891021384646692) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1843417) (lf 3522875) (lf 1008922871206674476))) (node (node (node (lf 1335435) (lf 1062965521945559082) (lf 1335435) (lf 1335435)) (lf 1531963) (lf 16443547845) (lf 878304192522305566)) (node (node (lf 663565) (lf 846766893925957644) (lf 663565) (lf 663565)) (lf 117111478853765) (lf 1990771) (lf 837753097467297816)) (node (node (lf 8191210140077751713934) (lf 9002839851673342902292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 114912791199944) (lf 70927023743073) (lf 86869741010974)) (node (node (lf 1368207) (lf 6936804527508742930474) (lf 1368207) (lf 1368207)) (lf 1663131) (lf 3490133) (lf 123153624596532))) (node (node (node (lf 13221568645) (lf 846751500762972168) (lf 13221568645) (lf 13221568645)) (lf 68723570860085) (lf 15638257865) (lf 102265520603180)) (node (node (lf 3691241495) (lf 1062942977795899404) (lf 3691241495) (lf 3691241495)) (lf 128106595131529) (lf 17114783987) (lf 819738702581776408)) (node (node (lf 88253503491431971867082756) (lf 8560054952304818077732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8117540287063797563540) (lf 3490079) (lf 113254932578344)) (node (node (lf 1089973376620322978) (lf 6936804531906789441586) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 778319) (lf 3178861) (lf 9371954898024021098554))) (node (node (node (lf 110511187370119) (lf 9445498652451324379144) (lf 110511187370119) (lf 110511187370119)) (lf 12819325087) (lf 68726792478765) (lf 123158389325876)) (node (node (lf 101715094462601) (lf 1062953972912341004) (lf 101715094462601) (lf 101715094462601)) (lf 130306155323595) (lf 1108019664322756792) (lf 86864371712030)) (node (node (lf 31338833174565) (lf 8781478931584518651940) (lf 31338833174565) (lf 31338833174565)) (lf 1728663) (lf 3162419) (lf 139646432870444)) (node (node (lf 64325255864357) (lf 8707709980683172020280) (lf 64325255864357) (lf 64325255864357)) (lf 106994141370981130044981282) (lf 3391869) (lf 950352988990685192)))) (node (node (node (node (lf 155655) (lf 1099000915631702052) (lf 155655) (lf 155655)) (node (lf 9076653869361651925142) (lf 9445795919713545322558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315693637) (lf 918841536568459288)) (node (node (lf 10671480967) (lf 9002947931467330224136) (lf 10671480967) (lf 10671480967)) (lf 2105529) (lf 1144045712696983758) (lf 139651063988348)) (node (node (lf 12617728148) (lf 7674584206371291693076) (lf 12617728148) (lf 12617728148)) (lf 5436465225) (lf 115457138711704186634747998) (lf 819742001116659742)) (node (node (lf 33538124898317) (lf 6936777503711955402790) (lf 33538124898317) (lf 33538124898317)) (lf 1007691) (lf 3547567) (lf 123153624596524))) (node (node (node (lf 7158066364012550996100) (lf 1153037514493132842) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105016045559987) (lf 7449944167) (lf 1008913529518686238)) (node (node (lf 12013707411) (lf 1062939679260966924) (lf 12013707411) (lf 12013707411)) (lf 8412670170696942895236) (lf 16577880243) (lf 954846689523761176)) (node (node (lf 794649) (lf 9445795896623801139220) (lf 794649) (lf 794649)) (lf 696403) (lf 2105569) (lf 100059182366760)) (node (node (lf 1958031) (lf 7010609518202224869418) (lf 1958031) (lf 1958031)) (lf 6510321749) (lf 3318163) (lf 139646433460276))) (node (node (node (lf 2617319431) (lf 7674512142180183867400) (lf 2617319431) (lf 2617319431)) (lf 11658900734477227950124) (lf 7449976939) (lf 112161125400620)) (node (node (lf 12282175639) (lf 1098976173398310924) (lf 12282175639) (lf 12282175639)) (lf 8560262138234951729288) (lf 16577896681) (lf 900803495874592792)) (node (node (lf 11074289796) (lf 9445498667844487168036) (lf 11074289796) (lf 11074289796)) (lf 974937) (lf 3260709) (lf 112157702848552)) (node (node (lf 33538930286643) (lf 9445561725935851864114) (lf 33538930286643) (lf 33538930286643)) (lf 1827023) (lf 3244399) (lf 8265069198701746569292))) (node (node (node (lf 109960357789828) (lf 6936804508817045258248) (lf 109960357789828) (lf 109960357789828)) (lf 17114325175) (lf 68726792233005) (lf 918841538850160698)) (node (node (lf 972861642219094152) (lf 1153049056546455564) (lf 972861642219094152) (lf 972861642219094152)) (lf 990906280989769924) (lf 8523849851) (lf 819741997224263710)) (node (node (lf 57728185999399) (lf 7674692301558441803812) (lf 57728185999399) (lf 57728185999399)) (lf 2023623) (lf 3424565) (lf 100063880069164)) (node (node (lf 64324987297813) (lf 9002866893062316474424) (lf 64324987297813) (lf 64324987297813)) (lf 1876163) (lf 3539325) (lf 116011093688332)))) (node (node (node (node (lf 1138821) (lf 950357389318963242) (lf 1138821) (lf 1138821)) (lf 31339772813353) (lf 6778560549) (lf 107212585173016)) (node (node (lf 927828394254614662) (lf 936826793187459084) (lf 927828394254614662) (lf 927828394254614662)) (lf 1630403) (lf 70926084202601) (lf 6862900447727854010392)) (node (node (lf 120958896783508) (lf 9002758786880050085908) (lf 120958896783508) (lf 120958896783508)) (lf 53331750395977) (lf 9445881521099734106334) (lf 900806794409476126)) (node (node (lf 59927477723173) (lf 8560136018197622521894) (lf 59927477723173) (lf 59927477723173)) (lf 1810635) (lf 3293509) (lf 139646433460268))) (node (node (node (lf 4630585349) (lf 1004407182454145074) (lf 4630585349) (lf 4630585349)) (lf 138001260109995) (lf 16577798375) (lf 1144021518340046878)) (node (node (lf 46732801155093) (lf 846767993437601804) (lf 46732801155093) (lf 46732801155093)) (lf 13490512007) (lf 16443662549) (lf 1143997876691894296)) (node (node (lf 417827) (lf 8707610890496253411364) (lf 417827) (lf 417827)) (lf 1728659) (lf 3178765) (lf 113254932512808)) (node (node (lf 1466419) (lf 8781496949281563050026) (lf 1466419) (lf 1466419)) (lf 8389369933) (lf 3473761) (lf 1008906380411404342))) (node (node (node (lf 11208302727) (lf 8707601867903835865096) (lf 11208302727) (lf 11208302727)) (lf 34638576148511) (lf 16846266603) (lf 123158389325868)) (node (node (lf 12282224791) (lf 1098979471933243404) (lf 12282224791) (lf 12282224791)) (lf 13893214411) (lf 17248985273) (lf 927825093638864920)) (node (node (lf 1368103) (lf 8707664933691781955620) (lf 1368103) (lf 1368103)) (lf 103367511432038938879508502) (lf 3227943) (lf 8322416680)) (node (node (lf 33538661834789) (lf 8707718984583891894322) (lf 33538661834789) (lf 33538661834789)) (lf 8657838161) (lf 3408241) (lf 1008918475039309900))) (node (node (node (lf 2885787659) (lf 7674692286165279014920) (lf 2885787659) (lf 2885787659)) (lf 105015911309471) (lf 130307833233612) (lf 107214866972730)) (node (node (lf 3959676955) (lf 6936714440123032567822) (lf 3959676955) (lf 3959676955)) (lf 1062970472298815684) (lf 17114816747) (lf 927828389891768350)) (node (node (lf 57727112224777) (lf 9002857874867945439268) (lf 57727112224777) (lf 57727112224777)) (lf 6510288981) (lf 3522871) (lf 102262903357484)) (node (node (lf 31339772796967) (lf 9002866895261339729980) (lf 31339772796967) (lf 31339772796967)) (lf 1990891) (lf 3441023) (lf 1004392886386851854)))) (node (node (node (node (lf 1138823) (lf 950363986388828202) (lf 1138823) (lf 1138823)) (lf 12416639129) (lf 15638241445) (lf 107212987269150)) (node (node (lf 122889) (lf 747687700647411724) (lf 122889) (lf 122889)) (lf 97926681079912863791333380) (lf 70926084186193) (lf 83566373699608)) (node (node (lf 999886538786652302) (lf 7674647256766074994708) (lf 999886538786652302) (lf 999886538786652302)) (lf 6510223433) (lf 9408965512754617893054) (lf 954849989938020382)) (node (node (lf 1564843) (lf 6789203553321033809962) (lf 1564843) (lf 1564843)) (lf 1728715) (lf 3457359) (lf 1008918473160097844))) (node (node (node (lf 4630683653) (lf 1099000916973879352) (lf 4630683653) (lf 4630683653)) (lf 9224227824150619963546) (lf 1908841) (lf 113262784528424)) (node (node (lf 14295441557) (lf 846770192460890124) (lf 14295441557) (lf 14295441557)) (lf 99135754527527676485877768) (lf 2023667) (lf 1008889885857579032)) (node (node (lf 1466531) (lf 6936741473815424745508) (lf 1466531) (lf 1466531)) (lf 102762089264516544363790356) (lf 3277077) (lf 8321859624)) (node (node (lf 92487031301390908245950482) (lf 8707800044979138199594) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 14832804045) (lf 3195235) (lf 918836586887086138))) (node (node (node (lf 1122313) (lf 9445480638052814864392) (lf 1122313) (lf 1122313)) (lf 1432179320012849182) (lf 16040943819) (lf 13087244332)) (node (node (lf 3825410069) (lf 1044938474622779404) (lf 3825410069) (lf 3825410069)) (lf 59928820162629) (lf 15638143161) (lf 9371954879332323426328)) (node (node (lf 88859811120682653817520134) (lf 6936804524210208047140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 2023641) (lf 3195179) (lf 112155286732844)) (node (node (lf 64324987412501) (lf 9445831941913494585394) (lf 64324987412501) (lf 64324987412501)) (lf 843877) (lf 3449251) (lf 9371954912317672259668))) (node (node (node (lf 13624500363) (lf 9002857859474782650376) (lf 13624500363) (lf 13624500363)) (lf 12819341497) (lf 1957999) (lf 1008919579315667022)) (node (node (lf 1532059) (lf 9445579720543152078862) (lf 1532059) (lf 1532059)) (lf 100949364644900102929432590) (lf 70926889492541) (lf 86869740453918)) (node (node (lf 90068884532266470469812234) (lf 9002866882067200196644) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 6510288921) (lf 3359035) (lf 1008919572671741996)) (node (node (lf 93696104730988573316399126) (lf 9445669817824467091516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1990819) (lf 878288798956634136) (lf 950352990869733412))))) (node (node (node (node (node (lf 90117) (lf 950362886474530852) (lf 90117) (lf 90117)) (node (lf 100617327796375) (lf 9445795918614033694780) (lf 100617327796375) (lf 100617327796375)) (lf 7852597349) (lf 819744752580083736)) (node (node (lf 10671480971) (lf 8560226073697495678984) (lf 10671480971) (lf 10671480971)) (lf 1548473) (lf 17114718443) (lf 123158389555296)) (node (node (lf 12550627467) (lf 6567779561946705330196) (lf 12550627467) (lf 12550627467)) (lf 1712209) (lf 114852565098911132447113276) (lf 1008893184392462366)) (node (node (lf 33538124898341) (lf 9003074047650059616292) (lf 33538124898341) (lf 33538124898341)) (lf 1777865) (lf 3244349) (lf 116555749425196))) (node (node (node (lf 1597579) (lf 1062972119015325738) (lf 1597579) (lf 1597579)) (lf 34638710399019) (lf 16443547813) (lf 918841536971112478)) (node (node (lf 1204243) (lf 855774093314916364) (lf 1204243) (lf 1204243)) (lf 125908377247941) (lf 7852679219) (lf 900803493190008856)) (node (node (lf 253977) (lf 9445561709443177447444) (lf 253977) (lf 253977)) (lf 123159329751244) (lf 70926889525345) (lf 1144001175227334686)) (node (node (lf 1958055) (lf 8707691958588081111082) (lf 1958055) (lf 1958055)) (lf 2056347) (lf 3539285) (lf 1144037459110920244))) (node (node (node (lf 11074183301) (lf 936823494652559368) (lf 11074183301) (lf 11074183301)) (lf 68723570860077) (lf 15638241481) (lf 107214866432044)) (node (node (lf 10268893331) (lf 1153014971685486604) (lf 10268893331) (lf 10268893331)) (lf 128107132035209) (lf 17114783975) (lf 8264979098121896673304)) (node (node (lf 88255274378863047984037892) (lf 8707628904894762926116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9003002018649834406036) (lf 3178789) (lf 139646432870440)) (node (node (lf 1089971177395601554) (lf 7010591508201761865778) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1040479) (lf 3244397) (lf 102262903799866))) (node (node (node (lf 110511187370117) (lf 6936777487219280986120) (lf 110511187370117) (lf 110511187370117)) (lf 17114325179) (lf 68727060930637) (lf 927848737836482614)) (node (node (lf 101715094446217) (lf 1062963868517138444) (lf 101715094446217) (lf 101715094446217)) (lf 130305886871749) (lf 1153056760108089528) (lf 900806791724859422)) (node (node (lf 22542605918217) (lf 9002839860469435924516) (lf 22542605918217) (lf 22542605918217)) (lf 1827015) (lf 3195187) (lf 837769590141796396)) (node (node (lf 64325255864341) (lf 9002857885863061717048) (lf 64325255864341) (lf 64325255864341)) (lf 1892581) (lf 3416479) (lf 950373879711924232)))) (node (node (node (node (lf 155659) (lf 1153037514090479652) (lf 155659) (lf 155659)) (node (lf 9076626847213796245654) (lf 9445795929609149972560) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315693605) (lf 927848735823216664)) (node (node (lf 113810124955783) (lf 9445669789237164769288) (lf 113810124955783) (lf 113810124955783)) (lf 140750240579768) (lf 62129856946281) (lf 711652306692849688)) (node (node (lf 14765211796) (lf 8707601874500905631764) (lf 14765211796) (lf 14765211796)) (lf 62128917192783) (lf 115457138711704186634616894) (lf 8264979101420431556638)) (node (node (lf 59927477723179) (lf 6936804525309719674918) (lf 59927477723179) (lf 59927477723179)) (lf 104576584825608356753915930) (lf 3178821) (lf 1144037459110920236))) (node (node (node (lf 1089541) (lf 1153044111562899498) (lf 1089541) (lf 1089541)) (lf 103916399648939) (lf 7047274535) (lf 89620801781790)) (node (node (lf 12013723795) (lf 1098968476816801804) (lf 12013723795) (lf 12013723795)) (lf 8412670172895966150788) (lf 16846315699) (lf 1008889885857513496)) (node (node (lf 303139) (lf 9445831925420820168724) (lf 303139) (lf 303139)) (lf 1745107) (lf 3187075) (lf 102258474057768)) (node (node (lf 16040419471) (lf 7674692304856976687146) (lf 16040419471) (lf 16040419471)) (lf 6510321741) (lf 3375457) (lf 8264979114614571089974))) (node (node (node (lf 2617368583) (lf 6789140484234552836104) (lf 2617368583) (lf 2617368583)) (lf 11658900734477227950124) (lf 7315742763) (lf 112163272884268)) (node (node (lf 10671546515) (lf 1153019369732063244) (lf 10671546515) (lf 10671546515)) (lf 8560262142083443769480) (lf 16577896633) (lf 7822338305145354944536)) (node (node (lf 15302172834) (lf 6789203550022498926628) (lf 15302172834) (lf 15302172834)) (lf 974931) (lf 3326245) (lf 123152819290152)) (node (node (lf 31339638579237) (lf 7010609522600271380530) (lf 31339638579237) (lf 31339638579237)) (lf 2089183) (lf 3285391) (lf 927853680941187148))) (node (node (node (lf 109961364447366) (lf 7674674271766769500168) (lf 109961364447366) (lf 109961364447366)) (lf 1564831) (lf 110016382146554406048989228) (lf 927848738104918074)) (node (node (lf 972878684850667668) (lf 1153051255569743884) (lf 972878684850667668) (lf 972878684850667668)) (lf 1062963875027697860) (lf 8389615675) (lf 837756396002181150)) (node (node (lf 57727112241161) (lf 8560136017098110894116) (lf 57727112241161) (lf 57727112241161)) (lf 1630359) (lf 3506485) (lf 927843783054671916)) (node (node (lf 93091568025198314593337364) (lf 9445588750832151019576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1876131) (lf 3359103) (lf 122608163454988)))) (node (node (node (node (lf 1204357) (lf 950360687853895722) (lf 1204357) (lf 1204357)) (lf 31339772813337) (lf 15906709733) (lf 107212585271320)) (node (node (lf 1006739465) (lf 738671705165299724) (lf 1006739465) (lf 1006739465)) (lf 1663171) (lf 70926084202577) (lf 711652311524687896)) (node (node (lf 14765490324) (lf 9002776801278559600660) (lf 14765490324) (lf 14765490324)) (lf 6510223437) (lf 9445881521099733975230) (lf 7822338308443889827870)) (node (node (lf 59926403915789) (lf 8707709970787567370278) (lf 59926403915789) (lf 59926403915789)) (lf 2056413) (lf 3342661) (lf 1008906378532012084))) (node (node (node (lf 2483134469) (lf 1098994319501459506) (lf 2483134469) (lf 2483134469)) (lf 7010609527555859234970) (lf 15638257863) (lf 10939105320)) (node (node (lf 10182981059645083369476) (lf 1062940778772611084) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 13893165191) (lf 16443547861) (lf 837753097467363352)) (node (node (lf 1351843) (lf 8781397866791225835556) (lf 1351843) (lf 1351843)) (lf 1744981) (lf 3244301) (lf 116553870049320)) (node (node (lf 32439284441139) (lf 9445579735936314867754) (lf 32439284441139) (lf 32439284441139)) (lf 15101305045) (lf 3490145) (lf 9371954895824997842998))) (node (node (node (lf 13355786375) (lf 6936723444023752441864) (lf 13355786375) (lf 13355786375)) (lf 69823216705591) (lf 15906726091) (lf 10939662380)) (node (node (lf 12282159239) (lf 1153022668266995724) (lf 12282159239) (lf 12282159239)) (lf 13758980235) (lf 16443580633) (lf 8265096191712208519192)) (node (node (lf 10846928731713944436742) (lf 8781451909986754379812) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 1777875) (lf 3260711) (lf 139646433361960)) (node (node (lf 64325524299827) (lf 8781505960878864318514) (lf 64325524299827) (lf 64325524299827)) (lf 106390194929471084095537232) (lf 3457393) (lf 1144026463994871884))) (node (node (node (lf 2885804043) (lf 8560136001704948105224) (lf 2885804043) (lf 2885804043)) (lf 17114325179) (lf 15906717900) (lf 112163273179212)) (node (node (lf 1302683) (lf 7674584203072756809742) (lf 1302683) (lf 1302683)) (lf 61028331806735) (lf 17114816699) (lf 954849988058644510)) (node (node (lf 10994520700901422022666) (lf 9445579732637779984420) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 5973385289) (lf 3178809) (lf 1008916274136809516)) (node (node (lf 34638441930791) (lf 9445615774628938547260) (lf 34638441930791) (lf 34638441930791)) (lf 1925315) (lf 3473791) (lf 950352989393338382)))) (node (node (node (node (lf 1204359) (lf 950367284923760682) (lf 1204359) (lf 1204359)) (lf 1515703) (lf 16443613413) (lf 107212987334686)) (node (node (lf 663567) (lf 765702099425329164) (lf 663567) (lf 663567)) (lf 97926681115943859833552900) (lf 13577380161132323242064) (lf 1008889885857480728)) (node (node (lf 999903581552459926) (lf 9002812830075578630164) (lf 999903581552459926) (lf 999903581552459926)) (lf 7583965257) (lf 2105473) (lf 1008893185466564638)) (node (node (lf 1400975) (lf 8707664936990316838954) (lf 1400975) (lf 1400975)) (lf 2056403) (lf 3375445) (lf 112158508154932))) (node (node (node (lf 4630814725) (lf 1062972120223285308) (lf 4630814725) (lf 4630814725)) (lf 9224218816401005428890) (lf 62129453998121) (lf 123158389325864)) (node (node (lf 14295408773) (lf 855777391849848844) (lf 14295408773) (lf 14295408773)) (lf 99135754527527676485861384) (lf 2089207) (lf 83570400329752)) (node (node (lf 1351717) (lf 7010528450110397169700) (lf 1351717) (lf 1351717)) (lf 102762974726248130400632852) (lf 3522841) (lf 139646432804904)) (node (node (lf 92487031319405306755432466) (lf 9445777894319919530026) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1810645) (lf 3228003) (lf 8265096210403906191418))) (node (node (node (lf 2751668233) (lf 6789167505832317108232) (lf 2751668233) (lf 2751668233)) (lf 1432213954964701238) (lf 16846250155) (lf 139648916504620)) (node (node (lf 3825410057) (lf 1062952873400696844) (lf 3825410057) (lf 3825410057)) (lf 44535388872717) (lf 1153056760913527000) (lf 83571206127640)) (node (node (lf 10847144912192639614982) (lf 7010591500505180471332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1777815) (lf 3244331) (lf 123151745187884)) (node (node (lf 33538930286629) (lf 7010609525898806263864) (lf 33538930286629) (lf 33538930286629)) (lf 942181) (lf 3187075) (lf 116556554960980))) (node (node (node (lf 5167751181) (lf 9445579717244617195528) (lf 5167751181) (lf 5167751181)) (lf 1564861) (lf 69826572574799) (lf 113262784905294)) (node (node (lf 10671579283) (lf 8781505941087655018510) (lf 10671579283) (lf 10671579283)) (lf 8781650092566125297862) (lf 68727329366077) (lf 1144001175226777630)) (node (node (lf 10994736881380117200906) (lf 8707800041680603316260) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 14564368585) (lf 3391803) (lf 113257214492716)) (node (node (lf 105015777091763) (lf 8707908141265799938108) (lf 105015777091763) (lf 105015777091763)) (lf 1597603) (lf 107212584583192) (lf 950357388916310052))))) (node (node (node (node (node (lf 155653) (lf 1004406082002976804) (lf 155653) (lf 155653)) (node (lf 7010591510958326464662) (lf 9445804925813288452156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047258181) (lf 878304192119652376)) (node (node (lf 113810124955787) (lf 8707800026287440527368) (lf 113810124955787) (lf 113810124955787)) (lf 17248526521) (lf 17114718439) (lf 1144037463741677664)) (node (node (lf 12684845205) (lf 6789140490831622602772) (lf 12684845205) (lf 12684845205)) (lf 5436465229) (lf 2089087) (lf 86868935213086)) (node (node (lf 24741897609229) (lf 9445795905419894161444) (lf 24741897609229) (lf 24741897609229)) (lf 14564270233) (lf 3211583) (lf 116556554731564))) (node (node (node (lf 1335443) (lf 1071972721200316458) (lf 1335443) (lf 1335443)) (lf 34638576115755) (lf 15369543845) (lf 927848736225869854)) (node (node (lf 3422724115) (lf 936838887815544844) (lf 3422724115) (lf 3422724115)) (lf 117111747289221) (lf 16846332147) (lf 918817891967926296)) (node (node (lf 6509813785) (lf 7010609506107596963860) (lf 6509813785) (lf 6509813785)) (lf 123159329751240) (lf 17249067233) (lf 1144001175227432990)) (node (node (lf 1564815) (lf 9002839863767970807850) (lf 1564815) (lf 1564815)) (lf 9224371956932425629850) (lf 3359063) (lf 8322416692))) (node (node (node (lf 13221666949) (lf 6936615357632695353352) (lf 13221666949) (lf 13221666949)) (lf 68723570810925) (lf 128108541542600) (lf 109962102112300)) (node (node (lf 10671562903) (lf 828760191729549324) (lf 10671562903) (lf 10671562903)) (lf 8560262142083443769540) (lf 17114783927) (lf 837753101896597528)) (node (node (lf 88255274414891845003001860) (lf 8781415881189735350308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 9003002017000365523092) (lf 3195173) (lf 1008916274136809512)) (node (node (lf 1089973376418857106) (lf 7674674294856513683506) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 778271) (lf 3309933) (lf 1144016568390123578))) (node (node (node (lf 83572078723204) (lf 7674647250169005228040) (lf 83572078723204) (lf 83572078723204)) (lf 1564855) (lf 68727060930605) (lf 1008906383028650038)) (node (node (lf 119309428007049) (lf 1153035862406725644) (lf 119309428007049) (lf 119309428007049)) (lf 130306155323589) (lf 1153055660596461752) (lf 1008893184392364062)) (node (node (lf 57727112241189) (lf 9445561718239270469668) (lf 57727112241189) (lf 57727112241189)) (lf 2023647) (lf 3227955) (lf 927841584031383596)) (node (node (lf 33538661720085) (lf 9445579743632896262200) (lf 33538661720085) (lf 33538661720085)) (lf 1925349) (lf 3441021) (lf 1004417075240370184)))) (node (node (node (node (lf 548883) (lf 1153044111160246308) (lf 548883) (lf 548883)) (lf 9076653869361651826838) (lf 7852564549) (lf 954870333587488792)) (node (node (lf 13892706439) (lf 9445795890026731372552) (lf 13892706439) (lf 13892706439)) (lf 565315) (lf 70926084202605) (lf 711652306961285144)) (node (node (lf 120958896783508) (lf 9002749779680795328532) (lf 120958896783508) (lf 120958896783508)) (lf 6510223439) (lf 115457138711704186097745982) (lf 837756399626174494)) (node (node (lf 59926403964941) (lf 8707691956389057855526) (lf 59926403964941) (lf 59926403964941)) (lf 1827037) (lf 3195205) (lf 8322416684))) (node (node (node (lf 872488965) (lf 950360688390766642) (lf 872488965) (lf 872488965)) (lf 103916399648923) (lf 7449927719) (lf 107212987826206)) (node (node (lf 12013756563) (lf 1153011673150554124) (lf 12013756563) (lf 12013756563)) (lf 5302198343) (lf 2007157) (lf 83570400264216)) (node (node (lf 319523) (lf 6272640672762163413028) (lf 319523) (lf 319523)) (lf 1728707) (lf 3252619) (lf 109955994976296)) (node (node (lf 16040386703) (lf 8560136020396645777450) (lf 16040386703) (lf 16040386703)) (lf 8389402717) (lf 3408225) (lf 8265096208204882935862))) (node (node (node (lf 9597689991) (lf 6936714436824497684488) (lf 9597689991) (lf 9597689991)) (lf 1548475) (lf 7449960491) (lf 113262784528428)) (node (node (lf 12282159251) (lf 846777889042399244) (lf 12282159251) (lf 12282159251)) (lf 1663051) (lf 16577798329) (lf 918817894384107544)) (node (node (lf 125355399856260) (lf 6936777502612443775012) (lf 125355399856260) (lf 125355399856260)) (lf 974919) (lf 3162407) (lf 123153624596520)) (node (node (lf 31339638579221) (lf 8560136024794692288562) (lf 31339638579221) (lf 31339638579221)) (lf 1826975) (lf 3342703) (lf 8265096220299510841420))) (node (node (node (lf 109961364447364) (lf 8707691939896383438856) (lf 109961364447364) (lf 109961364447364)) (lf 2089151) (lf 130307833233612) (lf 1008913531397734458)) (node (node (lf 972878684850667656) (lf 1153055653616320524) (lf 972878684850667656) (lf 972878684850667656)) (lf 1062970472298815690) (lf 8523833403) (lf 900806791724892190)) (node (node (lf 31338833158153) (lf 8707709969688055742500) (lf 31338833158153) (lf 31338833158153)) (lf 2023575) (lf 3408183) (lf 1008908577555300396)) (node (node (lf 1499191) (lf 9445831945212029468728) (lf 1499191) (lf 1499191)) (lf 1925351) (lf 3383707) (lf 140751649374220)))) (node (node (node (node (lf 1335429) (lf 950362886877184042) (lf 1335429) (lf 1335429)) (lf 31339638497305) (lf 16443580645) (lf 1144021517937393688)) (node (node (lf 122893) (lf 1098959680723648524) (lf 122893) (lf 122893)) (lf 1613893) (lf 70926084186217) (lf 711652312329994264)) (node (node (lf 4228112399) (lf 9445498659048394145812) (lf 4228112399) (lf 4228112399)) (lf 7583965261) (lf 9445881521099197104318) (lf 918821192918990878)) (node (node (lf 59927477723149) (lf 8781496947082539794470) (lf 59927477723149) (lf 59927477723149)) (lf 1810587) (lf 3424585) (lf 1008908577555300404))) (node (node (node (lf 4630618117) (lf 1099000916571226162) (lf 4630618117) (lf 4630618117)) (lf 9224227824150620029098) (lf 15638257831) (lf 13086588968)) (node (node (lf 10268876947) (lf 801734195516096524) (lf 10268876947) (lf 10268876947)) (lf 1646665) (lf 134706416615636) (lf 900803493190074392)) (node (node (lf 1368227) (lf 6567806592340562624548) (lf 1368227) (lf 1368227)) (lf 64327135043605) (lf 3293453) (lf 123151745122344)) (node (node (lf 92484965266054652776169490) (lf 8707718980185845383210) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 15101305037) (lf 3514795) (lf 8265060181606887161914))) (node (node (node (lf 11208417415) (lf 7674593206973476683784) (lf 11208417415) (lf 11208417415)) (lf 69823216705567) (lf 15906726059) (lf 13087146028)) (node (node (lf 6715326495144419672198) (lf 855787287454646284) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 13893197963) (lf 16443580601) (lf 1008889886931681304)) (node (node (lf 10847144912192706764834) (lf 9002812838871671652388) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 1827033) (lf 3326247) (lf 139646433460264)) (node (node (lf 29140480991253) (lf 9445588747533616136242) (lf 29140480991253) (lf 29140480991253)) (lf 1013431976714764496) (lf 3482023) (lf 1008919573745631310))) (node (node (node (lf 10403045515) (lf 8707709954294892953608) (lf 10403045515) (lf 10403045515)) (lf 140200551866527) (lf 130307833233612) (lf 112163273277516)) (node (node (lf 1269907) (lf 6936723447322287325198) (lf 1269907) (lf 1269907)) (lf 100949364644900102929465414) (lf 16846315707) (lf 1008893184392396830)) (node (node (lf 10994736881380184383522) (lf 8707718976887310499876) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 5973385241) (lf 3211577) (lf 1008918473160097836)) (node (node (lf 34638307680295) (lf 8707800054874742849596) (lf 34638307680295) (lf 34638307680295)) (lf 1925283) (lf 3506559) (lf 1071979316391034894)))) (node (node (node (node (lf 1597575) (lf 950373881993625642) (lf 1597575) (lf 1597575)) (lf 12416639129) (lf 15906676933) (lf 819744752982736926)) (node (node (lf 106505) (lf 801730896981164044) (lf 106505) (lf 106505)) (lf 117111747322053) (lf 13577380161132323209296) (lf 83566373732376)) (node (node (lf 999903581552459918) (lf 9445534687845413175316) (lf 999903581552459918) (lf 999903581552459918)) (lf 7584096337) (lf 70927023841393) (lf 1008893186271871006)) (node (node (lf 1958059) (lf 9002812842170206535722) (lf 1958059) (lf 1958059)) (lf 1728667) (lf 3391829) (lf 1008922871206674484))) (node (node (node (lf 10000343173) (lf 738665108095467528) (lf 10000343173) (lf 10000343173)) (lf 1548349) (lf 13282160193960349040680) (lf 10939170860)) (node (node (lf 954846693886673028) (lf 936842186350477324) (lf 954846693886673028) (lf 954846693886673028)) (lf 128106595147913) (lf 2023655) (lf 83571205636120)) (node (node (lf 29140078370853) (lf 7231889378995314442276) (lf 29140078370853) (lf 29140078370853)) (lf 134704470204565) (lf 3408159) (lf 100059182432296)) (node (node (lf 133603213598867) (lf 9445795908718429044778) (lf 133603213598867) (lf 133603213598867)) (lf 1810637) (lf 3211625) (lf 1008908578629353530))) (node (node (node (lf 4899151881) (lf 6936741458422261956616) (lf 4899151881) (lf 4899151881)) (lf 12819325111) (lf 15772246187) (lf 139651063988268)) (node (node (lf 84628054252196339615170568) (lf 1071960072789655564) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 59928820162573) (lf 1153056760913526968) (lf 1143997876692451352)) (node (node (lf 127005875298439) (lf 7674674287159932289060) (lf 127005875298439) (lf 127005875298439)) (lf 1728711) (lf 3260715) (lf 7516618796)) (node (node (lf 64325524332597) (lf 7674692312553558081592) (lf 64325524332597) (lf 64325524332597)) (lf 876647) (lf 3219847) (lf 123153624727648))) (node (node (node (lf 9887797121270128132100) (lf 7674701293364533772296) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 17248542909) (lf 69826438324303) (lf 1008922877850550356)) (node (node (lf 10671579275) (lf 8707800029585975410702) (lf 10671579275) (lf 10671579275)) (lf 8191291231262545068174) (lf 114852675792889672658419804) (lf 837756396002246686)) (node (node (lf 12550758539) (lf 9445669804630327558180) (lf 12550758539) (lf 12550758539)) (lf 1777877) (lf 3440955) (lf 113258019799084)) (node (node (lf 101717107957927) (lf 8781695117560772362300) (lf 101717107957927) (lf 101717107957927)) (lf 8929278100447367282850) (lf 89620398571544) (lf 1004400584444756004))))) (node (node (node (node (node (lf 90119) (lf 1098994318561935396) (lf 90119) (lf 90119)) (node (lf 9076653869361651925158) (lf 9445831947411052724284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047258149) (lf 900827138058944536)) (node (node (lf 13892706443) (lf 8781587002582412951560) (lf 13892706443) (lf 13892706443)) (lf 2105533) (lf 17114718415) (lf 13087244400)) (node (node (lf 14832607381) (lf 7010501419716539875348) (lf 14832607381) (lf 14832607381)) (lf 53331750412361) (lf 70927023726655) (lf 86869740519454)) (node (node (lf 59926403964965) (lf 9445831934216913190948) (lf 59926403964965) (lf 59926403964965)) (lf 1777817) (lf 3350935) (lf 123152819290156))) (node (node (node (lf 1597587) (lf 1098994318964588586) (lf 1597587) (lf 1597587)) (lf 94905178124558541550665754) (lf 1892455) (lf 954870333990141982)) (node (node (lf 10403094675) (lf 1044925280483049484) (lf 10403094675) (lf 10403094675)) (lf 8412634141899923931268) (lf 16443662515) (lf 927825091356885016)) (node (node (lf 794655) (lf 9445579723841686962196) (lf 794655) (lf 794655)) (lf 123159329734856) (lf 2105599) (lf 3490021416)) (node (node (lf 1958079) (lf 9445561721537805353002) (lf 1958079) (lf 1958079)) (lf 1810525) (lf 3359067) (lf 139646433361972))) (node (node (node (lf 13221798021) (lf 7674485120582419595272) (lf 13221798021) (lf 13221798021)) (lf 1423171021246464044) (lf 1925227) (lf 109964249595948)) (node (node (lf 10268893319) (lf 1062947375842476044) (lf 10268893319) (lf 10268893319)) (lf 7969930299079227113608) (lf 16577781943) (lf 7600959361861928157208)) (node (node (lf 88255274414894044026257412) (lf 9002776810074652622884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 729159) (lf 3227941) (lf 1008918473160097832)) (node (node (lf 8929061901273685835922) (lf 9002839868166017318962) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1843423) (lf 3211631) (lf 918844282663174216))) (node (node (node (lf 900803497552822404) (lf 9445534681248343408648) (lf 900803497552822404) (lf 900803497552822404)) (lf 12819292319) (lf 62129722466349) (lf 1008913531129298998)) (node (node (lf 828746454143238280) (lf 1062977062656868364) (lf 828746454143238280) (lf 828746454143238280)) (lf 130306960629957) (lf 2056315) (lf 86864908615710)) (node (node (lf 31338833174537) (lf 7010609514903689986084) (lf 31338833174537) (lf 31338833174537)) (lf 1826967) (lf 3277107) (lf 1008906378532012076)) (node (node (lf 64325524299813) (lf 8781505964177399201848) (lf 64325524299813) (lf 64325524299813)) (lf 1990885) (lf 3506557) (lf 116009885581324)))) (node (node (node (node (lf 1106053) (lf 950352991003951142) (lf 1106053) (lf 1106053)) (lf 1515577) (lf 7852564517) (lf 1008913529116033048)) (node (node (lf 13892837519) (lf 846754799297871884) (lf 13892837519) (lf 13892837519)) (lf 1614019) (lf 62129856946257) (lf 711652307498156056)) (node (node (lf 14765490330) (lf 9445471637450629873684) (lf 14765490330) (lf 14765490330)) (lf 7583965263) (lf 115457101795695841518534718) (lf 837756400431480862)) (node (node (lf 33538124849165) (lf 7674692302657953431590) (lf 33538124849165) (lf 33538124849165)) (lf 1810643) (lf 3227973) (lf 139646433361964))) (node (node (node (lf 2483101701) (lf 1004403883919212594) (lf 2483101701) (lf 2483101701)) (lf 138001394393267) (lf 16040927463) (lf 107212987924510)) (node (node (lf 1220629) (lf 828753594659684364) (lf 1220629) (lf 1220629)) (lf 13893181639) (lf 68727329169461) (lf 83571205570584)) (node (node (lf 352291) (lf 6936723459416915230756) (lf 352291) (lf 352291)) (lf 1990867) (lf 3547567) (lf 112155286667304)) (node (node (lf 1071961176328683662) (lf 8707709972986590625834) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 8389369941) (lf 3440993) (lf 1008906379606097974))) (node (node (node (lf 10134560903) (lf 7674584199774221926408) (lf 10134560903) (lf 10134560903)) (lf 1564735) (lf 16040960235) (lf 123156241842220)) (node (node (lf 10671546503) (lf 1062950674377408524) (lf 10671546503) (lf 10671546503)) (lf 5302231115) (lf 17248985321) (lf 918817895189413912)) (node (node (lf 125355399856260) (lf 7674647265562168016932) (lf 125355399856260) (lf 125355399856260)) (lf 974871) (lf 3211559) (lf 1144037459110920232)) (node (node (lf 64325255864371) (lf 9002857882564526833714) (lf 64325255864371) (lf 64325255864371)) (lf 1843297) (lf 3375473) (lf 1008918474234003532))) (node (node (node (lf 1006739467) (lf 7010609499510527197192) (lf 1006739467) (lf 1006739467)) (lf 17114325151) (lf 15906717924) (lf 107214866874426)) (node (node (lf 972878684850651272) (lf 6567779558648170446862) (lf 972878684850651272) (lf 972878684850651272)) (lf 1062970472097464516) (lf 17114816755) (lf 918821190502809630)) (node (node (lf 57728185999397) (lf 8781496945983028166692) (lf 57728185999397) (lf 57728185999397)) (lf 9076798002143725928598) (lf 3424567) (lf 102262098051116)) (node (node (lf 34638441930803) (lf 8707718990081450033212) (lf 34638441930803) (lf 34638441930803)) (lf 1892547) (lf 3408255) (lf 140752454680588)))) (node (node (node (node (lf 1597573) (lf 1004406082405629994) (lf 1597573) (lf 1597573)) (lf 11511025036863824265240) (lf 15638241477) (lf 89620801224734)) (node (node (lf 5435940877) (lf 1153002877057400844) (lf 5435940877) (lf 5435940877)) (lf 46734412161093) (lf 62129722695761) (lf 83565836828696)) (node (node (lf 86441664369572064459407374) (lf 6789203541226405904404) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 62128917192777) (lf 9445881518900173848766) (lf 918821193724297246)) (node (node (lf 1400999) (lf 9445579733737291612198) (lf 1400999) (lf 1400999)) (lf 1827019) (lf 3359055) (lf 102262903357492))) (node (node (node (lf 2483200005) (lf 1098994319904112696) (lf 2483200005) (lf 2483200005)) (lf 9224227824150620029082) (lf 15503777959) (lf 4496719912)) (node (node (lf 10268876933) (lf 828755793682972684) (lf 10268876933) (lf 10268876933)) (lf 57729259970569) (lf 8523800631) (lf 954846689523826712)) (node (node (lf 1400995) (lf 6789167521225479897124) (lf 1400995) (lf 1400995)) (lf 102762974726248130400632900) (lf 3326221) (lf 7516553256)) (node (node (lf 92487031319406406334308386) (lf 9445588743135569625130) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1843421) (lf 3162467) (lf 918836586081779770))) (node (node (node (lf 13356032135) (lf 8707610875103090622472) (lf 13356032135) (lf 13356032135)) (lf 69823216672799) (lf 16846282987) (lf 10939760684)) (node (node (lf 1253401) (lf 936852081955274764) (lf 1253401) (lf 1253401)) (lf 1679437) (lf 16443449529) (lf 1008889887736987672)) (node (node (lf 10847144904496058220550) (lf 9445534696641506197540) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1777863) (lf 3162411) (lf 100059182432300)) (node (node (lf 64324987412517) (lf 9003074055346641010738) (lf 64324987412517) (lf 64324987412517)) (lf 1153045214564942040) (lf 3252619) (lf 1008922872280514644))) (node (node (node (lf 11476885643) (lf 8781496930589865377800) (lf 11476885643) (lf 11476885643)) (lf 17114325175) (lf 15906668748) (lf 954876383787122766)) (node (node (lf 1269899) (lf 8560136005003482988558) (lf 1269899) (lf 1269899)) (lf 100949364644900102929465358) (lf 1144052310303654074) (lf 86868935147550)) (node (node (lf 10994736873683535806474) (lf 8781505953182282924068) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 6510288969) (lf 3277113) (lf 112157702848556)) (node (node (lf 93696104730989123407855638) (lf 8781587031169715273788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990851) (lf 3539327) (lf 950352989795991572)))) (node (node (node (node (lf 1204363) (lf 1044951123436044330) (lf 1204363) (lf 1204363)) (lf 1515673) (lf 15906676901) (lf 878301993499017246)) (node (node (lf 5435924489) (lf 828752495148040204) (lf 5435924489) (lf 5435924489)) (lf 125907840344261) (lf 13577380161132188991568) (lf 819738698689380376)) (node (node (lf 999903581552427150) (lf 7674674278363839266836) (lf 999903581552427150) (lf 999903581552427150)) (lf 114912858317001) (lf 70927023841377) (lf 9371954882630858309662)) (node (node (lf 1564839) (lf 9445534699940041080874) (lf 1564839) (lf 1564839)) (lf 2056395) (lf 3424597) (lf 123152819290164))) (node (node (node (lf 11074084997) (lf 828737101985054728) (lf 11074084997) (lf 11074084997)) (lf 33539064504365) (lf 108807456308923179341512744) (lf 13086654508)) (node (node (lf 3691192343) (lf 1044928579017981964) (lf 3691192343) (lf 3691192343)) (lf 114912455598217) (lf 2023607) (lf 8264961083723387158552)) (node (node (lf 55528894308389) (lf 7674611236765148987428) (lf 55528894308389) (lf 55528894308389)) (lf 9003002018649834406084) (lf 3473695) (lf 102258474123304)) (node (node (lf 837769598262853778) (lf 9445831937515448074282) (lf 837769598262853778) (lf 837769598262853778)) (lf 794719) (lf 3342697) (lf 1008908579434659898))) (node (node (node (lf 4899282953) (lf 7674611221371986198536) (lf 4899282953) (lf 4899282953)) (lf 1564859) (lf 1941613) (lf 113262784528436)) (node (node (lf 84122774184073) (lf 1153024867290284044) (lf 84122774184073) (lf 84122774184073)) (lf 59928551661581) (lf 1153056760913395896) (lf 1143997876692549656)) (node (node (lf 1035927981061849222) (lf 8707691955289546227748) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 2023635) (lf 3309867) (lf 8321925164)) (node (node (lf 31339638464533) (lf 8560136028093227171896) (lf 31339638464533) (lf 31339638464533)) (lf 942183) (lf 3375485) (lf 1144037459111051360))) (node (node (node (lf 1171471) (lf 9445588724443871952904) (lf 1171471) (lf 1171471)) (lf 1564857) (lf 13503584177088541573222) (lf 123156241973344)) (node (node (lf 12550660251) (lf 9445795893325266255886) (lf 12550660251) (lf 12550660251)) (lf 8781650092566125297806) (lf 114852675792889672658288700) (lf 900806791724957726)) (node (node (lf 15771984011) (lf 8707908128071660404772) (lf 15771984011) (lf 15771984011)) (lf 14564368537) (lf 3506491) (lf 1144027563506122796)) (node (node (lf 101717107957911) (lf 9445777904215524180028) (lf 101717107957911) (lf 101717107957911)) (lf 1876069) (lf 107212584615960) (lf 950360687451242532))))))
set_option maxRecDepth 524288 in
private def p15424 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x72c526400782b6001c0bd4037806e21ac009884f01de06f40ed8231045221c20dec201037a217a100c19901dd06f607781bd040621c452e81410a86176c2ab8200848f01dc1d2420384f603ba100c1a71422004c427812b034a05dc0398846837b03bc01b886b0026213c0b0819f10a903be07781bd01de00dc4358013109e08040ed824d10e108060778201044221f401b886b0026213c3f2824d01f221c412385830bae151c0a0816110aa080c0d08847024204543734201849600dc43581390026213c1008726849700dc43581390026213c3f187e502c205bc42a8883086a057c00d805700aa070c1f384a9088a0e0c1b7420183be0784100884881df03bc01b886b0026213c0b788830fc61f941258885082611bc23983f108a611441de8a2d074906fe1f8846e81df004c42780ef10be02cc0df40ef806e21ac0b9813900f203bc11880370026213c2a785dd0b721a6450980a90446071444484a1095612a420786370026213c09587e5032e066c0ce8855110e0bfc21687410a320f8423e8742837f08c439340ef806e04e407380a9037e0324077424b8026213c2058231006e21ac095816110aa0684423824b032e217c225807302ee156c2eb85470a71092e009884f0493064c4214231806e21ac009884f03be07844248889044704e452441418026213c0958a570281080626e888883ff02a40fdc139037d0796267888282e7004c42781970332215443e8161066900de01b81fb0a560a24445828310e221f40f6822103ca217c0b985590bba161412c825b022a141c52a41e5806e07ec43e81e50fca14ac0ff8a170512222c10082310a26088c08a824884471bec0ce8507110d05ce009884f030604ac1118a6302e508be1ee815a83cb14ac0dec475108500de2958013109e06f444280370322061c517403794be004c4278843006606f4442803709f22224207852b044204ac11784fb03c906f6295824b01f206f227cc139081b129c0e1424b806e04e425581c2837b00dc2958013109e1f8c3f281bd05ae0b8c4408843082200ec12584750819135e2d4859088eb004c4278185031e28ba206c2210026213c095807d0a6614c42eb85db0a8e155c0a3822f10e208ac0b9885e849701c4037885f0493066c42341fd83fa210a117c1390026213c0f38561038507f60d28095108d07960a385470bae160c12541bd806e04e40e183e707e211d201bc52b0026213c01b8a5d10e208ac42f80b3830a210a01bc0130152212429581bd014608840fe887103ca08bc44282491112106c009884f006e04ac05942498026213c01b812b081e051c2a385d70b06091a117c0a9002607f40f28871109214ac110884f025611742a385d70b061034054801303fa0794427812b109211742a385d70b0621c4295822109a2222c27c824883fb004c42780a9109200dc29581bd015a088409587e30fca2964115822f10be29940f4888914ce2214521855b0bae151c0a184d509ae220c0fe816510a9299e20d84b509ae0eec1a083a505c6114c23a4a658026213c09581470a86176c2ab817502e61134531c07314ab221c0d488468a570a0c10d81390a5606fa29cca55028d02ce25a8333016614e42e5854914b2051a530ca5d14bf0a0c4384a5d8026213c0c7884285630ac40144a5b80e201f2111c44d04452966009884f081e2224009884f080e291252bc013109e2956019884294a705845264a5189b20dba527c4150889293626a886a8997015c0af41fd83fa04d425384cb0386006c055815f144710dc1b744e5808a288a26ec4a7141d040e26e835909c9040608181010051284622688868ac3129c444453b883e11ba206c88909f6092a19ac12d03e605540a9842d0096221c0d5884685370a34206833505350b9e0998a1085c70b9c17183a48a5f176c2b044198a5e14ea0a6c13308320532155c28f0555292e211814b8266052a524c0a90055291e2ed854c948b1354441452d8a5a1542517ca2f10bd290e2258174898f114422983a482bb041c1d240d387fa00a40ae83fd0052131c069820c9483153c2ee8558947f01c40bd8447089611bc4424a3d88aa11ba0a7c133029d15ce2b085db0ae528de51b8530947704b40aa4a39826610640a54a378bb6155a519c54f0bba158a2dbc04302910bc61ad820c85d70bc41c882ea8a6b16a429a458f87760d0a2c5c5d70b1d14ae05480ad021100ae25381c4802704cc51088810292052c0218849108600ac009828d02660f9c1ff8419083e108c441888511120b7c19a829b0b16163c295852d0a9a16dc2998a3310be28d6038818d00f928ce0ce819b032e221c4238855089210a4025812d07c2056c25181ed038621920a4c133029128860998047144128c62eb854688bb102c01b814680f3117403c8180945f08ac438447788aa11d2239c47307ca11da0f2c84f10e207944244a2d827203d407c81c49457012421581569453211c04a8842944f03cc08c4a2581fa00a2511c28f067a10841554a21884a053a22cc45908ae0e9250fc0f501ee00a250ec38501d9286e2d68a198bc6167216ac2d506010bf61e482af05a20c7c17e423589e61452077c21d070e03b2073c0ef06b6039a119c235074608ca50bc0ff02352856079811a9427212406c886a9423010c0a74223825e088c0ba4a0f8152070a506c12b0285) (q (ReplayFast.packedGroup 6 0xf1c1c0820284b717b42f541bb8e7205540dd80ff021d06ee0dd873304b605541db87350a3e03fc19484ad06e209c42d685e30b3a0cec057810884e30dc41c984e906520f0c25683d3059a09c42f585ed0b36177c1de833709fa0b6439742cd81fe0f343198a17046e032c068840c84e30f0c12782710a1612dc39441bb877603e40dd4285817204320fec3c3096e095c285415b878e056a0ddc10f02ab1ce4393823d095a05541e68367078e0f2c1b286e10e6a1cec1d6851f09d213fc2ef85ed0af2093439580f104aa0a1411387290362086c132820882b70df41d981fc82ab06ec37083c502b61ccc1dd87390e4e0df411e84ad0c6618d412682030e561cd427580f1075a0a1439481550e76147c12a84ff0bc2177c2f185ed0a7a16b42f785a70a1a142c23c834f06920d2c08b83d3071601fc1798303059a0bfc3984155843612fc258837d0a4e09a427185130a2e10bc1d18154850b0eb407884eb0366094411385790bda177c27f85230e6d06ee0ad873307761ce439384b106fa12b431980f3066a0db406280cb01a21a5c0e1872904260934101872b0e6a06cc0dd83db0e76147c12989d5050a270a1edc4b10c6618d42938517090a055219ac15b0e660df42568a150376080c39a41bb849e1ce411e83bf075a0934133826f0e561ca439d84eb0a3e12dc0dd84fe866702dc05a802884b70ebc39c4249876e0f5a0dec5e30bc1056e0ad8739049a1cac393823d095a096c1c383810d2e1cd409286e101e609220adc739049a1cac27583af0e4e0ca411e84ad079a0f1c1e586e10e6a1cec0ad83710a3e1a5c27f80b10bca06f419d425b8e7209343958727047a12b4101873504b21b840ad81250d2d0966101873506e213ac1d7832901e6092434b821f018a2854075826f015e1cec19d851f0497167c27f85d90bc909261b884eb075e0ca4058833b0b4216d42b585e709fe147c39d826f023603443948213045f06cc0f54203876e07f629483d683cb0e1c10f8174837b17642cf41bb8a1606de2f085e30bdd05ee27984bb0796149c131851282eb0314075415b843e08f41c384ad049a1cac0ba873b0976056a0bac4eb06e20ca41d683c504aa147c27f85e10bce178c2da85ef0b42142c19d84b7015e1ca40b9c0c901d5056e19983cb0a4e138c20a84b509de09ec2894155865612cc22c83fc828716d42a0414189d213fa09fc37d09bd03be01d814281670dec1dd834080e70ee414e834080af04d421b84ca806f12f4511401387e20fd405681c4801b14bc2a1400783fa21f401b88650026213c09580b31112075c20784a3000e089442f819b032e06744238855110e012c0fa842d02b615342a785db0bba150c2b181b9000a051c0a2816114c221aa003c03710ca02cc44484a30026213c20781d703fa21f409587e30fca03bc42f800710aa04d40d181a10282221c423807302f6156c2eb85650b7606dc0dd81ed03de003443583e1084e10a40af888300ae01542668a50800f03bc42f803710ca02cc44484a30026213c0eb81fd10fa04ac0fa81b70ace172c2a9855d027e211c0d48887089a10b4003413f80e6012c117817a81df00dc43280b31112128c009884f03ae07f443e812b0336065c0ce884710aa221c0fa804b085a06dc519815a8167004c42781bd01de0ffc2058885147a06f407781fd10fa00dc4328013109e217c1128173108e068442a80b303ea156c2eb813e816707f443e803710ca0894009884f037a04ac0598174827f0f6c1ec812b0aa215940aa813f036d05ce0fe887d006e219442f822503ca221c009884f037a03bc2038883025601cc0bd855b0ab2135426785d70bba21ac44585510b0a141c0b941e5837a03bc1ec81fd10fa00dc4328013109e04ac0ce81a30352217c42a8847044a07d4025807302b629040bd41bd888e0f740de888703ca2214100c41b08dd06f6226885f033628a20a0c1970346284442f40ef83fa21f401b8865028203bc0fa81ef10aa21ac0d1888708522912077c1fd10fa00dc4328013109e04ac0778887033a068c0d4885f10aa211c112842b009601cc441817b0ab6175c2a88a5302a503be1ef81fd10fa00dc4328013109e04ac216842910aa220c0cb81a110be211c112807302f6156c2eb856501de06da0a0c1bd110a07940a0888683cb07f443e803710ca004c427812b033a068c0d4885f10aa211c10181f50096156c296815a828306f444281fd10fa00dc4328013109e04ac0f285dd0a8a1564101885f0336065c4238855009607d40ad85510bae1724100888b0026213c124819710aa05041254231825606d40028146828300dc4328013109e072c0b08140840704ac1128187148505ce0fe887d006e21940f7817310be089412d41e5837a22140fe887d0b8e079444582018a0e123423f41e583ca16f40de88850916004c42784d1087a05bc43541bd83fa21f401b88650026213c0958a57083606f44418a3d10be0894100885503460684443884700e605ec2ad85590bae17742a385c70462222c101816f0497134443542318a0e124423f42038026213c09580b3028508060fe887d006e219420d81bd110628f442f82250026213c09581f502ca05542a785dd0ab228fc42141bd8836295c0fe887d006e2194009884f025611bc22a885f044a210c0c28a3f0ab6175c2a3814701df) (ReplayFast.packedGroup 6 0x1c6a2e6c1290db9149629283be8b971c2c09186c28b931c0c2e3c1230d7116fe1d983be8a071794281456b877a043a166c2cd0bed136626c856a845f090411745bd8162246a150c25b0a1902ce15080bb0165149629285aa87030e0423fc21b08fd14ee22a853a8a7f14fc17c45bb85260e922dcc23d09fd16d625784ca8b6709b424385168b5310bc20645a78a26145c2d284e309e213bc217841507f9169629384dc899713ac26545a1877a0e9208cc41d054d03f607e8085023115b6113856d0bd1167e16982ee8b3b031c03442fb855e0bea2cdc0c901d90ce61d4837106220a5c19c4599808a0aa2044c2a9083a0bb2041c083011200a2288c4bb0a21165e25b83c28b2b0b441804593818a0f522c8c36d01d9163e17985b08b1b031407640c3818e030a2c4c25b09a213a423d8509069a0be21b4c3690601037605f821301b914b629684fc8b0f022c1ea458586da046a2c1c3af016212bc19d4581873e0bba2bdc4f30a2514fe179853e8af313a42844389871214222bbc17d047115c616982e8866f286c19b4339867215be50c85ad077d142e079810a878713a41e144e18872138222ec0f307a70eec08543c5897e1382029c05306dd0a8e15183da858b106c20e84db06d20b12077c41101dd0a66228846e837305ac51541b5825611720a9c12d02a504c609881b882ef04c40da4157825a055a097c12f02ed05e60978178851b0a3414c41478256051a19dc32906750cde1948336877f0efc1e943c38786142a08bc3c5022d14261e185088a1f0f0c28742f987820be217ac3c105e90bde1e082f6828b04ac0a2456d8b1216022b4c5dd0b1915162ee85448acf17642b445658b0e17322b1c5870b7d15862c385928abb172c2bb4559885605660968158884f0efc2134557803e071219fc37b07720cfa2a9c0f309f3031408d429b870e13e2059c32b016500e601c829a87ab0f34513402b827200aa11ac3cb04690b561e482d485530a3c154415f826a057a1e3c3c707a90d16195834486830cac1a042a7851e0a9a0c0c13703010bfe1e482fe85f70f2417d430187920c02288c3cb0a2114561e58514838b04e40e241c78272071a0e1c1390385070609c81c08aa304e4507411f879a047a08cc3cd0231046e1e6811a8a270f2c28945178796145a03cc13700f1030e0148333018603a22a6c51b0491151e026806500220242090c3cd024115061e68a148a7b0ef4085401b803602f208ec3cd023914e61b680ea80b303ac073836d00b2138421c82ba8a630af41b7452d89b2179a165c36b059514ae2ec85948a4b17b41e185eb0a1514662eb85648a1b13b41e18253096e142a27cc4bf043a138a19cc32906710f5e1e383d685730ab415c44dd8976137a26cc5b50b4113462f68596867f0cac19f4073865601ca266c5d50ba5081e1ad836d09bd0816102836d040d132e12084fe898302e4064837f01d508de1c98395046d12f607881f7044e15b4241c5e30af511f627481fc850b0eec14244598906111a1a8c2ad0bda16941a844478982130c1fe434b8656163a179c5d50b31099e1e68275142d01b603682030e6901b6036872905e603d6079826680db03d439c83ad00da1cec27487370a360f0c09386e108fa0d2c2f583830bda1cb42d5842786ee0c5c1e9434b81ea1ce4036873b09d21cdc28d847d0bd617b42cd84470e720eb422c80c501d602e41a584270e4d128621a8444887b287c0874271810600a207ac27104061cd422380f304ce1ca421e845901ea18cc1c380c509be03ac23a84b901721cac3938a0f0e6606cc39c84af13b109261e38381049111fe25f84de88fb0f341e184b70a161424127825308f61cac39880ff011e047223ac3cd04c2285a22cc2030e6a087c223c1290d2d10f6101873500da1cec28f8738886f17642b74427895e1cca036c0f50976149c03684df06b60e1c1c086970e6a109c12cc3cb04b101b629384bb079603d410f869700da136c1ad83810e6a0494370825984de144c1d1811a80db1c9c10f869709b2080c03684270e6901b60bd872b0a4e12ec1e580f50c6618d4137806d0e661ce412084af04b110a61e5826f1429109e09286e0881b13c427783fc87c30f2c27982750a310d0e19583b906850cfe14e833e87bb104c23743db86560cfa1d9c5b50b6501b619583cb0a26145c1c984f109de10bc19f841707f901ae035800f00d90e2e217834f882611121a5c0af01721ccc194837106750cd60d1820c82ab120c24283fc81eb03d439d83cb02aa1cd41c08525049105560aa82f3824e1b820aac155049e03d439d84bb0796149c2898517074606a408e4155824e1b8407a873b09760f2c0aa86330a4e05ec137872b0a260a2c252821b0e721ca439381c1048206cc4e541bb870e03aa07ac0f50e7103de10981f681eb12b40dd872b01ea1ccc10187350a3e13b41d780f709fe09043934267879a099c068811a81ef12b40dd872b01ea1ccc10187350a3e0dc41d7832909da0f0c0aa85e10bce178c2da85ad0bde16841e9833b015e03dc37081fd024a1ca434b817384360e1c0b940f781e604341de83130e5d03d61dd837d06560554319863504061cd41798697050a02e410f80f701ea03ac1a080e7018e010401442f38776049437082d981e6043a166c5890ae106ee0dd82718dc2080c09387348407))) (q (q (ReplayFast.packedGroup 6 0x1e9a3d2c5210a3e1e9236ec91b0dba148c36f491b8a42147c36d42d185fa06a417d42b385a20aca48cc20105dd16ee19685ba922f287c1d2490985de0bac1688324910f25244c2818d115905061d6814086831084177431f89d6119444342a5854a0d0202ec05d000d0bee168831f05f5164626282690a2d15de1d0810a8acb02e407342ab86b21642080c1010aee00a2154c41d055508ee07c823a808b011415445558aca155246dc54502891cce399849c918f107420d83da917b0fb423748b981f209342b548b5875e092a445c3a1021d22261fa846e910f090c28042e9875e221a044c08905d11b4614e83d68d8f0c3c18d86c68d931b2418486d085630a4415848878162092a442c56d099500de01b815e88e30f8c238485580862152441c3e507ce13da440c0a903891e6e3cd860e90fb11540c047ab8f56095412887b28f571f0412b87aa90e3129427b486b809a0192066c205041a03340e2486589d613a43e0485f86aa0e921a2c41b083a0d1242ac41f029d0ace1598300846b098c11a484f8bbe096c23e42f186b20bc2424c1290db50cde1888297066e0efa17fc2ff06020abc1934847827a25b21a5c37f0695210e23384690f8520ee148832d06dd030e1ad80c2905706640cb820c8a730d6429c473987260e8c085468786be0cbc0e2820a85ab17bc2418226810f021c16a461f8c3a187c01440e9818e0184074434b81720d2a2c4c46308d21bda179c52105e5160e28e8588858b104c162457b875215ea154c421055115c601f8148870314a41c04475877a15c2095c3750b0503be09580ee860f031423a42f5860e0ab417a467586f20dd433e46738ce6196433a84670d0d1cd60d9870a849712bc12547318b7e179a125c24b06751cbe1be86b48ce719cc23184690ca919ce33984650c95142e1eb83f707d212d21ebc3bb0a150ed61da83d68e3f087c25d85270e71169610f83870b491a263858921039624322dec1270246183a08dc11b14391616398872e827704ec39581910e59142e1bf873489bb16f4290852307fa146c26e86890e3e1614285471f87960a3c25d871f0fd70df41dd83408e3f18bc25a871f070e0494309471f8e3e1faa411c37d06811fae1968027052200741b784df043e035226ec5210a46146c26e47e5870e0cb414884bf01920dba26ec3fd002e009c34484dd01721f8e094861289bb12d405e821f070e1372393c21f03751c7e10d84de8dcb08a40e245bd87fa19841fe851b002e009c0a787eb0cda07142de827b05061c7c37287e30cce06cc32887270c751f8e1498291040a12fc28b868508f606843f1471f850609ec00b814f0346194431d8205027a199c0d9871e8dcb19b400b8027004600743f286e50ca218ec09e8945044a254a3f7c4bf0a2d1f964f389770396274a2dec027038a19b42de827f0fca099433347e58cda06cc328823f1382084431d45bd802e053c28d828f003a0a2c10d821f02be18ec33381b30fca1a1425d86830b7a144c120837d072626244a683db02ca13544e647eb82f61faa2dec6830c1e198400b80270cfa12d405e84af0b791fae34287e58a3a1a0a3f1c3010cf11e6e09186288af70dc41df452d875e14b419d42a9867a0aa2139c2730af51d66217845707f91d06232849a8e7706143f5423b827204dc11d41b98372205c0c3883a8373060c0c88822825b04b40dc46e5826e06041f980288d3720ac0c287ee88e30fb4238446b886a057a0bbc43500a2057a0a3c44b025d00360bb800d028d1126224846a82af00f4034404b809610b40ab468b8d361b94094868a8d37049c091869a8e730e1c2714737805e28322f9c0331419163e2c7891f12ba07544e2458f8b1e24640ef894e8b1f072c0e68908814f0b0420b8041055101d6053807500510d1e1bb83ad077d0bce185847b05e614241a4834d077e163c17a42f38be617d417983b305ea0d1c1df42a78082105c16082a68e6b02e41a04733899a16c2398c73112d2061446b47318312060c452472f935622f40c7893e8e571cbc39588b9030e2282395c18d0e551cbe46d896d030a26ba396c72d0312063c4a1472d9182060c45445cb91be06144d940fb8b9604a407d472b832624e2394c7290e56061c0c288c68e5725440c6889c8e53266c49a819311691c9e09e871f8422252a385c70b0e3e25540f189028e3f07840ef891a8e17271c48b81e912951b8620f814a8987145428b84c30819011e021804706811ad61dd83da8d331a6423284630eb11a663cd84670ebd1a5e1dd85e08d2303e40874637823e0e841b5830084e3070425584a90a25033e065845d0a8203cc08e80bb019e09c21cac393072a08e2039c37b00e518d612187a0888f032c08f811d019e2892089c4470a2d04260848395022518ce27584fe8ac7103422cc51308b214522a5c5630a9517de27685248bdb03fc08e411b86b60dac16440fb824e1a42065c0fb0196046a0fbc1d303ed17ae079810c8bd30e7c28a425986b20d6c12c4585872a0e4c1378585078309bc289435187820d422f2c08f0239178e0d982510482272a29fc53f022d178607c824d0219136619d84d903d508be518853280371364117400f801e006a2eec0430bb7108c0a745d98db2048c38f44338022007c05e4431886610c41b745d787520cea2eac6b502461bfa2e9c6d50246) (ReplayFast.packedGroup 6 0xa4c196815d820a05721e6c28f07ae087c1fb83e9096a0a0408142d9861a10a20f5c203044207ac333826505b107ae1108017004e008c00e81eb05b2049c2a9861e8703149c4b842d9843e0fdc01380c9097e10520f5c017004e008c00e8265024e09ac30f41d5946e051a003c325000d056e3858689039a07544b140dd81ba198c0ad83f707d212d41c0867901ea140a06ec65f02b619dc00b83f7004e0fbc1f4801d03da07ac30580bd01620dd433d84b5095e04ac2d184190c72057c0a780dd1222058c48641eb840619e4093899b0c49056e14783d702b619e40f5860b0776049416c862483d7056c33c837d03d6198c25f83cd0a07049c31241eb83d6093433541eb8cbe06cc147867b09d6088401383f703da070c11e815b0cf20eb400b83f300460fa41eb83bb0e5e19340c0814f0c16208c2568213015e07ac394856708be140a1e6c3cd01a220ea29ec0af02e5149644f88b7030e233a262c4c707b90b2e50e8385059510a61d689450b690f5625785d6861703cc2b5423b861611ec29e40f784a612dc07b850c820308ec08042cd84d2131410d85270882144a07bc2cd01ed0e261c482030f110e261c4898e81ef02fc0d980f68713196432b800d04061e242cd83710752176c37c80c50bc61da4183877107aa154c214824f0f2212dc2768525061a1df42c380850711178e2ed80f50df1176e10181270f11166e10187890ebe05d43c2454d8432166a0d3c1a9034e220a023c0470bb500362a6800c8b4f09ec4e8400d801a253400685a70a3e148c3c745a78f2214843c64415838a0822138c12704b304a4346400d801a178c32b865904e2146c25d86af0df209bc12c85a6866b105419a46af8cae196409282730d5d1d7e09386f88bc700343c4401b895e02c40958213003516a609186f4888312ec1c1844109c50dce184885286d70dac3934335897625c42d48512801b09c400683350a4609b425d83870ca619544d54335801a1944327827389760dca006c2710a36003413b84c50fde10c419a865104e50cd613882770862146c3f784c50a461954139c9ab06b60cd2006c00d0a4609b4138851b0d5a194c32a84bb135609644a5400d84e2146c32786510ece1aac05f817b04da12ec3b68971135616cc23c83830ef21dcc12c86f501e2094400642718a9a087c138898f0f1109c64c4851b097609b428983a312e2086c1398271043e27342a689cf0ebe148c3b385e304da06a408e49cf8f0e04a435649cd8a9a262425d851b04e61db43b885230edd271e1d18393021d178e37a82830bc51d7e3ad85230ebd270601e80bc9313146c124894d043e262428f898f82521aba4c4c21f02521ac24a6c789129a1e2a067c26b019d253628e8786823f047c08e836d07460f0225ec1b30979252e3c381250ded1ebe22782008e9b00fc0a74119808204622f4c219098a083229ec9890af50e26199872686ff03cc29e4175877602e41bf817485eb0e2417a43698bd20da22dcc5b905151c2618c852486e709b410f83871355092e1d7837304951b0638486c1040604a43d747098e9a049c4cd87088187030c076474d84061eba1b7c3950d210af61b782bd01d910c609c813504090d8e290851d0e990d7607f84f304ea08e21abc36306ae0dac1ae8431057a1112005c1cf001522f625f821d070e0a6c26f84151235161e06385868897112c038807d025f28dc0974885865e07122b9c2511109156e064820d01da03ac29fc05102ad000e0eb82250005014e06380528a330f8c45e44a393ca25cc0b08996861305b40b3892e855b263c0b089688463079c4a541d383a607220bcc179039e07844a6417992b2075c4e0400d855a0c24040853e8017085c2b984a2800708c42ad81790006002c006423194621464118486b81c600f443549c58816064c2f949c3843612fc104478388d2118c3c149af8192082203ac075023d26ae29385a6933709ac2a942d583660b54286456d84f60a1c14189ea89ff13ac2b684fe910b13ac0d982411109262617b85aa80c3031c0308a1c92ef104c08149718976145a02bc52f0945015602b815f00aa0dba0dac1e90369257600c801100d11cb600c801100c91cae395872d032a062c44d44a3894604c20a2c407028925560b0814485630e14158802900c20b1a2f2c26b0bc9254e19981748b3b03ac2ce80e68d2f02e434b495192a2077c0ea89c892a3248c0e5891c929f090449c49458bce0ecc2bd493f818a10a203ac387043e03b4075804d007a01d20a6c03f029915a625381c0822f03c40608251022d1016202812d051a15a42a741d188b606020e4c1c912aa273c0ed89c6839307244b881cb13c507260e481d112c5245e07380ed016e0d841b380c7122d0ff609983fd029d16ee1e680f30b7524ae05b810885ef134412d82f68bd7086426041758aa617ac13c8174920b0e1c26f41d9920a07644b1488381e60472259c4a5110612d2221c92b13da077c4c3434d86560cbc25a42f981e6093408742f785f20bdc1a68388811b0234159444188861104206431f875a148c18f42a389660df415142c587060b122ebc3710bad03a61c280e886d30da428b491b894e12d236fc91b0dbd24e61d6837104950ff600b83fc92330cf448c4921883612d248fc4fd03ba14023d4c4e90a011e9e198832f03851e963d287a90a46)) (q (ReplayFast.packedGroup 6 0x3321a9c1cf0ff507a622181e903c2078c48741e9924607a44b2433f87ca0f9c2ab8180803f07040fd83f1003e060219bc31d093d0cc629186de865f0c741898748865b0c74398432193b6259c19081e103be27c411189248643276c4b381cb13950bde25d851285eb148c3aa411387c60fb40894075818a01d427c42f3838215a42548904856f232c4ab8185133d0aa60e581cf130d0a8e15182a91276063445142a98326061c45d42a391c225d40c289b484d314940c68193126d08a62458448842f102401a828c83e306140c48802835b001c2b1848882ab13bc2788155022505c600d87d6829b02bc0738951029a05664b281cd12ad04c6098885282a709a42c881a30545054618e86c0826326440b8892e814b0cc4442405780ae150a017c36106a603b2000c7e7005e00042b887f8809301041544009880e0594215843e80030004409804900120cac19880e3138100c615b803080130e741c7810a80031f9c000880f012a06843f94001841e0544000800903b6072c0a981ad102a08a44084049805e1f9a004c7e702c200040048543148e14bc01785490aba012411e839d071e043a024c815009220440f880a507be28ea052c1f106560cc409880a50fee00f405e80d7042d012619783310dc900be04e87e0801300241ff840f069a209a000c151041e0d7c1b0820d103207cc00084110816103c203881b1042209c40f86c108e609841728825099e20742498828800300042a7854506be083c1b08151041a054c004c95500661f9a000c35f041e0d840a8820d02a620640f98161065600242978543000215640ac881f07b2255401d802f1036029c3f0400182c20cac000804912aa05143f08411103e029c40d415383961e9c4084009903207cc0b08a3b103207cc0b083df05e62044098800902a50bce1af820f06c2054410687a6859f0d4c42f42c9885a012c2aa8480858f0dd4296423188360d320e9c319063a1f1a0e4c3bd011105e60e981790391074e0e98230854b23744b78193140109be3cf813d0e9500c60188404823f09bc08f42a3819217a2133c3ab066d06b619881ac84c3113c1ee422d87720a8a069c43101a5088636386c8835b0d8434341418a3e0502005c3af0b690016201800b042e001446d85748297049c094870513361aea08ec26502ed02b611680ad005503fe1dc82a481bb0c841da832481a30fc41f284b48023052c0a483e500220602048c8e51416064c4be40238772246200ec3e106da099a003c20301a2001c336801d02f61a1200ec0d101fe18a406e83f300460fbc00e8505023a12240d6808101221fd447d82570cce1f942de41ad81a2001c12f866c823b034408e80dc81ff080c06880070cda05ec34280dd01fe047623d868081ff098407f811d00fe05ec34286510d020fcc1fb83fb07de0fa418784dd05ee173c3a0868281a3034411083cf06460074011809101ba0c3400382c702f60b2404086230c5a18c40d6862e85930fa41f9846d061a19cc47e42c787d20fcc23686690ce21884337808108c623f2110c0d104420b1c18387e2858f088400386708443088406e83070252184430481ad02f618520d6c3ab059e13a417940d1844203741868127025203442fc81ad04c2184c30a85ff0bda147c03f861108f6160c2e7874081a30884068828f07ae06b41de83070bc218c43138619015e18bc28f84e9048a24e2109c4b704250ae623d84b70a110886003822102521812110c0071336049c310421388f60bd20f5c43b0571071e1dc8822835b13cc1e58293065a03e42d04121836e140206ac1290c5103464cd861a80cf0dec35a4027930a23ac0c289bc800f07ac00b801d004e019c06e80d1061a080c09486070bf6017c00340278426149c06e80d1061a12ec1e581eb04060a3c00b8291003a0e0c41d806505920b1c19180270242135419f812907e60fdc1fd83ef07d2184c30886010c1a13742144027804e00742c8851704de0352090c21309760f2c1c1883b0a4e081c256820305220a3c0f5801d002e0194164843901ba034418683f307ee0fec1f783e908f209b428984e70252184c30883ad09ba12742e881bd0b71034610984bb03d6080c110801707e60fdc01383fb07de0fa400e860f0a4e1e6c13783c112e20e8c06881c70d021374032866707de007431d815f00b6216443f81f510cd034610d80d1041a06b409043a781ea1b0219bc371066d084e06e820303d60f3411083f307ee0ff427b84190cc2084c1d385bb0f35084e0f582030c1e1e6c12085bb01ea0eec333867d0cea084c0d984af0162136220cc30d0a3e16f409486010bf210a42dd83bb0c190ff6101868303d61f8a1e6c61502521a120ecc26f034e25c20adc15b0e16073c0eb81d8827704ec39541eb843e088401383f703d607b40e3838704060a3c00b83f307d20f5c1e6814f096a169427b899b08320ff420a87350a050ff6110802707ee07b40e3836509be09f428181b310610f3610181eb079a142c10f8221004e0fdc0f681c707fa05344cd8503036608c21fec3f307de080c0f5850b043e088401383f703da071c1c383e90b1a140c0d983fd046307242b3823102f1159e0e481dd02f1142e147850a8a071984093861a883309441298630879b0074011899b01220fcc38f83ef03d612240f68221079a06040af81ae882b) (ReplayFast.packedGroup 6 0xbd43a7428d8346067c4b8425788b60024215819d001210ac0cc8971001a0a9408985070fbe05ac2e64249824e1a4a117c3310dae147436c4229845227ec24689fc8453124424a8a00842f1fac25a41d5932605844f041c1855a27720dac9a113c2061c4ac416b843e0a2a0afc15f06e6262a0afc15f02c60c244ac415f909a05844344147827e12344b6899302c621d209fc99512de058c43b412d825a27dc24689f4825b124c24c8a00812f025c09689df02c225aa098c8f702ca23c2097c8a102ca2362096c09702d205944ac4119812a0274422409f813e04c2089c96713de064c46a40ef8b22067c089815e813f027c0b2816b1099027e4b5887302c6264204bc991125e05bc4c5409393ea25a40c988d680fb0fec1ec4071896204fa037c25304ae1c32034c4ab0381019628f884880970e8c2b5403f81820dd201dc26d12e1003e0078064805b1d44016874a806b271c288403180d201ac1c38052805b147c3a94009806a002424e84a8801300b401a800905ae25cc01f804b10f6068c4cb816513fe0e2c15a82c113e600c401d8411051a26cc2b0853711be06140da404b92e6058c216403f92e600d4016800905ae00fc43d80311366237c0198185036a14cc5188a0d01de101c4f989ff05820e2a01fc03f13f2027c46f403f92e600d400482d705ca27cc46f8411006226cc0c281b5045e1cda01ac009009600d451082ea806b00b4253887b009600fc0048a0311be0b5c0d4819d11f226cc037818d028e157c29a8a35006a120408c404b8012237c50182d712e6064c01889b300e207540da4031833a00b600482d7005a012c24e887b00fa27fc049899711be00c44f982e505b5024e016804b093a21ec46f8093072101f651c804b92e6012c22488f90336172a025c973009626cc502844d00120b5c03e404b92e6025c4ff8407140a066c47c8197132e0594025854f0a8a17cc46f409792e6281400482d7025a025a03ec8df08b201f2096c02d01c711541ee409791be26cc22c844d00fb04bc0da402d805a025c2b8807c812f00b450180971366063446f409790f6125c46f407d940625cc01cc19311bd00b65028a0300120b5c04b89ff0452170c2c580e3005a21ec3a68423084a281c4f980390b6e249a016ca0500120b5c11485c50a6a1704523802d025a265a016c00905ae065c4d988df00e200b403e40e3940a002416b82290b8a14d44b980e31366237c0dac03314b5038e00482d70452170c5188973032e265c0b289c511bd025e51c8a0300120b5c4b988df0066025c22589b2812f25cc0048a03094e21ec46f803305ae065c0cd88f900de025c03e89f90a660b0c518806b138a128c26a80e3140e06d4493411980d2013424f404985860c9a004c21713e6002420e84a90e9a085c4f98009083a237c4b98049030a11dc4d94049842e27cc25482a713fe046415f89f9001201241dd8041051e092420388df006611642638533146228340b28997026a014421e44c7862601f224bc19b012623e2004c21713e6046415a84a9057e0a9c51089ff140627e424b88df12e600244cb8097072100260b280090a96271224ec41f0e99085e10b85710951085e46f81190952085c2398a02842f25cc01a82b5093a085c0c984d70ac2171429b807d00e201bc4d988f9098e02844fc44c7858606ac4ff8229140912f60a78043021112a643d84a7813a237a1c8c1a111f10b76257838883a70e44445411985ba237c12483cf064e27e408c81d288b301c4037845913650b7643d88df04920f3c19382db813e27e208cc2dd05b6280c08c89f2893f025447c449d85ba0b7c4fc8481857e27ca22dc5b7021111660cd88f88893025446f444781e61792221c26504360a2a216c1a3132d004e00983a487630ec43d44249849211cc50183fd885a1f741fe87d0885b10b43c384630ee906fe1f381be887f116c27b4431919a25640c989e0885b119423487ce8803231c20c41498ae2052402180e6872f0e5c36d84690d990e5e23284670d9d0a6e4b788dd030a26c2104c39705dd047610f80c9097e153410488bd023a0a6a1f7c26b0bca023c31b43cd897e0f32114c40104510f6e29383ee842f0b7c10b437584a212f215ec38505790ba625d89aa84271484109429386ea0ba2148c29105260f6a0aac15508b1017618c805c87f70fec3c18388885704ec0064419898e11ba206c4bf135d102e270849e8813137c52784e2880b104c2504209897e032410e88bd04110aee21d82ba8807103428843ff8706136a014c0fd011600a21fec46707110fee3c184670fb50fbe25d85b286470bfc191407584d601d21f6c103097212d21f1c26513850f8610e84bf12090f7e02082ee87b70c0400343d987b61c4c1ec899b0d950b5612a80f109da0b521edc203024e1f321ecc20302521f3216ac24105a90f36064821d105507f60fe83cd12d6065445343cd8322064c46c41fd91ce25fc0c789fa83ef13a425b80c104ae07f42f785f1037a10dc27e8501123e07da1e0c16513150ed6122884685530634436426984d2268c292818512bd082e10589c912ae07844ec420b855225940eb89ec823b047410541b184ca06c44e1439d870e11fc06481730446270a1bdc083088d0b9e17383e71101011e02383da841b12fc103820c82b325440ac890e86c312fc10640cd894e)))) (q (q (q (ReplayFast.packedGroup 6 0xc1c117405d80ba002c09386eb133605aa02ec05f096e017400583710752003412985f7061a002c093812900da1bc44cd86a680eb0b7419d406d80160ea41b884b7001a094c2fb83130252049c02c8075077a01b417e86530caa1bdc356808b010a0e144a9406d8dda191c322806d0d4501d6324864b0dde1a94036c587018a03f4041405f8ec6002c00681270dd203cc2f28765061a0e24214875680bb002c02e81270dd203cc135807e80bb0e24274805d00160dc41d4800d063a049c1df86eb0b5603cc12d85e505721daa02ec4b700160dc41d4800d04a60c742fb405980da0174095800b0752003402c84270b5e14ac18b837100ea06ac02f812708f21d941f786e880eb002c1d4800d084e16ac12d850d0c8619040b58075024e06b202ec00b0752003402c84270b56096c26882b5079e03e41c4806d034a11f410981ad060e1794035832500ba1a9a0d2c00b02560694117c1270dd1069602c800b0256097c07c807f9106179403f81a50ec904ae01a800b0752003402c84270b5a286407a86e7071204ac1ea853d0d1906b600583a9001a109c2d884cd0b5e14ac18b82b506e20f3c21d81ad066e0a5414b845f0dde0ef448441238252002a05fc2710015020e19981e480b3194c32a8059015e00d437b808300ea1ab2041c00d00160ce43bb83a711720e243b7801b0eb90166005837107520034041877706220a5c13383bf095a16bc29580bf0dee048c3568387043e0162091c125001502fe00583a9001a0dc4041877706220efc2d5832901e60e9c0f284b70d5a02fc1a885e50ef5020e01a837f0ded00d6093800b8406002a00ec0cb0106220a005c75b006a1d9c1c4800b0d5600743b6864f0ca2006c13b8123019e1bd201ac00b0d5603d42d4400b803a1db400680350dea05d407a893f0eb609dc3b3878b0a1a17bc0de800b071100d600e875b0eda00d405780b904ee0e243278651001a13ac12083af001612bc45a824b0bbe0d243b9825b03ee1d9c166878b04aa0f0a0fbc0f10ae500d610f875b0eda00340b981bb0ece00d40d9838905aa1e2c38f8527029a247200ec01d0d5608bc3b383070dea1a5c13b824d01f200343ad8389075e05ec3c581f70ad60ff2117c01d045e1aaa131c0c904320d82117c25d049a0f341b7401d849a08bc3c582630246007437a422f8b521d6c00682f907120eec1de84e904ee0ff411741e792b6079c4f44291895a13ec205427784ee0a4409486a88523049c4cd86f2850b0c641a3838884ef080c3c0410184be040213ac69b1019011e510804684af06740cd829084931b643e087b30fb2006c3d1423981f208e211dc5d302520922117c4af01620b1a059c0b3050908b61f684e2843b12dc1bb870883eb08bc36a413182621e7a074c6c10a3a1eca059c0b9016603a208fc11f0f7907c60f8812903e907c60f886d681d303a450f41fb824e1c3a0e0c313038100fe27684b7007d07d6091871c83e3049c34a41eb81920f8a0e0c31d0e2906de0db87250a421c820dbc5230a3e1c8a02fc05f03d506b602f82ba8357109c18b843b0e65027e135809e83530e0c25040ab84ea007600e80ab06b900160b78004834b148411d41a3843a1032038c4b900e100160e58004833f09b41744083811e001c04140038a36000a0bbc43f074905ae09486a082ab230c0c98948823f148c28f87c48227044c08f8006825f148c097413f8bce0c642df412f875a0cb418f411f890e164204dc51d0135044e13b815481df1194234871481cb01e40c082ef07ca1662070c32b080102ae0d585ec813f032c1bd409b88c60ec2032c1b70015012e41f82a910b500de1db854106b60f1a004c0090007000c0d08003034604d4148809900a203bc089849d001a065c0cf809f00ce019414d84910a0e1f7c145809b009600dc2e6409f8006026422181768097201439d8816801f12ec02585128007003c0898003089e09b42438485015606a4130846f01c2044c38f82c5023e01ac04f868a81c3003c08980030f5e0984243832509760ffa055c44f0266107c0d64035815607ea007c0030352044c00786e1005a0394097400f8226000c2278413085e0e2c24482d108d9000e01a80030226038422a84730a7611bc116803b043e00b404f872d001e21f41de85e0826314743d140e18226104c51e80038226000c050c41f0979026e00081f10fd100ee20d89768007000c01d406792d623640c289ac80cb259c4d4818511a900ee01d802c8007000c04f809704fe042443581ae8007026c13f84d5043e086c1c0800300d60b04035810900ce003e01e800e800704fc084836f03fe019409880a1045e016c429885d108221bc43c8863089a061420781f500050286137800c80cb0194094822e80cb01942e6409b82be044c14580a101360702050c1a501c1026e04d80a08263228404e884c81430a2c0d280a1111d04be09888f481c3104c1ab80e081cb025409740e180920b0c170816a806f0144070821901ca00da08cc4c909a614c401840998232223c04c884084530afc4ae416b86020c92097c12f116104b61c98580805b04b401641138226068c004816b0856095c51c822882d7065c0894147864a0acc193411388b6044a096c363054d044e004842b04ae06640ce800d02d608a40968381054a044c28382a7028e0ab6161806a854f) (ReplayFast.packedGroup 6 0x3cc0554047850e004c28c802b00160cac1dc8047068a01cc0e3846f0532288422a827505c60df4034836d081101a60158073088a00ac1a180ad0e4e0a1c0ac800b00760164015807308ba080c345843b0ba9011e01583b9050e004c0058855020a0df446380e108de115413a403b91d226040c289ba802706fc00989210462146c01d846f08a6114404d8047010a01a2023c37d00560ee4023807d0016080c0ae80b900ea00b409e8215100101a6003851b0076026c10181bf002624841be802b0772011c237844f00fa0054034807301fe0b942c783d3143e002c046802d0b3a088409e805b00d6085442540138a3600ec237845308a2026c03e802b020603141268013019628e40ad40cb8a36031401d846f08a6114401583bd02ba0414167835f09bd004e1de80a5002503161aa836509bd02fe05f89a50396267205fc1e103ae2662058c5c90157049c094868e8137001c28c846f07ea113c2014039807225cc4568195130900e604d80391405026e0c8818f11d5022e4bd818f11c5020e07780828057022c1418287010e00aa045ca4b0055021e51c810280d30fc410b402b850e09ec141802b0016016434c84730406021c151802700fa026c04588c10162001c00582a3002a1e54112828d033e0bdc39482f100d1022e015800b040602ac04580070056002c23980590d320a1c043802700fa09ec141801504060f4417b89b908820c9a055c02b001611cc02c8699050e021c013809b00fa09ec15180ab0163148c17b879709de1ce411288810e5102ae101808b0015026e0bd807c810f0a1c01580590d3211cc04388eb050e066c04a88fe810f0a1c13d808700f9022e03d8798810f06744b8407d840601b2015c24d005501d636e81f48057002c03a802b003e099403e813d067e01e4239801504060a1c0cd819d0226021a03ec07500560a1c00f84bf04360cfc1ce808b00fa12b4103882a80fb021403e891b121902160388a2d07a501f6239807d1236260a015c47300160a0c134827b050e01d4042813d03c2077c015808b8446026a015c28704f611cc005808b005615a4065839d0e720bdc055807f112e24540c6892881570a1c239820307fa00b4494408b9226061444a408585060a1c13d8085001609a425681e30136022c480409b820607fc440820d08fe0f9c0d4408580160a1c443828304d209ec04280af01b21ce417b809b0122251a04dc203005615a4065839d00fe07d2042c0850116088c048408b9216063444940859202088c4a3407588e60054101800b00ea1ca413d8283050e0a8c13481ef039607340e788870116021411289431136251c1fe84e5127a0b7c04d83a70d821c541ce8125072d026e003849508ca14844a083350fa50216239820300160214454807b0f6a1edc29187b88123260c0c688aa80fb002c1cb80b100f9022e4808903120e242c112808590861edc23287b880ff06dc09286dc80eb09ec03f8085001611cc03a819d03360a1c09e827b00f2080c28a808785fe0c8c012802d012102160ce8287094a25c421f407f84f601fa041c72108ce1c5a03fc20300160a0c143819d041625c403a813d005901d60cd819d00f2080c17f8323004a01d404a88a480eb002c239824d11fa22440c9801111e5009603a8025060a0c343e74075861e0c5418e87c8804b1f5418987ca8043148c02c401580ea020c00383f5004a09ec00a802107d60fe414180d30406199403f85530252180a041c07504f60a0c1f583f508de002c09b813304d2002c09b813302721ca40f782a280ff1874093866480eb0fd409b813307d611bc006406d8f4a04c43d040598296080c3cf40359336049c3824017831e2502003c007088e005a014c2830205005e10180170b7a03542fc401787d2005c0a7828f07ae087c1c3800707920fcc1fb84b50b4a00a4116820707ba00d4393402987e60fa42378287005100d6014824d09ee1052014c257001b04ec005c00b006a016403a81290d6205d413b8371075203142c9865b0cba01b400681e5015e02d405b802905ba1dfc2eb830d0add01d601a806d0016003449f838900ea01fc09486a100ba0f6c13b82d90d4d01fe00581290bf901d603a8035817e016403f803500be1bea03fc00b045e02fc03680590016003401a86fb043e05ec293871f05e61bac0a6838909d606cc48e894f017209da03ac24d015501b6005806d02521a72036c63d00b21d8431f827280bf149c0a9405d81e6179400380ce80b3002c094800b024e0174346805d0bfe016413b85fd019d017602c8277001600340ba85eb0d2e049c37486eb0a1a17bc2fa81bd0766017437786d1050a1bb202ec34b095a002c00683ab0dce132c1c44059806a017407a805900160dc41d4800d0dda1bdc18e83bf0b5a286412c80f500160dc41d4821901920e1407580af00ea1b9a02ec07f0b56096c02f800d0106022c042807f0b6213342d681bd0b56096c02f84b700ba002c1d4800d0c2e18641c484e90af211e4094868d00da0e1410f80610dee0ae437882af05f6021c37783330b12026c29c829109f9022e1c4805d060e01fc2d5825b00be12dc006857908f2048c1f786a708f61ab2042c05d00b2002c09386ed060e04a4351408388fa0e2203fc00b02520034005857b00ba01b60058127063a1bdc18386ac80bf017400581230d3e)) (q (ReplayFast.packedGroup 6 0x24a02ac28700aa068404c4055850e0154055853f02110156054843900ce0a241c280630596046c02a82e508e1018e03380630512018409a828708e601ee1de807a8157019c1448519016902a60338135051202ec1c28061016610d423581eb08e601540b980a905860b040318475015502ce1c28197050e002c05982890a32015205dc4050a320a240058287032e02cc05ac38700a902ce24e801680ab00bc07682ab0a9a0d9c02a40678a52002c03380af83e2024612280b080cf06841408882808f011c218401780ce005c0c48090814b24dc45b818f134102564548161116502460c188a6808f011c467818f12bd023e45b8183113d021e043815e802f005c45f40838c6a1e52040c99b0e0d01ee049810e80df21f40724065836a019449b8191134501960c1818b12bd001600281cf00de083c05f8065012101c621f807108650016107800500de01ec04a88ee80f7002c0cd820f00ca1ca2037c00b039607841078005032601944eb405380a607840e5883480a720240e787fc800b00140294065800205e202ec83903ae2002029c89d039e22aa019c0a50065010e05b809b00a6030a00fc22b003d00860cd81991105004e143800b049a010c101827b00261e8411e80b101ea15041b6805d00ca069c28b40138042080c021800b0f4201642328287002615b4107800104f62822009c2870086080c4cd8703049a1e54128801302a61e4a010c06f0042146c10180430f420764098406f8086080c3d081310086080c00a80bd0b8d010e09380210086017600a805c80bf02ec07f4043804209344cd805f02521acc00580430d79017e1b883790d6d0086010868f040604a4381402184061c0c02f80210e0d017e1018703047a1c1c1d6824d0dfa00ac02f834b0da212b437f863306ee04fa02fc00b0e0e080c381824d0dfa1c041b88043825e016201fc57705dd009603c815c803b023c012401b80360e9c2e9801b0d8217ac00e851b070e047200ec0590fba006c36085eb0fae12bc1d7801d0f7a03d438d803f0fbe0954078800b048603240d884fe807f006c02f86c0803b093400d86c104ba0864003828a80371f74005801b003a1c6c01f810900b202e412287d700060ebc25781f70f7a03e42b587cf07fa01ba01fc5d3003b006c005867f01e609ac00e81090ad6010c3e7847307fa09bc03d88a880371f7412687bd09d601640d9823d03da002c00d86d50106266c127827904da09f438d800105e61f7c06080f1096e00fc11382110afa15fc2418437028617bc0fc81170a1e020416484610b4d020e00d86d50aa61c6c12687bd00b208f433f80bd0fbe00fc108874a803709343de80590fba19fc06b801b0fae01742e9406f80061f7416b8473019e149c3ef884f076100ee11f800880630d341188340800f001c39380c7043e039c0848015005600041de810b07420f7c04940078502016405a800b00de001c0418287043e149c2948149006200ec1904083847e09143e1403b824e1eaa018c21f0292002c1c380c9097e098c0d183cd0ab6068411180a5038a00ec1e281bf022a0af40dc87f0800f02d405b824d01f2043c10f824d002a0e1c1c6838f072608dc1ca8007079a05f403081c3018612e4018406f933600d601a82030e3500d6293800b0e42146c01a8245075a1c8c274821f01060ef403787190d2e1304368870d0d821c44129821c80df13a40058245095e24e40a080af0bbe05cc2f0825b0d8201bc2cb40838e420f3c005862b00561c540e0808308e627d41d883270bce02cc1d9857b0e3102fe05f8935128e073c49b40cf8006280a032c8650492033c03281310f3e1e743ca850d08ca0ebc090406581a607d436986c300ca1432069c86501a614740b8811e81a703dc14987ba819f03a435f87ad05261e4a003c007020102ce00380b2813f001c04f40cb800e130a061c007018502f60038272815b001c48b40ab800e0ac2051c0070eb1026e00383328127001c50f4027804e221c0c3815481170fac4444087810e0644045886d02c2215a045c16d02c62632043c08b010e059c023895e810f021c498408b90a2021e0ca883d1132059c44f408582d2226203ec16f02ca22ba039c07302de0f02039c92f02d22562035c093011606440ca88a480d30a0c0004057833a0032023c191032a227a01dc32103ce07740ed8978806700cc3ff883703ae20b2019c03306a6201a019c1cb03c220ca009c24d04061e543d1825504a61c0c07a8792800b001446881d7118900160e581e1119100060df8287008e248404381bf008e248414380130002082c0f4824d1101000602381bf1242000422a83dd050e040a000c0330016004c14381bf008e2484000800504ea040c01583bd037e011c4908287098a0414034403380560ef40058013050e06fc02389210002001413a8033020604142624033806606144b280d9121d00ce46980d9112d00163f6818510150006009800b050e09d40df8047124209ec0158001134e230c4a489b7137e00cc0358105000a035c06d8861077a093401e84c5110202f401d82b7014605bc0a281ef00ad00160058013050e09d44a4806b037e011c49089bf04f626dc4d38001005604141de824d098a220401d82b703de0012035c013037e011c4908287134e00ac48a80d900d301a429c890480d3080c35c83bd0216) (ReplayFast.packedGroup 5 0x37c01e80b9004608b421089090b3e0032011c119014e0822002c0070026002c2d2821f018a2414081835f097228e4011815b000209340838105006a00141344023800e087c48284b9040e0f842a881ba801f00a4007851b05ee13bc4b88457006e008c01540378a360bdc014800f006e0122014c00f0a3600a402482f707460e4c2db8110806f0e8c1c985dd0219008e1cf812d0e72008c21084b480530bdc2778971002a00ac1cf83930506040c051841705dd003e28d897104c20bdc1d1839b072600dc014851b001e11ca024c51b00ae25c2012c24d004900fe1de803e806700cc009404780a601744174031873200c201bc3cb0836106201ac07902ed00760ce826d0a2d006e003828a803309140f8401783f61efa006c0610135001e00b8281001a001c14388830616007200bc007001a0c0c1408036800f14a40068289050e001c3458015002e0064055831b0036049c01a4017865e006c18a8746800f012400b800d00a20a041448287001601341318047000e123c232806300b204f4108805480b30c743d0405580ca06744b04047808e0164360813d0422257a023c04712be25d4498805503e6018e0a887b0808f07540c78095008d01564b6895f12ea24c412281f3063a1e4a026c23b03e202c423283b4802f005c1448473050e022c00c83bd00a20a04006838700aa1ebc100845508a611440d780ad009a018a02ac303069604240e980b70391006649580a8802f11cc00b801900a20a04144828700160b4413083dd08aa11440d782390a8e019a00bc05105120a1c00580af012d0036006800b050e028402a801700a20a24239830b0a5207c43458091012d01560068287082612f402a800d003214a400b805105020a24143800b06de1614161806788e60c2c34581f101f6090c0af405581c6003200cc519069d005e006800b0512015414381090172080c05b81d3002a117c02882810a3606fc28c847304c624842a883bd015201ec0bc869101120c941a7801900b20234243887d08f2005c24d80670b9e1cf439f82a10e85019e0398067031e062405281691259019e047807d0109015624e885501cd00360068049850e116a006c529001a066c0ce805105020a24143800b00de01ac023808700aa001c03381fd058601240a3832502ae0dac2ca405580aa019c15681fc80df14a4006819b05020a241438099026e0ef4441856b02121a443458077016e02e4054806e81571d1409386e28153018403d409983360674005806b03a60c8a033c16902de24c4245893280ab220c11d4051850e116c0288197001b0a1c0064051850e04d402a805108e6018e084856b007a))) (q (q (ReplayFast.packedGroup 4 0x5c094801113361b12008c129000e049c0088081000200ec005401180161af411f800c801f000411c400d80020022002c03900030a0c005827b001a003c034800d000a005400982030002266c016802b00ea027c02d837f042a00f40254001801a080c000807f03e208ec28e85d8801b001400886e1001a008c005400d8506007400388ed004a004c469800d039e007a012c01d000e004c47688ad05060784469401d9496007200fc24d003e001c1738867013a232a011c09d003e00140038861031a223200fc571003b0014008c007001601a4013400d800e004c44b81e311a50016034824d00220014141819b033a01e401583bd003a0d34006818101a20df402f801504060bb4177833d053a042c0a38092801b01e403b817f0b3e0bb4085800d067a01141148367143a10ca00ec3e50842167c0c0401184f6066c0ce8079002a001c00e851501960da41ac839303a200ac2cf82ed053e0372002c2830022001400f40118506004401980070026056c0238025000201c40e8400d830221c403c8246800b12fc003819703320814066820c8003087c00a8001017a0e1c002802b01da0d9c01782ab01ce005412683bd0aca010c25982d3015900060158001077a005400681bb007e042c02780410125003600283bd00620e1c00a80070406) (ReplayFast.packedGroup 2 0x80c0064015801222e4239400d8012097c00640018002116a001c0010005004e000839480230004119400d8002006a004c001000e003400580090106091411f87be801b001c0008011001600341218008801b0004008800b024e003400986fc801b0044005800d048a266c09486b28027091400440118022)) (q (ReplayFast.packedGroup 1 0x2c10180090002000c0ce8021046a087c00c806c80030004005800504060052007c00d04fe003c1018008801f004c008800f0bc213d410d8550801b) (ReplayFast.packedGroup 0 0x3800f001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15424 : (runProg 6 (evenMask 217) (s15424,get4 s15424 0) p15424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h87 h88 h90 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u96 (R u88 (R u87 Z1229 87) 88) 96)
  have u84 := (R u96 (R u88 (R u87 Z1232 87) 88) 96)
  have u120 := (R u96 (R u88 (R u87 Z1236 87) 88) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6312,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1390,Z7791,Z1390,Z1390⟩,(R u49 Z2523 49),(R Z4072 u90 90)⟩,⟨⟨(R u8 Z309 8),Z6863,(R u8 Z309 8),(R u8 Z309 8)⟩,(R u96 (R u88 Z1660 88) 96),(R Z2810 u23 23),(R Z4696 u120 120)⟩,⟨⟨(R u109 Z663 109),Z7189,(R u109 Z663 109),(R u109 Z663 109)⟩,Z2048,Z3182,(R Z5241 u90 90)⟩,⟨⟨(R Z1093 u86 86),Z7482,(R Z1093 u86 86),(R Z1093 u86 86)⟩,(R u124 (R u107 Z2274 107) 124),Z3596,(R Z5494 u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6434,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1466,(R u113 Z2556 113),Z4212⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z6937 u70 70),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,Z1772,Z2893,(R Z4955 u86 86)⟩,⟨⟨Z776,Z7255,Z776,Z776⟩,(R (R Z2098 u72 72) u120 120),Z3272,(R (R Z5308 u120 120) u126 126)⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),Z7588,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,(R u109 Z2326 109),Z3713,(R (R Z5645 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6722 u70 70),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1526,(R u124 Z2662 124),(R Z4326 u86 86)⟩,⟨⟨(R u43 Z531 43),(R Z6967 u70 70),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1879,(R u107 Z3037 107),(R Z4998 u120 120)⟩,⟨⟨Z904,Z7418,Z904,Z904⟩,Z2203,Z3465,(R (R Z5345 u84 84) u90 90)⟩,⟨⟨(R Z1302 u90 90),Z7688,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u45 (R u43 Z2393 43) 45),Z3810,Z5746⟩⟩,⟨⟨⟨Z176,Z6817,Z176,Z176⟩,(R u96 Z1601 96),Z2743,(R Z4452 u90 90)⟩,⟨⟨Z599,(R Z7012 u70 70),Z599,Z599⟩,Z1972,(R u124 Z3102 124),(R (R Z5193 u84 84) u86 86)⟩,⟨⟨Z991,Z7450,Z991,Z991⟩,(R u107 Z2234 107),Z3553,(R (R Z5442 u86 86) u90 90)⟩,⟨⟨Z1322,Z7737,Z1322,Z1322⟩,(R u49 Z2505 49),Z3874,Z5978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6344,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1409,Z7814,Z1409,Z1409⟩,(R u49 Z2528 49),Z4092⟩,⟨⟨(R u87 Z343 87),Z6872,(R u87 Z343 87),(R u87 Z343 87)⟩,(R u96 (R u88 Z1669 88) 96),(R Z2834 u120 120),(R Z4732 u126 126)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z7196,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,(R u8 Z2056 8),Z3232,(R Z5254 u120 120)⟩,⟨⟨Z1103,Z7513,Z1103,Z1103⟩,(R u45 Z2309 45),Z3620,(R (R Z5501 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6446,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1493,(R u49 Z2576 49),Z4236⟩,⟨⟨(R u65 Z440 65),(R Z6942 u70 70),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1781,(R u113 Z2934 113),(R Z4960 u86 86)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z7289,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,(R u45 (R u43 Z2103 43) 45),(R u124 (R u96 Z3309 96) 124),(R (R Z5315 u84 84) u86 86)⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),Z7597,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u45 Z2330 45),Z3756,(R (R Z5652 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6758,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1541 u32 32),(R u49 Z2682 49),(R Z4338 u86 86)⟩,⟨⟨(R u107 Z548 107),(R Z6990 u70 70),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1887,(R u124 Z3080 124),(R Z5025 u120 120)⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),Z7422,(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,(R u43 Z2213 43),Z3493,(R (R Z5393 u84 84) u120 120)⟩,⟨⟨Z1308,Z7696,Z1308,Z1308⟩,(R u109 (R u107 Z2419 107) 109),Z3821,Z5818⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z6839,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u96 Z1605 96),Z2754,Z4524⟩,⟨⟨(R Z613 u80 80),(R Z7030 u70 70),(R Z613 u80 80),(R Z613 u80 80)⟩,(R Z1991 u70 70),(R u45 Z3108 45),(R Z5210 u86 86)⟩,⟨⟨Z998,Z7455,Z998,Z998⟩,(R u107 Z2238 107),Z3566,(R (R Z5452 u86 86) u126 126)⟩,⟨⟨Z1327,Z7746,Z1327,Z1327⟩,(R u113 Z2509 113),Z3879,(R Z6066 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6406,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1415,(R u49 Z2532 49),(R Z4108 u120 120)⟩,⟨⟨(R Z348 u72 72),(R Z6895 u70 70),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u113 (R u65 Z1720 65) 113),Z2845,Z4926⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z7213,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,Z2060,Z3258,(R Z5281 u120 120)⟩,⟨⟨Z1113,Z7534,Z1113,Z1113⟩,(R u109 Z2315 109),Z3639,(R (R Z5508 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6504,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1510,(R u113 Z2603 113),Z4252⟩,⟨⟨Z475,(R Z6950 u70 70),Z475,Z475⟩,(R u107 Z1819 107),(R u124 Z2975 124),(R Z4965 u86 86)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7407,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 (R u107 Z2141 107) 109),Z3372,(R (R Z5320 u84 84) u86 86)⟩,⟨⟨Z1254,Z7602,Z1254,Z1254⟩,(R u45 Z2337 45),Z3761,(R Z5700 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6789,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1584,(R u113 Z2712 113),(R Z4352 u86 86)⟩,⟨⟨(R u107 Z557 107),(R Z6999 u70 70),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u109 Z1918 109),(R u124 Z3091 124),(R Z5038 u120 120)⟩,⟨⟨Z936,Z7440,Z936,Z936⟩,(R u43 Z2225 43),Z3501,(R (R (R Z5413 u84 84) u120 120) u126 126)⟩,⟨⟨Z1312,Z7708,Z1312,Z1312⟩,(R u16 Z2455 16),Z3827,(R Z5830 u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6850,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1610,(R (R Z2783 u86 86) u120 120),(R Z4548 u126 126)⟩,⟨⟨(R u45 Z634 45),Z7073,(R u45 Z634 45),(R u45 Z634 45)⟩,(R Z1995 u70 70),(R u109 Z3145 109),(R Z5215 u86 86)⟩,⟨⟨Z1005,Z7459,Z1005,Z1005⟩,(R u43 Z2243 43),Z3579,(R (R Z5462 u86 86) u126 126)⟩,⟨⟨Z1362,Z7774,Z1362,Z1362⟩,(R u113 Z2515 113),Z3883,Z6112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6418,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1445 96),(R u113 Z2552 113),(R Z4196 u86 86)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z6932 u70 70),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,Z1754,Z2854,(R (R Z4939 u84 84) u90 90)⟩,⟨⟨(R Z772 u80 80),Z7242,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u8 Z2067 8),Z3263,(R Z5299 u120 120)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z7578,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,(R u109 Z2322 109),Z3684,(R Z5627 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6564,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1516,Z2628,(R Z4288 u84 84)⟩,⟨⟨(R u78 Z498 78),(R Z6962 u70 70),(R u78 Z498 78),(R u78 Z498 78)⟩,Z1862,(R u124 (R u107 Z3028 107) 124),(R Z4986 u90 90)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7414,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2177,Z3417,(R (R (R Z5325 u84 84) u86 86) u126 126)⟩,⟨⟨Z1278,Z7619,Z1278,Z1278⟩,(R u109 Z2360 109),Z3767,(R Z5730 u126 126)⟩⟩,⟨⟨⟨Z141,Z6805,Z141,Z141⟩,(R (R Z1593 u23 23) u32 32),(R u113 Z2719 113),(R (R Z4364 u86 86) u126 126)⟩,⟨⟨(R u16 Z577 16),(R Z7004 u70 70),(R u16 Z577 16),(R u16 Z577 16)⟩,Z1955,(R u124 Z3098 124),Z5050⟩,⟨⟨Z960,Z7444,Z960,Z960⟩,(R u107 Z2229 107),Z3519,(R (R Z5435 u86 86) u90 90)⟩,⟨⟨Z1317,Z7732,Z1317,Z1317⟩,(R u49 Z2490 49),Z3861,Z5856⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6854,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1652 96),Z2787,Z4656⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z7144,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z2021,Z3173,(R (R Z5220 u86 86) u126 126)⟩,⟨⟨Z1067,Z7466,Z1067,Z1067⟩,(R u43 Z2249 43),Z3589,(R Z5489 u86 86)⟩,⟨⟨Z1386,Z7786,Z1386,Z1386⟩,(R u113 Z2519 113),Z4056,Z6298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6314,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1400,Z7793,Z1400,Z1400⟩,(R u49 Z2524 49),Z4074⟩,⟨⟨(R u87 Z340 87),Z6869,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u96 (R u88 Z1662 88) 96),(R u87 Z2828 87),(R Z4704 u126 126)⟩,⟨⟨(R u109 Z664 109),Z7191,(R u109 Z664 109),(R u109 Z664 109)⟩,Z2049,Z3183,(R Z5242 u90 90)⟩,⟨⟨Z1100,Z7484,Z1100,Z1100⟩,(R u124 (R u107 Z2276 107) 124),Z3601,(R (R Z5495 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6436,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1468,(R u113 Z2557 113),Z4224⟩,⟨⟨Z406,(R Z6938 u70 70),Z406,Z406⟩,Z1774,(R u49 Z2902 49),(R Z4957 u86 86)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z7256,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,(R (R Z2099 u72 72) u120 120),Z3278,(R Z5309 u120 120)⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),Z7593,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u109 Z2327 109),Z3715,(R Z5646 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6725 u70 70),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1528,(R u124 Z2668 124),(R Z4328 u86 86)⟩,⟨⟨(R u107 Z542 107),(R Z6970 u70 70),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1882,(R u107 Z3042 107),Z5007⟩,⟨⟨Z906,Z7419,Z906,Z906⟩,Z2204,Z3488,(R (R Z5351 u84 84) u90 90)⟩,⟨⟨(R Z1304 u90 90),Z7689,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 (R u43 Z2394 43) 45),Z3813,(R (R Z5748 u120 120) u126 126)⟩⟩,⟨⟨⟨Z182,Z6830,Z182,Z182⟩,(R u96 Z1602 96),Z2748,Z4488⟩,⟨⟨Z605,(R Z7023 u70 70),Z605,Z605⟩,Z1975,(R u124 Z3103 124),(R Z5199 u84 84)⟩,⟨⟨Z992,Z7451,Z992,Z992⟩,(R u107 Z2235 107),Z3555,(R Z5443 u86 86)⟩,⟨⟨Z1323,Z7739,Z1323,Z1323⟩,(R u113 Z2506 113),Z3875,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6346,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1410,Z7839,Z1410,Z1410⟩,(R u49 Z2529 49),Z4096⟩,⟨⟨Z344,Z6873,Z344,Z344⟩,(R u96 (R Z1674 u80 80) 96),Z2841,(R Z4921 u84 84)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z7198,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,Z2057,Z3234,Z5263⟩,⟨⟨Z1104,Z7522,Z1104,Z1104⟩,(R u45 Z2312 45),Z3632,(R Z5502 u86 86)⟩⟩,⟨⟨⟨Z35,Z6448,Z35,Z35⟩,Z1497,(R u49 Z2579 49),(R Z4238 u120 120)⟩,⟨⟨(R u65 Z446 65),(R Z6944 u70 70),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1782,(R u113 Z2937 113),(R Z4961 u86 86)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7292,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 (R u107 Z2129 107) 109),Z3318,(R (R Z5316 u84 84) u86 86)⟩,⟨⟨(R u87 Z1190 87),Z7599,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 Z2331 45),Z3758,Z5658⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6783,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1544 u14 14),(R u49 Z2688 49),(R Z4340 u86 86)⟩,⟨⟨(R u107 Z551 107),(R Z6991 u70 70),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1888,(R u124 Z3082 124),Z5030⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),Z7434,(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,(R u43 Z2217 43),Z3496,(R (R Z5408 u84 84) u120 120)⟩,⟨⟨Z1309,Z7697,Z1309,Z1309⟩,(R u109 (R u107 Z2420 107) 109),Z3823,(R Z5819 u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z6842,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,(R u96 (R u87 Z1606 87) 96),Z2757,Z4528⟩,⟨⟨(R Z614 u80 80),(R Z7033 u70 70),(R Z614 u80 80),(R Z614 u80 80)⟩,(R Z1992 u70 70),(R u45 Z3115 45),(R Z5211 u86 86)⟩,⟨⟨Z999,Z7456,Z999,Z999⟩,(R u107 Z2239 107),Z3569,(R Z5457 u86 86)⟩,⟨⟨Z1330,Z7747,Z1330,Z1330⟩,(R u113 Z2510 113),Z3880,(R Z6068 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6410,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1416,(R u113 Z2549 113),(R Z4116 u126 126)⟩,⟨⟨(R u8 Z354 8),(R Z6902 u70 70),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u113 (R u65 Z1723 65) 113),Z2848,(R Z4933 u120 120)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z7225,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,(R u8 Z2064 8),Z3260,Z5286⟩,⟨⟨Z1114,Z7535,Z1114,Z1114⟩,(R u109 Z2316 109),Z3641,(R Z5593 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6526,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1513,(R u113 Z2604 113),(R (R Z4254 u84 84) u86 86)⟩,⟨⟨(R Z484 u14 14),(R Z6955 u70 70),(R Z484 u14 14),(R Z484 u14 14)⟩,(R u107 Z1828 107),(R u124 Z2986 124),(R Z4980 u90 90)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7408,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2155,Z3375,(R (R Z5321 u84 84) u86 86)⟩,⟨⟨Z1255,Z7604,Z1255,Z1255⟩,(R u109 Z2356 109),Z3762,Z5701⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6797,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1585,(R u113 Z2713 113),(R (R Z4354 u86 86) u120 120)⟩,⟨⟨(R u107 Z558 107),(R Z7000 u70 70),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u109 Z1925 109),(R u124 Z3092 124),Z5042⟩,⟨⟨(R Z957 u23 23),Z7441,(R Z957 u23 23),(R Z957 u23 23)⟩,(R u107 Z2226 107),Z3503,(R (R Z5414 u84 84) u120 120)⟩,⟨⟨Z1314,Z7709,Z1314,Z1314⟩,Z2456,Z3829,(R Z5837 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6851,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u87 Z1613 87),(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z4636 u120 120)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z7076,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z2006,(R u109 Z3147 109),(R Z5216 u86 86)⟩,⟨⟨(R Z1063 u23 23),Z7460,(R Z1063 u23 23),(R Z1063 u23 23)⟩,(R u43 Z2244 43),Z3581,(R Z5476 u86 86)⟩,⟨⟨Z1365,Z7781,Z1365,Z1365⟩,(R u113 Z2516 113),Z3884,Z6118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6422,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u124 (R u96 Z1446 96) 124),(R u113 Z2553 113),(R Z4204 u90 90)⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z6933 u70 70),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,Z1756,(R Z2864 u24 24),(R Z4947 u84 84)⟩,⟨⟨(R Z773 u80 80),Z7246,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u8 Z2068 8),Z3264,(R Z5303 u120 120)⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),Z7584,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,(R u109 Z2323 109),Z3707,(R (R Z5630 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6588,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1517,Z2647,(R Z4296 u84 84)⟩,⟨⟨(R u78 Z503 78),(R Z6963 u70 70),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1863,(R u124 (R u107 Z3031 107) 124),(R (R Z4987 u90 90) u120 120)⟩,⟨⟨Z883,Z7415,Z883,Z883⟩,Z2178,Z3439,(R (R Z5326 u84 84) u86 86)⟩,⟨⟨Z1279,Z7626,Z1279,Z1279⟩,(R u109 (R u78 Z2362 78) 109),Z3769,Z5738⟩⟩,⟨⟨⟨(R u8 Z158 8),Z6808,(R u8 Z158 8),(R u8 Z158 8)⟩,(R (R Z1594 u23 23) u32 32),(R u113 Z2725 113),(R Z4366 u86 86)⟩,⟨⟨(R u16 Z582 16),(R Z7005 u70 70),(R u16 Z582 16),(R u16 Z582 16)⟩,Z1956,(R u124 Z3099 124),(R (R Z5052 u120 120) u126 126)⟩,⟨⟨(R Z962 u23 23),Z7445,(R Z962 u23 23),(R Z962 u23 23)⟩,(R u107 Z2230 107),Z3521,(R (R Z5438 u86 86) u90 90)⟩,⟨⟨Z1318,Z7733,Z1318,Z1318⟩,(R u49 Z2492 49),Z3866,(R (R Z5858 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u8 Z263 8),Z6855,(R u8 Z263 8),(R u8 Z263 8)⟩,(R u96 (R u88 Z1653 88) 96),Z2795,(R Z4668 u126 126)⟩,⟨⟨(R u109 Z657 109),Z7149,(R u109 Z657 109),(R u109 Z657 109)⟩,Z2043,Z3176,(R Z5221 u86 86)⟩,⟨⟨(R Z1068 u23 23),Z7475,(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u107 Z2270 107),Z3591,(R (R Z5490 u86 86) u120 120)⟩,⟨⟨Z1387,Z7787,Z1387,Z1387⟩,(R u113 Z2520 113),(R Z4060 u84 84),Z6306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6316,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1407,Z7795,Z1407,Z1407⟩,(R u49 Z2525 49),Z4080⟩,⟨⟨Z341,Z6870,Z341,Z341⟩,(R u96 Z1664 96),(R u87 Z2831 87),Z4708⟩,⟨⟨(R u78 Z703 78),Z7192,(R u78 Z703 78),(R u78 Z703 78)⟩,(R u8 Z2053 8),Z3211,(R (R Z5243 u90 90) u120 120)⟩,⟨⟨Z1101,Z7485,Z1101,Z1101⟩,(R u107 Z2277 107),Z3608,(R (R Z5497 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6438,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1477,(R u113 Z2558 113),Z4228⟩,⟨⟨(R u1 Z414 1),(R Z6940 u70 70),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1775,(R u113 Z2924 113),(R Z4958 u86 86)⟩,⟨⟨(R u16 Z784 16),Z7257,(R u16 Z784 16),(R u16 Z784 16)⟩,(R (R Z2100 u72 72) u120 120),(R u124 Z3296 124),(R Z5312 u126 126)⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),Z7595,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u109 Z2328 109),Z3716,(R (R (R Z5648 u90 90) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6739,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1537,(R (R Z2677 u84 84) u120 120),(R Z4334 u86 86)⟩,⟨⟨(R u107 Z545 107),(R Z6982 u70 70),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1884,(R u107 Z3044 107),(R Z5010 u126 126)⟩,⟨⟨Z907,Z7420,Z907,Z907⟩,Z2206,Z3489,(R Z5385 u84 84)⟩,⟨⟨(R Z1305 u90 90),Z7691,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u45 (R u43 Z2395 43) 45),Z3816,(R Z5749 u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z6833,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,(R u96 (R u87 Z1603 87) 96),Z2749,Z4494⟩,⟨⟨Z611,(R Z7026 u70 70),Z611,Z611⟩,Z1981,(R u124 Z3104 124),(R Z5203 u84 84)⟩,⟨⟨Z993,Z7452,Z993,Z993⟩,(R u107 Z2236 107),Z3557,(R Z5447 u86 86)⟩,⟨⟨Z1324,Z7740,Z1324,Z1324⟩,(R u113 Z2507 113),Z3876,Z6008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6348,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1411,(R u49 Z2530 49),Z4100⟩,⟨⟨(R u87 Z345 87),Z6880,(R u87 Z345 87),(R u87 Z345 87)⟩,(R u49 (R u1 Z1688 1) 49),Z2842,(R Z4922 u86 86)⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z7200,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,(R u8 Z2058 8),Z3235,(R Z5264 u120 120)⟩,⟨⟨Z1105,Z7527,Z1105,Z1105⟩,(R u109 Z2313 109),Z3633,(R (R (R Z5504 u86 86) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6494,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1498,(R u49 Z2588 49),(R Z4240 u120 120)⟩,⟨⟨(R u65 Z449 65),(R Z6945 u70 70),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u43 Z1789 43),Z2946,(R (R Z4962 u86 86) u120 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7398,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 (R u107 Z2139 107) 109),Z3322,(R (R Z5318 u84 84) u86 86)⟩,⟨⟨(R u87 Z1193 87),Z7600,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u45 Z2332 45),Z3759,Z5693⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6784,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 (R u78 Z1548 78) 96),(R u49 Z2694 49),(R Z4344 u86 86)⟩,⟨⟨(R u107 Z554 107),(R Z6992 u70 70),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1890,(R u124 Z3087 124),(R Z5032 u120 120)⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z7435,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,(R u43 Z2222 43),Z3498,(R (R Z5410 u84 84) u126 126)⟩,⟨⟨Z1310,Z7700,Z1310,Z1310⟩,(R u109 (R u107 Z2421 107) 109),Z3825,Z5823⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z6844,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,(R u96 (R u87 Z1607 87) 96),(R (R Z2781 u120 120) u126 126),Z4536⟩,⟨⟨(R Z616 u80 80),(R Z7036 u70 70),(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1993 u70 70),(R u45 Z3121 45),(R Z5213 u86 86)⟩,⟨⟨Z1003,Z7457,Z1003,Z1003⟩,(R u107 Z2240 107),Z3574,(R Z5459 u86 86)⟩,⟨⟨Z1360,Z7768,Z1360,Z1360⟩,(R u113 Z2511 113),Z3881,(R Z6098 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6414,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1427,(R u113 Z2550 113),Z4120⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R Z6915 u70 70),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,Z1731,Z2851,(R Z4935 u126 126)⟩,⟨⟨(R u16 Z732 16),Z7226,(R u16 Z732 16),(R u16 Z732 16)⟩,(R u8 Z2065 8),Z3261,(R Z5288 u120 120)⟩,⟨⟨Z1115,Z7536,Z1115,Z1115⟩,(R u109 Z2317 109),Z3654,(R Z5603 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6528,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1514,(R u113 Z2605 113),(R (R Z4256 u84 84) u86 86)⟩,⟨⟨(R u78 Z486 78),(R Z6960 u70 70),(R u78 Z486 78),(R u78 Z486 78)⟩,Z1837,(R (R Z2997 u90 90) u126 126),(R Z4982 u90 90)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7412,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2175,Z3378,(R (R Z5322 u84 84) u86 86)⟩,⟨⟨Z1275,Z7608,Z1275,Z1275⟩,(R u109 Z2357 109),Z3763,Z5727⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6800,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1588,(R u113 Z2714 113),(R (R Z4356 u86 86) u120 120)⟩,⟨⟨Z559,(R Z7001 u70 70),Z559,Z559⟩,(R u109 Z1931 109),(R u124 Z3093 124),(R Z5047 u120 120)⟩,⟨⟨(R Z958 u23 23),Z7442,(R Z958 u23 23),(R Z958 u23 23)⟩,(R u107 Z2227 107),Z3506,(R (R Z5417 u84 84) u126 126)⟩,⟨⟨Z1315,Z7711,Z1315,Z1315⟩,(R Z2483 u80 80),Z3830,(R Z5843 u120 120)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6852,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1614,(R (R Z2785 u86 86) u126 126),(R Z4644 u126 126)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z7086,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z2017,(R u109 Z3150 109),(R Z5217 u86 86)⟩,⟨⟨(R Z1064 u23 23),Z7464,(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R u43 Z2246 43),Z3582,(R Z5483 u86 86)⟩,⟨⟨Z1371,Z7783,Z1371,Z1371⟩,(R u113 Z2517 113),Z3885,Z6160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6426,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u124 Z1449 124),(R u113 Z2554 113),Z4206⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z6935 u70 70),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,Z1768,(R Z2865 u24 24),(R (R Z4953 u86 86) u90 90)⟩,⟨⟨(R Z774 u80 80),Z7247,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u8 Z2069 8),Z3266,(R Z5305 u126 126)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),Z7586,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,(R u109 Z2324 109),Z3708,(R Z5638 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6716 u70 70),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1519,(R Z2650 u60 60),(R (R Z4318 u86 86) u90 90)⟩,⟨⟨(R Z509 u90 90),(R Z6965 u70 70),(R Z509 u90 90),(R Z509 u90 90)⟩,Z1873,(R u124 (R u107 Z3033 107) 124),(R (R Z4989 u90 90) u126 126)⟩,⟨⟨Z894,Z7416,Z894,Z894⟩,Z2201,Z3462,(R (R Z5340 u84 84) u90 90)⟩,⟨⟨Z1299,Z7629,Z1299,Z1299⟩,(R u109 (R u78 Z2364 78) 109),Z3794,(R Z5743 u120 120)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z6809,(R u8 Z159 8),(R u8 Z159 8)⟩,(R u96 Z1599 96),(R u113 Z2726 113),(R Z4368 u86 86)⟩,⟨⟨Z589,(R Z7006 u70 70),Z589,Z589⟩,Z1959,(R u124 Z3100 124),(R Z5053 u120 120)⟩,⟨⟨Z982,Z7447,Z982,Z982⟩,(R u107 Z2232 107),Z3522,(R (R (R Z5439 u86 86) u90 90) u120 120)⟩,⟨⟨Z1320,Z7735,Z1320,Z1320⟩,(R u49 Z2495 49),Z3868,(R (R Z5864 u120 120) u126 126)⟩⟩,⟨⟨⟨(R Z272 u14 14),Z6857,(R Z272 u14 14),(R Z272 u14 14)⟩,(R u96 Z1655 96),Z2801,Z4676⟩,⟨⟨(R u109 Z659 109),Z7159,(R u109 Z659 109),(R u109 Z659 109)⟩,Z2044,Z3179,(R Z5236 u90 90)⟩,⟨⟨(R u87 Z1082 87),Z7478,(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u124 (R u107 Z2271 107) 124),Z3593,(R (R Z5492 u86 86) u126 126)⟩,⟨⟨Z1388,Z7788,Z1388,Z1388⟩,(R u113 Z2521 113),(R Z4062 u86 86),Z6308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6342,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1408,Z7796,Z1408,Z1408⟩,(R u49 Z2526 49),Z4088⟩,⟨⟨(R u87 Z342 87),Z6871,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u96 (R u88 Z1666 88) 96),(R u87 Z2833 87),(R (R Z4716 u120 120) u126 126)⟩,⟨⟨(R u78 Z716 78),Z7194,(R u78 Z716 78),(R u78 Z716 78)⟩,Z2054,Z3220,(R (R Z5245 u90 90) u126 126)⟩,⟨⟨Z1102,Z7488,Z1102,Z1102⟩,(R u124 (R u107 Z2278 107) 124),Z3613,(R (R Z5499 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6442,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1489,Z2575,Z4232⟩,⟨⟨(R u65 Z437 65),(R Z6941 u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1780,(R u113 Z2928 113),(R Z4959 u86 86)⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z7264,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,(R (R Z2101 u72 72) u120 120),(R u124 (R u96 Z3297 96) 124),(R (R (R Z5314 u84 84) u86 86) u90 90)⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),Z7596,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,Z2329,Z3733,(R (R Z5649 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6742,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1540 u14 14) u32 32),Z2681,(R Z4336 u86 86)⟩,⟨⟨(R u107 Z547 107),(R Z6988 u70 70),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1885,(R u107 Z3045 107),Z5022⟩,⟨⟨Z908,Z7421,Z908,Z908⟩,(R u43 Z2212 43),Z3491,(R Z5392 u84 84)⟩,⟨⟨Z1306,Z7695,Z1306,Z1306⟩,(R u109 (R u107 Z2409 107) 109),Z3820,(R Z5792 u120 120)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6838,(R Z189 u72 72),(R Z189 u72 72)⟩,(R u96 Z1604 96),Z2750,Z4496⟩,⟨⟨(R Z612 u80 80),(R Z7027 u70 70),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1986,Z3105,(R (R Z5209 u86 86) u90 90)⟩,⟨⟨Z997,Z7453,Z997,Z997⟩,(R u107 Z2237 107),Z3559,(R Z5449 u86 86)⟩,⟨⟨Z1325,Z7745,Z1325,Z1325⟩,(R u113 Z2508 113),Z3878,(R Z6050 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6350,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1413,(R u49 Z2531 49),Z4104⟩,⟨⟨(R u87 Z346 87),(R Z6892 u70 70),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u113 (R u65 Z1714 65) 113),Z2843,(R Z4924 u90 90)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z7201,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,(R u8 Z2059 8),Z3237,(R Z5266 u126 126)⟩,⟨⟨Z1112,Z7533,Z1112,Z1112⟩,(R u109 Z2314 109),Z3635,(R (R Z5505 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6496,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1499,(R u113 Z2602 113),(R Z4248 u126 126)⟩,⟨⟨Z459,(R Z6949 u70 70),Z459,Z459⟩,(R u107 Z1815 107),Z2965,(R (R Z4964 u86 86) u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7402,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 (R u107 Z2140 107) 109),Z3339,(R (R Z5319 u84 84) u86 86)⟩,⟨⟨(R u87 Z1200 87),Z7601,(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u45 Z2335 45),Z3760,(R Z5698 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6787,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1572,(R u113 Z2708 113),(R Z4350 u86 86)⟩,⟨⟨(R u107 Z556 107),(R Z6997 u70 70),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u45 Z1892 45),(R u124 Z3089 124),(R Z5034 u126 126)⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z7438,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,(R u43 Z2224 43),Z3500,(R Z5411 u84 84)⟩,⟨⟨Z1311,Z7703,Z1311,Z1311⟩,Z2435,Z3826,(R Z5828 u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6848,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1608 96),(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z4540 u120 120)⟩,⟨⟨(R Z617 u80 80),Z7071,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1994 u70 70),(R u109 Z3143 109),(R Z5214 u86 86)⟩,⟨⟨Z1004,Z7458,Z1004,Z1004⟩,(R u107 Z2241 107),Z3575,(R (R Z5460 u86 86) u120 120)⟩,⟨⟨Z1361,Z7772,Z1361,Z1361⟩,(R u113 Z2513 113),Z3882,(R Z6100 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6416,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1437 u60 60),(R u113 Z2551 113),(R Z4194 u86 86)⟩,⟨⟨(R u8 Z357 8),(R Z6916 u70 70),(R u8 Z357 8),(R u8 Z357 8)⟩,Z1742,Z2852,(R (R Z4937 u84 84) u86 86)⟩,⟨⟨Z750,Z7238,Z750,Z750⟩,Z2066,Z3262,(R Z5290 u126 126)⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z7538,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,(R u109 Z2319 109),Z3680,(R (R Z5606 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6562,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1515,(R u113 Z2617 113),(R (R Z4263 u84 84) u90 90)⟩,⟨⟨(R u78 Z496 78),(R Z6961 u70 70),(R u78 Z496 78),(R u78 Z496 78)⟩,Z1853,(R u43 Z3018 43),(R Z4985 u90 90)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7413,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2176,Z3380,(R (R (R Z5323 u84 84) u86 86) u120 120)⟩,⟨⟨Z1276,Z7611,Z1276,Z1276⟩,(R u109 (R u78 Z2359 78) 109),Z3765,(R Z5728 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6802,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1591,(R u113 Z2718 113),(R (R Z4362 u86 86) u126 126)⟩,⟨⟨Z565,(R Z7003 u70 70),Z565,Z565⟩,Z1943,(R u124 Z3094 124),(R Z5049 u126 126)⟩,⟨⟨(R Z959 u23 23),Z7443,(R Z959 u23 23),(R Z959 u23 23)⟩,(R u107 Z2228 107),Z3517,(R (R Z5431 u86 86) u90 90)⟩,⟨⟨Z1316,Z7728,Z1316,Z1316⟩,(R Z2484 u80 80),Z3854,(R Z5853 u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6853,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u87 Z1616 87),(R (R (R Z2786 u86 86) u120 120) u126 126),Z4652⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z7140,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z2020,(R Z3153 u126 126),(R (R Z5218 u86 86) u120 120)⟩,⟨⟨(R Z1065 u23 23),Z7465,(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u43 Z2247 43),Z3585,(R (R Z5484 u86 86) u120 120)⟩,⟨⟨Z1383,Z7784,Z1383,Z1383⟩,(R u113 Z2518 113),Z3886,Z6182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6430,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u124 (R u96 Z1458 96) 124),(R u113 Z2555 113),Z4208⟩,⟨⟨(R u8 Z366 8),(R Z6936 u70 70),(R u8 Z366 8),(R u8 Z366 8)⟩,Z1769,(R Z2866 u24 24),(R Z4954 u86 86)⟩,⟨⟨(R Z775 u80 80),Z7251,(R Z775 u80 80),(R Z775 u80 80)⟩,Z2076,Z3267,Z5306⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),Z7587,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,(R u109 Z2325 109),Z3710,(R (R Z5643 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6721 u70 70),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1524,Z2651,(R (R Z4320 u86 86) u90 90)⟩,⟨⟨(R u43 Z522 43),(R Z6966 u70 70),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1876,(R u124 (R u107 Z3035 107) 124),Z4997⟩,⟨⟨Z898,Z7417,Z898,Z898⟩,Z2202,Z3464,(R (R Z5341 u84 84) u90 90)⟩,⟨⟨(R Z1301 u90 90),Z7632,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u45 (R u43 Z2383 43) 45),Z3800,(R Z5745 u126 126)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z6812,(R u8 Z160 8),(R u8 Z160 8)⟩,(R u96 (R u87 Z1600 87) 96),Z2734,(R Z4444 u90 90)⟩,⟨⟨Z593,(R Z7008 u70 70),Z593,Z593⟩,Z1962,(R u124 Z3101 124),(R Z5056 u126 126)⟩,⟨⟨(R Z986 u84 84),Z7449,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u107 Z2233 107),Z3524,(R (R (R Z5441 u86 86) u90 90) u126 126)⟩,⟨⟨Z1321,Z7736,Z1321,Z1321⟩,(R u49 Z2496 49),Z3873,(R Z5865 u120 120)⟩⟩,⟨⟨⟨Z300,Z6862,Z300,Z300⟩,(R u96 (R u88 Z1656 88) 96),(R Z2809 u23 23),(R Z4694 u120 120)⟩,⟨⟨(R u109 Z660 109),Z7169,(R u109 Z660 109),(R u109 Z660 109)⟩,Z2046,Z3181,(R Z5238 u90 90)⟩,⟨⟨(R u87 Z1084 87),Z7479,(R u87 Z1084 87),(R u87 Z1084 87)⟩,(R u107 Z2272 107),Z3595,(R Z5493 u86 86)⟩,⟨⟨Z1389,Z7790,Z1389,Z1389⟩,Z2522,(R Z4064 u86 86),Z6310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15424 ok15424)
