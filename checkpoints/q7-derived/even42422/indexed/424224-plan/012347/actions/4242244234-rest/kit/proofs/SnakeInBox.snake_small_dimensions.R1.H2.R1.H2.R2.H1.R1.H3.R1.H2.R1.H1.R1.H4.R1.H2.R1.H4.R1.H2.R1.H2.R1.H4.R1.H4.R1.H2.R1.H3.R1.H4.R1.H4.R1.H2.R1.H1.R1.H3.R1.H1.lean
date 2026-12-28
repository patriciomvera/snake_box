import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s32759 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 202083) (lf 8390120662685734) (lf 5639)) (node (lf 32128196267) (lf 15420836846616) (lf 32128196267) (lf 32128196267)) (node (lf 6020685853485732934) (lf 16517671477306) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32409243311) (lf 5991532002289672) (lf 32409243311) (lf 32409243311))) (node (node (lf 44899979) (lf 32255041560) (lf 16378886649904) (lf 44899979)) (node (lf 7664848407) (lf 7472852006637598) (lf 7664848407) (lf 7664848407)) (node (lf 102039) (lf 8458845240207436) (lf 102039) (lf 102039)) (node (lf 64349909) (lf 16373517940744) (lf 64349909) (lf 64349909))) (node (node (lf 41760395) (lf 14044996081728) (lf 31165816892) (lf 41760395)) (node (lf 8740697647) (lf 17069305270312) (lf 8740697647) (lf 8740697647)) (node (lf 30257297624) (lf 17622153887758) (lf 30257297624) (lf 30257297624)) (node (lf 6886012574028586078) (lf 16786641680398) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 6587435529) (lf 26862440472) (lf 6587435529) (lf 6587435529)) (node (lf 5840188786643076100) (lf 7895891256059950) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 15194165801) (lf 15972895346736) (lf 15194165801) (lf 15194165801)) (node (lf 202023) (lf 8386546981433380) (lf 202023) (lf 202023)))) (node (node (node (lf 99987) (lf 211313) (lf 6908804147998762) (lf 99987)) (node (lf 12869161) (lf 32245342232) (lf 12869161) (lf 12869161)) (node (lf 21274185) (lf 8739768852584512) (lf 21274185) (lf 21274185)) (node (lf 17343766097) (lf 8385168833792008) (lf 17343766097) (lf 17343766097))) (node (node (lf 27829018247) (lf 14182426123294) (lf 9023165829271600) (lf 27829018247)) (node (lf 8668024526163094) (lf 8458839066191902) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 59093705) (lf 8741145926484052) (lf 59093705) (lf 59093705)) (node (lf 17345866297) (lf 16785836384264) (lf 17345866297) (lf 17345866297))) (node (node (lf 17055257) (lf 26894728264) (lf 15968447275070) (lf 17055257)) (node (lf 17062194719) (lf 16522768597032) (lf 17062194719) (lf 17062194719)) (node (lf 124647) (lf 16247770109988) (lf 124647) (lf 124647)) (node (lf 17346916977) (lf 8315214016566292) (lf 17346916977) (lf 17346916977))) (node (node (lf 16103756350602) (lf 15416541862936) (lf 16103756350602) (lf 16103756350602)) (node (lf 54365831) (lf 7894105623393334) (lf 54365831) (lf 54365831)) (node (lf 17074703682788) (lf 16247775352888) (lf 17074703682788) (lf 17074703682788)) (node (lf 205107) (lf 9020690317477924) (lf 205107) (lf 205107)))) (node (node (node (lf 51718789) (lf 199555) (lf 8175853869497386) (lf 51718789)) (node (lf 63013041) (lf 21239451678) (lf 63013041) (lf 63013041)) (node (lf 108227) (lf 15418965147712) (lf 108227) (lf 108227)) (node (lf 34557255405) (lf 11700580406280) (lf 34557255405) (lf 34557255405))) (node (node (lf 41521) (lf 33337176104) (lf 15967641958456) (lf 41521)) (node (lf 10985779033828376) (lf 15416541862952) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 114331) (lf 15343537888264) (lf 114331) (lf 114331)) (node (lf 33484559033) (lf 8174063404992526) (lf 33484559033) (lf 33484559033))) (node (node (lf 91811) (lf 27700034638) (lf 8601235755161704) (lf 91811)) (node (lf 13219822918814) (lf 12530331184174) (lf 13219822918814) (lf 13219822918814)) (node (lf 28625477) (lf 16247770634278) (lf 28625477) (lf 28625477)) (node (lf 34559082688) (lf 11429460593700) (lf 34559082688) (lf 34559082688))) (node (node (lf 6589011471) (lf 14043757704216) (lf 6589011471) (lf 6589011471)) (node (lf 29178038921) (lf 14180672379958) (lf 29178038921) (lf 29178038921)) (node (lf 65918635) (lf 34393335356) (lf 65918635) (lf 65918635)) (node (lf 211273) (lf 8596691411293222) (lf 211273) (lf 211273)))) (node (node (node (lf 10760713) (lf 26213891096) (lf 9023439901874218) (lf 10760713)) (node (lf 47008405) (lf 6768202486936606) (lf 47008405) (lf 47008405)) (node (lf 61017) (lf 14183088299080) (lf 61017) (lf 61017)) (node (lf 6669628066400871474) (lf 12250336224264) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 41758355) (lf 15417633194038) (lf 8390123078604856) (lf 41758355)) (node (lf 25684694683) (lf 14593515615272) (lf 25684694683) (lf 25684694683)) (node (lf 59095757) (lf 16385201724424) (lf 59095757) (lf 59095757)) (node (lf 33355323) (lf 12113702576142) (lf 33355323) (lf 33355323))) (node (node (lf 12530342511750) (lf 12528165338136) (lf 12530342511750) (lf 12530342511750)) (node (lf 5769115597764849712) (lf 7191379175313454) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 118375) (lf 15972893773866) (lf 118375) (lf 118375)) (node (lf 216337) (lf 9018903611069476) (lf 216337) (lf 216337))) (node (node (lf 5444222897855681550) (lf 14045636759576) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 105037) (lf 8738943413551162) (lf 105037) (lf 105037)) (node (lf 31871060172) (lf 17623383081064) (lf 31871060172) (lf 31871060172)) (node (lf 218453) (lf 8597653483974694) (lf 218453) (lf 218453))))) (node (node (node (node (lf 69253) (lf 201065) (lf 12117460672554) (lf 69253)) (node (lf 32123997839) (lf 27681922072) (lf 32123997839) (lf 32123997839)) (node (lf 32132402831) (lf 24997591098) (lf 32132402831) (lf 32132402831)) (node (lf 8460704723606702) (lf 8313700577454088) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 105099) (lf 42792984) (lf 8316592164207664) (lf 105099)) (node (lf 15988452903) (lf 13765134290974) (lf 15988452903) (lf 15988452903)) (node (lf 25473621) (lf 8741144852742220) (lf 25473621) (lf 25473621)) (node (lf 17075377129684) (lf 13074975194120) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 79509) (lf 14594751899712) (lf 34393333820) (lf 79509)) (node (lf 17062723127) (lf 15420568410152) (lf 17062723127) (lf 17062723127)) (node (lf 52837) (lf 15347303339044) (lf 52837) (lf 52837)) (node (lf 6885977045520137278) (lf 8319473818849294) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 14103628297) (lf 30089957400) (lf 14103628297) (lf 14103628297)) (node (lf 28641168005) (lf 14591916025902) (lf 28641168005) (lf 28641168005)) (node (lf 6489131342348980264) (lf 17620552187952) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 203051) (lf 13491047004196) (lf 203051) (lf 203051)))) (node (node (node (lf 18092549) (lf 212339) (lf 8386547786739754) (lf 18092549)) (node (lf 25129) (lf 11978407432222) (lf 25129) (lf 25129)) (node (lf 13040392777) (lf 7895481355115584) (lf 13040392777) (lf 13040392777)) (node (lf 15195230801) (lf 6203875186985992) (lf 15195230801) (lf 15195230801))) (node (node (lf 14179603649670) (lf 17068644167710) (lf 9023578146135088) (lf 14179603649670)) (node (lf 8739122729) (lf 15414402269214) (lf 8739122729) (lf 8739122729)) (node (lf 63069) (lf 17070916956244) (lf 63069) (lf 63069)) (node (lf 6777925770117435448) (lf 9023160460562440) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 25461279) (lf 15420594372684) (lf 9023442586228798) (lf 25461279)) (node (lf 25954186927) (lf 17074673999912) (lf 25954186927) (lf 25954186927)) (node (lf 120515) (lf 16797525927972) (lf 120515) (lf 120515)) (node (lf 17346912833) (lf 8315626333429780) (lf 17346912833) (lf 17346912833))) (node (node (lf 16015915) (lf 23386938392) (lf 16015915) (lf 16015915)) (node (lf 14112034373) (lf 7894517940256822) (lf 14112034373) (lf 14112034373)) (node (lf 17074703681736) (lf 28369779772) (lf 17074703681736) (lf 17074703681736)) (node (lf 207161) (lf 17614231347236) (lf 207161) (lf 207161)))) (node (node (node (lf 10231303) (lf 213919) (lf 8176266186360874) (lf 10231303)) (node (lf 10774259677545490) (lf 7259959066123294) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 15726848581) (lf 16518477307968) (lf 15726848581) (lf 15726848581)) (node (lf 34557254377) (lf 8174474916549640) (lf 34557254377) (lf 34557254377))) (node (node (lf 47000211) (lf 14182430317614) (lf 17616915691576) (lf 47000211)) (node (lf 33470902967) (lf 23386938408) (lf 33470902967) (lf 33470902967)) (node (lf 128715) (lf 15347295998984) (lf 128715) (lf 128715)) (node (lf 34559341241) (lf 11426507803662) (lf 34559341241) (lf 34559341241))) (node (node (lf 60115589) (lf 16522790363232) (lf 9023586199198828) (lf 60115589)) (node (lf 8740698673) (lf 7190417102631982) (lf 8740698673) (lf 8740698673)) (node (lf 26511909) (lf 15348110221354) (lf 26511909) (lf 26511909)) (node (lf 197891) (lf 8314941286140964) (lf 197891) (lf 197891))) (node (node (lf 14911036943) (lf 17067426214936) (lf 14911036943) (lf 14911036943)) (node (lf 14870436743304) (lf 8741141899952182) (lf 14870436743304) (lf 14870436743304)) (node (lf 28628557) (lf 29980401726) (lf 28628557) (lf 28628557)) (node (lf 211277) (lf 6908253855309862) (lf 211277) (lf 211277)))) (node (node (node (lf 35982468) (lf 26218093592) (lf 8315767530480688) (lf 35982468)) (node (lf 64320165) (lf 8457052359783454) (lf 64320165) (lf 64320165)) (node (lf 111315) (lf 8459669337063496) (lf 111315) (lf 111315)) (node (lf 65922739) (lf 6697693350490120) (lf 65922739) (lf 65922739))) (node (node (lf 48049799) (lf 26220230710) (lf 13494536666172) (lf 48049799)) (node (lf 13081846043802) (lf 13769684058152) (lf 13081846043802) (lf 13081846043802)) (node (lf 113357) (lf 15346760698894) (lf 113357) (lf 113357)) (node (lf 17346917949) (lf 12663458394126) (lf 17346917949) (lf 17346917949))) (node (node (lf 8104935922943110) (lf 14039999593496) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34544644785) (lf 13767281774638) (lf 34544644785) (lf 34544644785)) (node (lf 62771943) (lf 16385210637354) (lf 62771943) (lf 62771943)) (node (lf 199957) (lf 6908253586874404) (lf 199957) (lf 199957))) (node (node (lf 23802500751) (lf 16519547359256) (lf 23802500751) (lf 23802500751)) (node (lf 11688643994620996) (lf 7895068232945722) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 17075330607) (lf 17623916806252) (lf 17075330607) (lf 17075330607)) (node (lf 214359) (lf 22301145126) (lf 214359) (lf 214359))))) (node (node (node (node (lf 99973) (lf 209257) (lf 8174891796815914) (lf 99973)) (node (lf 8385998717799566) (lf 28486707224) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 16385086164110) (lf 7895069038252096) (lf 16385086164110) (lf 16385086164110)) (node (lf 123505) (lf 6274106492733448) (lf 123505) (lf 123505))) (node (node (lf 12336655) (lf 21918928926) (lf 8317004481071152) (lf 12336655)) (node (lf 25684176551) (lf 8739764289181726) (lf 25684176551) (lf 25684176551)) (node (lf 31769177) (lf 17069843214412) (lf 31769177) (lf 31769177)) (node (lf 65400563) (lf 13487292057608) (lf 65400563) (lf 65400563))) (node (node (lf 16530959) (lf 16518897262656) (lf 17623358165052) (lf 16530959)) (node (lf 8471211567) (lf 27413485608) (lf 8471211567) (lf 8471211567)) (node (lf 58987) (lf 15349182394404) (lf 58987) (lf 58987)) (node (lf 17347443297) (lf 9023436143777806) (lf 17347443297) (lf 17347443297))) (node (node (lf 14107824649) (lf 33050648) (lf 14107824649) (lf 14107824649)) (node (lf 8036082504795268) (lf 15416549752878) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 33483510503) (lf 16385212734514) (lf 33483510503) (lf 33483510503)) (node (lf 216365) (lf 16377276037156) (lf 216365) (lf 216365)))) (node (node (node (lf 70277) (lf 207221) (lf 13491852310570) (lf 70277)) (node (lf 57905) (lf 13765120643102) (lf 57905) (lf 57905)) (node (lf 25469517) (lf 14182015081536) (lf 25469517) (lf 25469517)) (node (lf 15195218481) (lf 11425707740168) (lf 15195218481) (lf 15195218481))) (node (node (lf 12852745) (lf 25812566056) (lf 15966836652082) (lf 12852745)) (node (lf 16255315497) (lf 17063669198878) (lf 16255315497) (lf 16255315497)) (node (lf 6237280849675981850) (lf 16522772275296) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34559356661) (lf 9023985094289416) (lf 34559356661) (lf 34559356661))) (node (node (lf 49729) (lf 27431599180) (lf 16248963387472) (lf 49729)) (node (lf 25954180767) (lf 33319088168) (lf 25954180767) (lf 25954180767)) (node (lf 100003) (lf 15347303863334) (lf 100003) (lf 100003)) (node (lf 17345856065) (lf 19885226004) (lf 17345856065) (lf 17345856065))) (node (node (lf 28604971) (lf 14592978742296) (lf 28604971) (lf 28604971)) (node (lf 14112033289) (lf 13218600222774) (lf 14112033289) (lf 14112033289)) (node (lf 29152811) (lf 31193878588) (lf 29152811) (lf 29152811)) (node (lf 220481) (lf 8390120394250276) (lf 220481) (lf 220481)))) (node (node (node (lf 52236935) (lf 221565) (lf 16378081353770) (lf 52236935)) (node (lf 49112723) (lf 11978427882526) (lf 49112723) (lf 49112723)) (node (lf 6128983214411523092) (lf 7262026287585352) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17624595028200) (lf 6486037360566280) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 9716662359303172) (lf 17068648362030) (lf 8317005554812984) (lf 9716662359303172)) (node (lf 8471737907) (lf 14180660309032) (lf 8471737907) (lf 8471737907)) (node (lf 113245) (lf 29966235656) (lf 113245) (lf 113245)) (node (lf 9024343486083256) (lf 6485625849009166) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 5299825684777029154) (lf 30107565152) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17071665) (lf 8457054507267118) (lf 17071665) (lf 17071665)) (node (lf 61196965) (lf 28364535850) (lf 61196965) (lf 61196965)) (node (lf 205711) (lf 6485628801799204) (lf 205711) (lf 205711))) (node (node (lf 8468059663) (lf 14044563013656) (lf 8468059663) (lf 8468059663)) (node (lf 15971962423432) (lf 16517134606390) (lf 15971962423432) (lf 15971962423432)) (node (lf 32823885) (lf 17622166470718) (lf 32823885) (lf 32823885)) (node (lf 210255) (lf 8597103728156710) (lf 210255) (lf 210255)))) (node (node (node (lf 52499078) (lf 26222821400) (lf 12668027039792) (lf 52499078)) (node (lf 32797451428) (lf 7190827272011806) (lf 32797451428) (lf 32797451428)) (node (lf 111255) (lf 16519550525512) (lf 111255) (lf 111255)) (node (lf 16807945813) (lf 8386543223336968) (lf 16807945813) (lf 16807945813))) (node (node (lf 5047131659050690568) (lf 14044994508858) (lf 16380765699132) (lf 5047131659050690568)) (node (lf 17205014647962) (lf 15418957791272) (lf 17205014647962) (lf 17205014647962)) (node (lf 48671) (lf 15349176627214) (lf 48671) (lf 48671)) (node (lf 17346910781) (lf 8386544028643342) (lf 17346910781) (lf 17346910781))) (node (node (lf 14103629349) (lf 16513910193176) (lf 14103629349) (lf 14103629349)) (node (lf 34410429616) (lf 8739766436665390) (lf 34410429616) (lf 34410429616)) (node (lf 64872167) (lf 15349185540144) (lf 64872167) (lf 64872167)) (node (lf 220441) (lf 8385997225615396) (lf 220441) (lf 220441))) (node (node (lf 32124526247) (lf 14183613110296) (lf 32124526247) (lf 32124526247)) (node (lf 53843653) (lf 7895480549809210) (lf 53843653) (lf 53843653)) (node (lf 6597710796861000750) (lf 5780013451320328) (lf 6597710796861000750) (lf 6597710796861000750)) (node (lf 211297) (lf 16789862905894) (lf 211297) (lf 211297))))) (node (node (node (node (lf 99975) (lf 201071) (lf 9019316733239338) (lf 99975)) (node (lf 90673) (lf 30097326104) (lf 90673) (lf 90673)) (node (lf 15187877453) (lf 13769698218048) (lf 15187877453) (lf 15187877453)) (node (lf 15195757105) (lf 6907425195051016) (lf 15195757105) (lf 15195757105))) (node (node (lf 23529856651) (lf 13425303909406) (lf 16378886660144) (lf 23529856651)) (node (lf 25683650215) (lf 8739901728136222) (lf 25683650215) (lf 25683650215)) (node (lf 31765017) (lf 8741145121177678) (lf 31765017) (lf 31765017)) (node (lf 64868023) (lf 9020686559381512) (lf 64868023) (lf 64868023))) (node (node (lf 15281266963598) (lf 26222853184) (lf 17624163474492) (lf 15281266963598)) (node (lf 17062196783) (lf 27681922088) (lf 17062196783) (lf 17062196783)) (node (lf 124645) (lf 28362973220) (lf 124645) (lf 124645)) (node (lf 17347441217) (lf 11427313110036) (lf 17347441217) (lf 17347441217))) (node (node (lf 25144678027) (lf 13767268129816) (lf 25144678027) (lf 25144678027)) (node (lf 54366919) (lf 17065816682542) (lf 54366919) (lf 54366919)) (node (lf 32407669449) (lf 15349992946744) (lf 32407669449) (lf 32407669449)) (node (lf 219439) (lf 8175853064191012) (lf 219439) (lf 219439)))) (node (node (node (lf 76421) (lf 214393) (lf 16378081343530) (lf 76421)) (node (lf 32262677166) (lf 15414394376222) (lf 32262677166) (lf 32262677166)) (node (lf 29663817) (lf 14594331420736) (lf 29663817) (lf 29663817)) (node (lf 6633810031209914416) (lf 8596412506852360) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 21258767) (lf 30107549736) (lf 17616110395442) (lf 21258767)) (node (lf 16257413657) (lf 12805191785512) (lf 16257413657) (lf 16257413657)) (node (lf 128733) (lf 17074675052656) (lf 128733) (lf 128733)) (node (lf 33485083321) (lf 6485213532145678) (lf 33485083321) (lf 33485083321))) (node (node (lf 26147) (lf 16520374444110) (lf 17623895038032) (lf 26147)) (node (lf 25683648159) (lf 7471617203530798) (lf 25683648159) (lf 25683648159)) (node (lf 30724709) (lf 29974100006) (lf 30724709) (lf 30724709)) (node (lf 34559345345) (lf 9023436949084180) (lf 34559345345) (lf 34559345345))) (node (node (lf 28604965) (lf 24460160024) (lf 28604965) (lf 28604965)) (node (lf 5912387943877872648) (lf 7895342573983798) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62248619) (lf 31999188028) (lf 62248619) (lf 62248619)) (node (lf 202053) (lf 6485629070234662) (lf 202053) (lf 202053)))) (node (node (node (lf 43855495) (lf 215423) (lf 8600952555753514) (lf 43855495)) (node (lf 8527424342803602) (lf 7471615056047134) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8600134121530516) (lf 14045649344584) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17624595026096) (lf 8174887233413128) (lf 17624595026096) (lf 17624595026096))) (node (node (lf 76421) (lf 13426115510326) (lf 17616915701816) (lf 76421)) (node (lf 5660817894048289818) (lf 24460160040) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 24422989) (lf 18278555656) (lf 24422989) (lf 24422989)) (node (lf 128635) (lf 8315213211259918) (lf 128635) (lf 128635))) (node (node (lf 24607805063) (lf 33337179256) (lf 24607805063) (lf 24607805063)) (node (lf 33849917) (lf 7894516866514990) (lf 33849917) (lf 33849917)) (node (lf 64342725) (lf 14526160865322) (lf 64342725) (lf 64342725)) (node (lf 218023) (lf 8174478674646052) (lf 218023) (lf 218023))) (node (node (lf 14914706983) (lf 16518473613336) (lf 14914706983) (lf 14914706983)) (node (lf 53843595) (lf 24460720182) (lf 53843595) (lf 53843595)) (node (lf 16524545476812) (lf 31733897296) (lf 16524545476812) (lf 16524545476812)) (node (lf 211285) (lf 12666679619622) (lf 211285) (lf 211285)))) (node (node (node (lf 79499) (lf 28496930840) (lf 13492657616944) (lf 79499)) (node (lf 93751) (lf 8457464676646942) (lf 93751) (lf 93751)) (node (lf 114375) (lf 7895482965728332) (lf 114375) (lf 114375)) (node (lf 13097123365570644) (lf 13487288907784) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 79507) (lf 17068651507770) (lf 15969252575292) (lf 79507)) (node (lf 32799291) (lf 25802866728) (lf 32799291) (lf 32799291)) (node (lf 115297) (lf 29967818766) (lf 115297) (lf 115297)) (node (lf 6849983639570143324) (lf 19079919630) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 7661178377) (lf 23365963800) (lf 7661178377) (lf 7661178377)) (node (lf 102083) (lf 8458428896812078) (lf 102083) (lf 102083)) (node (lf 8671741968485542) (lf 14526162438192) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 207141) (lf 6697697108586532) (lf 207141) (lf 207141))) (node (node (lf 25681548967) (lf 17069842143256) (lf 25681548967) (lf 25681548967)) (node (lf 62241485) (lf 8741142436823098) (lf 62241485) (lf 62241485)) (node (lf 6597710727469374510) (lf 6905913366551560) (lf 6597710727469374510) (lf 6597710727469374510)) (node (lf 218465) (lf 15965226049574) (lf 218465) (lf 218465)))))) (node (node (node (node (node (lf 9735) (lf 207203) (lf 8601226896791590) (lf 9735)) (node (lf 32123999887) (lf 16520352668696) (lf 32123999887) (lf 32123999887)) (node (lf 6020121941324106766) (lf 16517672001594) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409231023) (lf 6202638236395528) (lf 32409231023) (lf 32409231023))) (node (node (lf 53288587) (lf 32263430168) (lf 16791205083184) (lf 53288587)) (node (lf 15986880039) (lf 7895064474849310) (lf 15986880039) (lf 15986880039)) (node (lf 126615) (lf 8740320219015244) (lf 126615) (lf 126615)) (node (lf 33484557013) (lf 16785836374024) (lf 33484557013) (lf 33484557013))) (node (node (lf 49102491) (lf 14182024780864) (lf 31703736380) (lf 49102491)) (node (lf 8740697631) (lf 26876088360) (lf 8740697631) (lf 8740697631)) (node (lf 17622443342040) (lf 14522665423892) (lf 17622443342040) (lf 17622443342040)) (node (lf 6886012574028577854) (lf 17611278546958) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 14105727525) (lf 27400359960) (lf 14105727525) (lf 14105727525)) (node (lf 5840189336398889988) (lf 8458841213675566) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16267907625) (lf 16246162642992) (lf 16267907625) (lf 16267907625)) (node (lf 204071) (lf 8597653215539236) (lf 204071) (lf 204071)))) (node (node (node (lf 6836920372497540) (lf 215409) (lf 12667221733418) (lf 6836920372497540)) (node (lf 17064495) (lf 33318563864) (lf 17064495) (lf 17064495)) (node (lf 15192072783) (lf 14044575602752) (lf 15192072783) (lf 15192072783)) (node (lf 17343766065) (lf 8596275067897864) (lf 17343766065) (lf 17343766065))) (node (node (lf 27829026447) (lf 14594742986782) (lf 8390122004863024) (lf 27829026447)) (node (lf 8668436978551958) (lf 8459663699918878) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 65389273) (lf 15421649502292) (lf 65389273) (lf 65389273)) (node (lf 16271069753) (lf 17610473250824) (lf 16271069753) (lf 16271069753))) (node (node (lf 25443865) (lf 14183643782220) (lf 8319480261300286) (lf 25443865)) (node (lf 17062190623) (lf 17072526508072) (lf 17062190623) (lf 17062190623)) (node (lf 118467) (lf 16383598451748) (lf 118467) (lf 118467)) (node (lf 17346916961) (lf 12114507882516) (lf 17346916961) (lf 17346916961))) (node (node (lf 16105366963338) (lf 16516057685016) (lf 16105366963338) (lf 16105366963338)) (node (lf 60657287) (lf 8457055581008950) (lf 60657287) (lf 60657287)) (node (lf 16524007557320) (lf 16383603694648) (lf 16524007557320) (lf 16524007557320)) (node (lf 220471) (lf 15964957614116) (lf 220471) (lf 220471)))) (node (node (node (lf 51726981) (lf 201607) (lf 8316591358901290) (lf 51726981)) (node (lf 10770410849977362) (lf 6415534129699870) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 124627) (lf 15418965672000) (lf 124627) (lf 124627)) (node (lf 32409246385) (lf 6696731277808648) (lf 32409246385) (lf 32409246385))) (node (node (lf 18702447680520) (lf 42793000) (lf 16242520913976) (lf 18702447680520)) (node (lf 10985779033821208) (lf 16516057685032) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 108235) (lf 15346490689544) (lf 108235) (lf 108235)) (node (lf 33484550841) (lf 8314800894396430) (lf 33484550841) (lf 33484550841))) (node (node (lf 84517) (lf 15421668114516) (lf 9023448223373416) (lf 84517)) (node (lf 13150432353438) (lf 12530331708462) (lf 13150432353438) (lf 13150432353438)) (node (lf 28625445) (lf 16385209588774) (lf 28625445) (lf 28625445)) (node (lf 34556985536) (lf 6696460157996068) (lf 34556985536) (lf 34556985536))) (node (node (lf 14911036971) (lf 14593515615256) (lf 14911036971) (lf 14911036971)) (node (lf 31325522569) (lf 8458842287417398) (lf 31325522569) (lf 31325522569)) (node (lf 61707947) (lf 34415116348) (lf 61707947) (lf 61707947)) (node (lf 213321) (lf 9018903879504934) (lf 213321) (lf 213321)))) (node (node (node (lf 19149321) (lf 42749976) (lf 8601364872617002) (lf 19149321)) (node (lf 64317093) (lf 7049677465744414) (lf 64317093) (lf 64317093)) (node (lf 60999) (lf 14183088823368) (lf 60999) (lf 60999)) (node (lf 64875251) (lf 12250341467144) (lf 64875251) (lf 64875251))) (node (node (lf 48049811) (lf 15419383005238) (lf 8601229312710712) (lf 48049811)) (node (lf 33738815147) (lf 15418152481832) (lf 33738815147) (lf 33738815147)) (node (lf 115421) (lf 17622152314888) (lf 115421) (lf 115421)) (node (lf 65922747) (lf 12113707819022) (lf 65922747) (lf 65922747))) (node (node (lf 15829952974498) (lf 12803044293656) (lf 15829952974498) (lf 15829952974498)) (node (lf 25954185905) (lf 7472854154121262) (lf 25954185905) (lf 25954185905)) (node (lf 29151847) (lf 16246161070122) (lf 29151847) (lf 29151847)) (node (lf 218385) (lf 6486041118662692) (lf 218385) (lf 218385))) (node (node (lf 5444222897855679502) (lf 14183076237336) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 14649955909) (lf 13219136569402) (lf 14649955909) (lf 14649955909)) (node (lf 32274499788) (lf 16386969361516) (lf 32274499788) (lf 32274499788)) (node (lf 221525) (lf 9019865952186406) (lf 221525) (lf 221525))))) (node (node (node (node (lf 71301) (lf 202089) (lf 6697148158074922) (lf 71301)) (node (lf 32128196239) (lf 15421642156056) (lf 32128196239) (lf 32128196239)) (node (lf 16385086166214) (lf 7191381591232576) (lf 16385086166214) (lf 16385086166214)) (node (lf 16524813900974) (lf 5851894024521736) (lf 16524813900974) (lf 16524813900974))) (node (node (lf 105093) (lf 51181592) (lf 8598067143015472) (lf 105093)) (node (lf 5588619561984085014) (lf 13765134815262) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 23374409) (lf 15420575760460) (lf 23374409) (lf 23374409)) (node (lf 33354359) (lf 8175849306094600) (lf 33354359) (lf 33354359))) (node (node (lf 113301) (lf 15418975371328) (lf 16248963387452) (lf 113301)) (node (lf 8740691487) (lf 16520084232232) (lf 8740691487) (lf 8740691487)) (node (lf 54885) (lf 14523474927652) (lf 54885) (lf 54885)) (node (lf 131713) (lf 8389842563551246) (lf 131713) (lf 131713))) (node (node (lf 7663276553) (lf 32241635352) (lf 7663276553) (lf 7663276553)) (node (lf 30791801541) (lf 8459665847402542) (lf 30791801541) (lf 30791801541)) (node (lf 6489412817325690920) (lf 17622162800688) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 204075) (lf 22032709668) (lf 204075) (lf 204075)))) (node (node (node (lf 9710085) (lf 199029) (lf 8597654020845610) (lf 9710085)) (node (lf 29647401) (lf 12528165343262) (lf 29647401) (lf 29647401)) (node (lf 15187876425) (lf 8458431312731200) (lf 15187876425) (lf 15187876425)) (node (lf 15195230769) (lf 6485350165793800) (lf 15195230769) (lf 15195230769))) (node (node (lf 14179607584394) (lf 26213939230) (lf 9023990462998576) (lf 14179607584394)) (node (lf 8739122713) (lf 8742238190362654) (lf 8739122713) (lf 8739122713)) (node (lf 42571) (lf 28487252052) (lf 42571) (lf 42571)) (node (lf 6777925770117427256) (lf 8390116636153864) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 33305) (lf 16520106008652) (lf 8600956045414468) (lf 33305)) (node (lf 25954186911) (lf 32244817960) (lf 25954186911) (lf 25954186911)) (node (lf 120483) (lf 17620549042212) (lf 120483) (lf 120483)) (node (lf 17346904641) (lf 12664263700500) (lf 17346904641) (lf 17346904641))) (node (node (lf 28598827) (lf 12806265531416) (lf 28598827) (lf 28598827)) (node (lf 14114132549) (lf 8457467897872438) (lf 14114132549) (lf 14114132549)) (node (lf 120427) (lf 29980392508) (lf 120427) (lf 120427)) (node (lf 210235) (lf 8319476771639332) (lf 210235) (lf 210235)))) (node (node (node (lf 37556871) (lf 215421) (lf 8317003675764778) (lf 37556871)) (node (lf 49114803) (lf 7893277768440862) (lf 49114803) (lf 49114803)) (node (lf 15725791765) (lf 17068232601664) (lf 15725791765) (lf 15725791765)) (node (lf 32408720049) (lf 8315212405953544) (lf 32408720049) (lf 32408720049))) (node (node (lf 47003283) (lf 14594747181102) (lf 13081417645112) (lf 47003283)) (node (lf 65372857) (lf 12806265531432) (lf 65372857) (lf 65372857)) (node (lf 104091) (lf 15348101308424) (lf 104091) (lf 104091)) (node (lf 33481405113) (lf 8314938333350926) (lf 33481405113) (lf 33481405113))) (node (node (lf 30644978820) (lf 17072546181216) (lf 9023998516062316) (lf 30644978820)) (node (lf 17071677) (lf 7260785847333934) (lf 17071677) (lf 17071677)) (node (lf 62247653) (lf 14523744937002) (lf 62247653) (lf 62247653)) (node (lf 199555) (lf 8385310030842916) (lf 199555) (lf 199555))) (node (node (lf 8468059687) (lf 24997032984) (lf 8468059687) (lf 8468059687)) (node (lf 15969948371080) (lf 15417622970422) (lf 15969948371080) (lf 15969948371080)) (node (lf 16806894157) (lf 15972899016766) (lf 16806894157) (lf 16806894157)) (node (lf 212301) (lf 12116929044518) (lf 212301) (lf 212301)))) (node (node (node (lf 26879528068) (lf 26220194840) (lf 12668021796912) (lf 26879528068)) (node (lf 64320149) (lf 12803061609502) (lf 64320149) (lf 64320149)) (node (lf 114393) (lf 15420038889544) (lf 114393) (lf 114393)) (node (lf 8813030826419378) (lf 12662658330632) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 6564361) (lf 26220231734) (lf 25522371644) (lf 6564361)) (node (lf 17205419664554) (lf 14044563013672) (lf 17205419664554) (lf 17205419664554)) (node (lf 49759) (lf 14522663851022) (lf 49759) (lf 49759)) (node (lf 16809519677) (lf 12663463637006) (lf 16809519677) (lf 16809519677))) (node (node (lf 6587436581) (lf 14177439071256) (lf 6587436581) (lf 6587436581)) (node (lf 25953923248) (lf 13767282298926) (lf 25953923248) (lf 25953923248)) (node (lf 64869095) (lf 16795916888106) (lf 64869095) (lf 64869095)) (node (lf 205077) (lf 12116660609060) (lf 205077) (lf 205077))) (node (node (lf 32124526251) (lf 17069305270296) (lf 32124526251) (lf 32124526251)) (node (lf 11688645606021706) (lf 8458018190561338) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 15195741743) (lf 17623919951980) (lf 15195741743) (lf 15195741743)) (node (lf 217431) (lf 15965226039334) (lf 217431) (lf 217431))))) (node (node (node (node (lf 71303) (lf 200045) (lf 8315629286219818) (lf 71303)) (node (lf 8386960926004366) (lf 28487231512) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 8389164117101710) (lf 8458018995867712) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 15195757161) (lf 6485212726839304) (lf 15195757161) (lf 15195757161))) (node (node (lf 20725263) (lf 26213896222) (lf 9020691928090672) (lf 20725263)) (node (lf 33201943223) (lf 14040012199966) (lf 33201943223) (lf 33201943223)) (node (lf 25473561) (lf 27413510220) (lf 25473561) (lf 25473561)) (node (lf 65400551) (lf 8176261622958088) (lf 65400551) (lf 65400551))) (node (node (lf 25677346447) (lf 17068653080640) (lf 16386939738172) (lf 25677346447)) (node (lf 8471211551) (lf 15420836846632) (lf 8471211551) (lf 8471211551)) (node (lf 6381115388755739682) (lf 28362962980) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17347443265) (lf 5992633124538388) (lf 17347443265) (lf 17347443265))) (node (node (lf 87595) (lf 12530312829976) (lf 87595) (lf 87595)) (node (lf 8036632260609156) (lf 8742240337846318) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 32407670473) (lf 17622163324978) (lf 32407670473) (lf 32407670473)) (node (lf 219437) (lf 16789594470436) (lf 219437) (lf 219437)))) (node (node (node (lf 39129733) (lf 203659) (lf 22838016042) (lf 39129733)) (node (lf 29647401) (lf 14039999598622) (lf 29647401) (lf 29647401)) (node (lf 29663821) (lf 7895893671979072) (lf 29663821) (lf 29663821)) (node (lf 17343763025) (lf 8174200038640648) (lf 17343763025) (lf 17343763025))) (node (node (lf 21241353) (lf 26886311976) (lf 16241715607602) (lf 21241353)) (node (lf 16255315481) (lf 17063669723166) (lf 16255315481) (lf 16255315481)) (node (lf 114397) (lf 17072527568992) (lf 114397) (lf 114397)) (node (lf 33485089513) (lf 5851894829828110) (lf 33485089513) (lf 33485089513))) (node (node (lf 18979) (lf 14596229081166) (lf 16386402865232) (lf 18979)) (node (lf 25684700847) (lf 33093672) (lf 25684700847) (lf 25684700847)) (node (lf 8530729332999330) (lf 15348109172774) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 17343758913) (lf 15962810120212) (lf 17343758913) (lf 17343758913))) (node (node (lf 16015909) (lf 15417615608856) (lf 16015909) (lf 16015909)) (node (lf 14114132489) (lf 8458017653690422) (lf 14114132489) (lf 14114132489)) (node (lf 62773995) (lf 31197024316) (lf 62773995) (lf 62773995)) (node (lf 222127) (lf 8601226628356132) (lf 222127) (lf 222127)))) (node (node (node (lf 39657095) (lf 210303) (lf 17615036653610) (lf 39657095)) (node (lf 63796915) (lf 11978428406814) (lf 63796915) (lf 63796915)) (node (lf 32939281045) (lf 7895344989902920) (lf 32939281045) (lf 32939281045)) (node (lf 9023792654438576) (lf 12112897269768) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 18977855382532) (lf 23396677678) (lf 9020693001832504) (lf 18977855382532)) (node (lf 8471737899) (lf 14592978742312) (lf 8471737899) (lf 8471737899)) (node (lf 25475669) (lf 15349980363784) (lf 25475669) (lf 25475669)) (node (lf 8777846451450040) (lf 11701385712654) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 5299825134215644166) (lf 30115953760) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17070649) (lf 8738529486074926) (lf 17070649) (lf 17070649)) (node (lf 64346853) (lf 29975148586) (lf 64346853) (lf 64346853)) (node (lf 207763) (lf 11704338502692) (lf 207763) (lf 207763))) (node (node (lf 14914706987) (lf 14182002491416) (lf 14914706987) (lf 14914706987)) (node (lf 20748875) (lf 16517135130678) (lf 20748875) (lf 20748875)) (node (lf 6561611630829422668) (lf 28371361860) (lf 6561611630829422668) (lf 6561611630829422668)) (node (lf 215375) (lf 9019316196368422) (lf 215375) (lf 215375)))) (node (node (node (lf 52499076) (lf 26894700568) (lf 8175442357940272) (lf 52499076)) (node (lf 32797451412) (lf 7261196016713758) (lf 32797451412) (lf 32797451412)) (node (lf 108231) (lf 17069306343496) (lf 108231) (lf 108231)) (node (lf 16808995413) (lf 8597649457442824) (lf 16808995413) (lf 16808995413))) (node (node (lf 79387) (lf 15418170064954) (lf 16793084132412) (lf 79387)) (node (lf 8809174868251802) (lf 16518473613352) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 115423) (lf 28357195790) (lf 115423) (lf 115423)) (node (lf 17346902589) (lf 9019862730960910) (lf 17346902589) (lf 17346902589))) (node (node (lf 7663276583) (lf 17063668104216) (lf 7663276583) (lf 7663276583)) (node (lf 34410426544) (lf 14042159683630) (lf 34410426544) (lf 34410426544)) (node (lf 62770855) (lf 28366108720) (lf 62770855) (lf 62770855)) (node (lf 198949) (lf 8597103459721252) (lf 198949) (lf 198949))) (node (node (lf 25682075279) (lf 14595931543576) (lf 25682075279) (lf 25682075279)) (node (lf 62233291) (lf 8458430507424826) (lf 62233291) (lf 62233291)) (node (lf 6597218146260130862) (lf 5850382196022280) (lf 6597218146260130862) (lf 6597218146260130862)) (node (lf 213345) (lf 17614499772454) (lf 213345) (lf 213345))))) (node (node (node (node (lf 75403) (lf 203119) (lf 8315766725174314) (lf 75403)) (node (lf 17064495) (lf 30097850392) (lf 17064495) (lf 17064495)) (node (lf 21274189) (lf 7262025213843520) (lf 21274189) (lf 21274189)) (node (lf 17343766121) (lf 11288268785672) (lf 17343766121) (lf 17343766121))) (node (node (lf 27824823947) (lf 13426109218846) (lf 17615841959984) (lf 27824823947)) (node (lf 6697699689188502) (lf 14177451154462) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 59093717) (lf 15420844720206) (lf 59093717) (lf 59093717)) (node (lf 17075645566134) (lf 15961199517704) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 15281266961550) (lf 14045667956808) (lf 17624968783932) (lf 15281266961550)) (node (lf 17062196767) (lf 16521157978152) (lf 17062196767) (lf 17062196767)) (node (lf 117443) (lf 29973585956) (lf 117443) (lf 117443)) (node (lf 17347437153) (lf 6204151675507732) (lf 17347437153) (lf 17347437153))) (node (node (lf 31590276779) (lf 14042147085336) (lf 31590276779) (lf 31590276779)) (node (lf 60658375) (lf 17065817206830) (lf 60658375) (lf 60658375)) (node (lf 33481411273) (lf 15971286831160) (lf 33481411273) (lf 33481411273)) (node (lf 197939) (lf 8316590553594916) (lf 197939) (lf 197939)))) (node (node (node (lf 84613) (lf 215971) (lf 16790399776810) (lf 84613)) (node (lf 63005358) (lf 16513910198302) (lf 63005358) (lf 63005358)) (node (lf 29672017) (lf 14594331945024) (lf 29672017) (lf 29672017)) (node (lf 6633810031208865840) (lf 9018624975064072) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 25097) (lf 30115938344) (lf 13081412925496) (lf 25097)) (node (lf 16255308313) (lf 13217510218792) (lf 16255308313) (lf 16255308313)) (node (lf 113307) (lf 17074675576944) (lf 113307) (lf 113307)) (node (lf 34559355625) (lf 11289068849166) (lf 34559355625) (lf 34559355625))) (node (node (lf 84643) (lf 17070130262094) (lf 17624163474512) (lf 84643)) (node (lf 13219823971502) (lf 7893829671742510) (lf 13219823971502) (lf 13219823971502)) (node (lf 27576901) (lf 15349988228134) (lf 27576901) (lf 27576901)) (node (lf 34557248193) (lf 5992772710976548) (lf 34557248193) (lf 34557248193))) (node (node (lf 20630354288682) (lf 24460684312) (lf 20630354288682) (lf 20630354288682)) (node (lf 5912387943877871624) (lf 8458292531599414) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 65920747) (lf 32002333756) (lf 65920747) (lf 65920747)) (node (lf 204101) (lf 11704606938150) (lf 204101) (lf 204101)))) (node (node (node (lf 52252295) (lf 217471) (lf 9023165023965226) (lf 52252295)) (node (lf 48588453) (lf 7893827524258846) (lf 48588453) (lf 48588453)) (node (lf 8599858840176788) (lf 14045649868872) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17624594501808) (lf 8315624722817032) (lf 17624594501808) (lf 17624594501808))) (node (node (lf 55913093) (lf 14044993460278) (lf 8319479455993912) (lf 55913093)) (node (lf 25684698795) (lf 24460684328) (lf 25684698795) (lf 25684698795)) (node (lf 32815701) (lf 29966245896) (lf 32815701) (lf 32815701)) (node (lf 33356411) (lf 8385581955961870) (lf 33356411) (lf 33356411))) (node (node (lf 31052357287) (lf 51182716) (lf 31052357287) (lf 31052357287)) (node (lf 17068593) (lf 8738941802938414) (lf 17068593) (lf 17068593)) (node (lf 64342693) (lf 28364546090) (lf 64342693) (lf 64342693)) (node (lf 220075) (lf 8315216164049956) (lf 220075) (lf 220075))) (node (node (lf 14910508559) (lf 17068231524376) (lf 14910508559) (lf 14910508559)) (node (lf 61710027) (lf 7190831030108218) (lf 61710027) (lf 61710027)) (node (lf 32274502884) (lf 34418262096) (lf 32274502884) (lf 32274502884)) (node (lf 212309) (lf 12666684862502) (lf 212309) (lf 212309)))) (node (node (node (lf 87691) (lf 28505319448) (lf 23643322416) (lf 87691)) (node (lf 8470687283) (lf 8738939655454750) (lf 8470687283) (lf 8470687283)) (node (lf 126687) (lf 8458432923343948) (lf 126687) (lf 126687)) (node (lf 13097123769010260) (lf 18274613256) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 79499) (lf 25007290426) (lf 16244131530812) (lf 79499)) (node (lf 32801341) (lf 14045636759592) (lf 32801341) (lf 32801341)) (node (lf 33866321) (lf 15972886433806) (lf 33866321) (lf 33866321)) (node (lf 6849983639570135100) (lf 15962004813838) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 14107824679) (lf 24441802776) (lf 14107824679) (lf 14107824679)) (node (lf 104131) (lf 8739903875619886) (lf 104131) (lf 104131)) (node (lf 119401) (lf 28366118960) (lf 119401) (lf 119401)) (node (lf 208165) (lf 12666416427044) (lf 208165) (lf 208165))) (node (node (lf 23533014671) (lf 27412961304) (lf 23533014671) (lf 23533014671)) (node (lf 16247378252996) (lf 15418159841338) (lf 16247378252996) (lf 16247378252996)) (node (lf 32409245391) (lf 9776440286216) (lf 32409245391) (lf 32409245391)) (node (lf 220075) (lf 16240105005094) (lf 220075) (lf 220075)))))) (node (node (node (node (node (lf 34323) (lf 209251) (lf 9023439365003302) (lf 34323)) (node (lf 25681546895) (lf 17070110579736) (lf 25681546895) (lf 25681546895)) (node (lf 6020685853485732878) (lf 17067427295290) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16524813913294) (lf 10188751906824) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 44906123) (lf 33328787480) (lf 17615841949744) (lf 44906123)) (node (lf 8470160935) (lf 8458014432464926) (lf 8470160935) (lf 8470160935)) (node (lf 8670640303869078) (lf 14595942557772) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65399525) (lf 17610473240584) (lf 65399525) (lf 65399525))) (node (node (lf 49100435) (lf 14182435036224) (lf 31972696124) (lf 49100435)) (node (lf 17062723131) (lf 26876612648) (lf 17062723131) (lf 17062723131)) (node (lf 34418834652) (lf 15346766466084) (lf 34418834652) (lf 34418834652)) (node (lf 6886012574026480702) (lf 16786641690638) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 7661177353) (lf 27669319704) (lf 7661177353) (lf 7661177353)) (node (lf 5840189336935760900) (lf 8740316192483374) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 6489413298765219912) (lf 16247773255728) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 208167) (lf 9019865683750948) (lf 208167) (lf 208167)))) (node (node (node (lf 68101) (lf 216433) (lf 8175441552633898) (lf 68101)) (node (lf 29647407) (lf 33319088152) (lf 29647407) (lf 29647407)) (node (lf 25469519) (lf 14044576127040) (lf 25469519) (lf 25469519)) (node (lf 15195742769) (lf 9018487536109576) (lf 15195742769) (lf 15195742769))) (node (node (lf 11978432910470) (lf 15419376713758) (lf 8601228238968880) (lf 11978432910470)) (node (lf 8668436843023510) (lf 8741138678726686) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 65385161) (lf 15421650026580) (lf 65385161) (lf 65385161)) (node (lf 17345860153) (lf 8319473013542920) (lf 17345860153) (lf 17345860153))) (node (node (lf 33311) (lf 14595952257100) (lf 8600955240108094) (lf 33311)) (node (lf 5730834862954798110) (lf 30097326120) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 118435) (lf 16385209064484) (lf 118435) (lf 118435)) (node (lf 17346916929) (lf 6697145205284884) (lf 17346916929) (lf 17346916929))) (node (node (lf 8245948290253962) (lf 17065815596056) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 102985) (lf 12806283359286) (lf 102985) (lf 102985)) (node (lf 17073763371208) (lf 16385214307384) (lf 17073763371208) (lf 17073763371208)) (node (lf 201017) (lf 16239836569636) (lf 201017) (lf 201017)))) (node (node (node (lf 69127) (lf 211325) (lf 8598066337709098) (lf 69127)) (node (lf 10774259678340642) (lf 6556271619103774) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 108179) (lf 8742242753765440) (lf 108179) (lf 108179)) (node (lf 32409244337) (lf 6907837511914504) (lf 32409244337) (lf 32409244337))) (node (node (lf 13380115) (lf 13770113454126) (lf 16379960391736) (lf 13380115)) (node (lf 50688695) (lf 17065815596072) (lf 50688695) (lf 50688695)) (node (lf 128723) (lf 15346759126024) (lf 128723) (lf 128723)) (node (lf 34559349465) (lf 8385169639098382) (lf 34559349465) (lf 34559349465))) (node (node (lf 10766853) (lf 28505341012) (lf 8601373194116200) (lf 10766853)) (node (lf 98881) (lf 6768204634420270) (lf 98881) (lf 98881)) (node (lf 30722629) (lf 17622160179238) (lf 30722629) (lf 30722629)) (node (lf 17694254547136) (lf 11429465836580) (lf 17694254547136) (lf 17694254547136))) (node (node (lf 6589009423) (lf 15418152481816) (lf 6589009423) (lf 6589009423)) (node (lf 31329718921) (lf 14592989767734) (lf 31329718921) (lf 31329718921)) (node (lf 8812479994762410) (lf 34393341500) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 214345) (lf 6486041387098150) (lf 214345) (lf 214345)))) (node (node (node (lf 19157513) (lf 51138584) (lf 9023989657692202) (lf 19157513)) (node (lf 64317077) (lf 7260783699850270) (lf 64317077) (lf 64317077)) (node (lf 36375) (lf 8458844703336520) (lf 36375) (lf 36375)) (node (lf 65923827) (lf 8597237140579336) (lf 65923827) (lf 65923827))) (node (node (lf 41758343) (lf 16517144830006) (lf 9023441780922424) (lf 41758343)) (node (lf 25145726619) (lf 17067426214952) (lf 25145726619) (lf 25145726619)) (node (lf 58043085) (lf 14521858541582) (lf 58043085) (lf 58043085)) (node (lf 65918651) (lf 8174888038719502) (lf 65918651) (lf 65918651))) (node (node (lf 15828877395078) (lf 13215362726936) (lf 15828877395078) (lf 15828877395078)) (node (lf 34544647865) (lf 8458016579948590) (lf 34544647865) (lf 34544647865)) (node (lf 27577895) (lf 16247771682858) (lf 27577895) (lf 27577895)) (node (lf 220433) (lf 12116655366180) (lf 220433) (lf 220433))) (node (node (lf 23802500775) (lf 14595394670616) (lf 23802500775) (lf 23802500775)) (node (lf 14651005509) (lf 13219137093690) (lf 14651005509) (lf 14651005509)) (node (lf 122479) (lf 16799283079276) (lf 122479) (lf 122479)) (node (lf 210263) (lf 13078997006374) (lf 210263) (lf 210263))))) (node (node (node (node (lf 75397) (lf 204137) (lf 6908254392180778) (lf 75397)) (node (lf 6697148857535630) (lf 16521157978136) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 15283559959694) (lf 7261750335934528) (lf 15283559959694) (lf 15283559959694)) (node (lf 16524812852398) (lf 5992631513925640) (lf 16524812852398) (lf 16524812852398))) (node (node (lf 53548164) (lf 42794008) (lf 13492660766768) (lf 53548164)) (node (lf 25684176563) (lf 7473126884546590) (lf 25684176563) (lf 25684176563)) (node (lf 31765077) (lf 15420576284748) (lf 31765077) (lf 31765077)) (node (lf 31780407) (lf 8316586795498504) (lf 31780407) (lf 31780407))) (node (node (lf 57750676) (lf 15419385626688) (lf 16386402865212) (lf 57750676)) (node (lf 17062723119) (lf 17069842143272) (lf 17062723119) (lf 17062723119)) (node (lf 54887) (lf 15348108648484) (lf 54887) (lf 54887)) (node (lf 17347443321) (lf 8600948797657102) (lf 17347443321) (lf 17347443321))) (node (node (lf 14107828777) (lf 33317474328) (lf 14107828777) (lf 14107828777)) (node (lf 8036632798268098) (lf 8741140826210350) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 6489413298765205544) (lf 29977245746) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 208171) (lf 15964957603876) (lf 208171) (lf 208171)))) (node (node (node (lf 18098693) (lf 200053) (lf 9019866489057322) (lf 18098693)) (node (lf 33329) (lf 12803044298782) (lf 33329) (lf 33329)) (node (lf 21273161) (lf 8739906291539008) (lf 21273161) (lf 21273161)) (node (lf 17343765073) (lf 11425702497288) (lf 17343765073) (lf 17343765073))) (node (node (lf 14179607584390) (lf 26213940254) (lf 12668290232370) (lf 14179607584390)) (node (lf 16257413687) (lf 16513913380894) (lf 16257413687) (lf 16257413687)) (node (lf 63051) (lf 8742247048732768) (lf 63051) (lf 63051)) (node (lf 6777925770114281528) (lf 8601222870259720) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 49689) (lf 17069861826636) (lf 9023443391535172) (lf 49689)) (node (lf 25954184879) (lf 32245342248) (lf 25954184879) (lf 25954184879)) (node (lf 124611) (lf 17622159654948) (lf 124611) (lf 124611)) (node (lf 17345864289) (lf 8316176089247764) (lf 17345864289) (lf 17345864289))) (node (node (lf 16012837) (lf 13218583964696) (lf 16012837) (lf 16012837)) (node (lf 10890807817) (lf 8738942876680246) (lf 10890807817) (lf 10890807817)) (node (lf 29153899) (lf 55353404) (lf 29153899) (lf 29153899)) (node (lf 203071) (lf 8389845516341284) (lf 203071) (lf 203071)))) (node (node (node (lf 39654023) (lf 217469) (lf 15965762920490) (lf 39654023)) (node (lf 48064147) (lf 8456227726056478) (lf 48064147) (lf 48064147)) (node (lf 6128983214411523140) (lf 17068233125952) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34557254321) (lf 8596687384761352) (lf 34557254321) (lf 34557254321))) (node (node (lf 7400970914441363) (lf 15416559452206) (lf 8175855748545592) (lf 7400970914441363)) (node (lf 33336423094) (lf 13218583964712) (lf 33336423094) (lf 33336423094)) (node (lf 128667) (lf 15349175054344) (lf 128667) (lf 128667)) (node (lf 9024343486091480) (lf 8385307078052878) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 7394316839) (lf 30107564128) (lf 7394316839) (lf 7394316839)) (node (lf 17331158589) (lf 7471892081439790) (lf 17331158589) (lf 17331158589)) (node (lf 64344805) (lf 14524550246442) (lf 64344805) (lf 64344805)) (node (lf 201607) (lf 9018628733160484) (lf 201607) (lf 201607))) (node (node (lf 6319525391) (lf 24997557272) (lf 6319525391) (lf 6319525391)) (node (lf 8177644761352328) (lf 15417623494710) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32825965) (lf 16247776925758) (lf 32825965) (lf 32825965)) (node (lf 216397) (lf 8174891259944998) (lf 216397) (lf 216397)))) (node (node (node (lf 26879528068) (lf 26221245464) (lf 6697698719199280) (lf 26879528068)) (node (lf 64309909) (lf 12803062133790) (lf 64309909) (lf 64309909)) (node (lf 111303) (lf 15420039413832) (lf 111303) (lf 111303)) (node (lf 125557) (lf 8175436989231112) (lf 125557) (lf 125557))) (node (node (lf 14955029) (lf 13219146793018) (lf 15968447265852) (lf 14955029)) (node (lf 17205419664538) (lf 14182002491432) (lf 17205419664538) (lf 17205419664538)) (node (lf 48719) (lf 15347297571854) (lf 48719) (lf 48719)) (node (lf 17346914925) (lf 8175437794537486) (lf 17346914925) (lf 17346914925))) (node (node (lf 7661178405) (lf 14589757504536) (lf 7661178405) (lf 7661178405)) (node (lf 17618139967664) (lf 7262022797924398) (lf 17618139967664) (lf 17618139967664)) (node (lf 61198023) (lf 17620550615082) (lf 61198023) (lf 61198023)) (node (lf 206101) (lf 8174890991509540) (lf 206101) (lf 206101))) (node (node (lf 25682075303) (lf 26876088344) (lf 25682075303) (lf 25682075303)) (node (lf 11688645605233732) (lf 13768892911674) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 14925209135) (lf 17624188387438) (lf 14925209135) (lf 14925209135)) (node (lf 212315) (lf 16240104994854) (lf 212315) (lf 212315))))) (node (node (node (node (lf 75399) (lf 207213) (lf 8385998030921770) (lf 75399)) (node (lf 8386960926002318) (lf 16522768597016) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 10892384841) (lf 8739493974675520) (lf 10892384841) (lf 10892384841)) (node (lf 17343766125) (lf 11288263542792) (lf 17343766125) (lf 17343766125))) (node (node (lf 20733455) (lf 12528863702046) (lf 15966568226864) (lf 20733455)) (node (lf 24878337687) (lf 14040012724254) (lf 24878337687) (lf 24878337687)) (node (lf 31765065) (lf 7895895551027278) (lf 31765065) (lf 31765065)) (node (lf 65400503) (lf 8316999112361992) (lf 65400503) (lf 65400503))) (node (node (lf 15277104901262) (lf 25812596800) (lf 16799258171452) (lf 15277104901262)) (node (lf 17062196791) (lf 16520352668712) (lf 17062196791) (lf 17062196791)) (node (lf 118501) (lf 29973575716) (lf 118501) (lf 118501)) (node (lf 17347441265) (lf 6203739358644244) (lf 17347441265) (lf 17347441265))) (node (node (lf 15490603) (lf 12805191785496) (lf 15490603) (lf 15490603)) (node (lf 8036632797480068) (lf 16516060864558) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 33481412297) (lf 28368205880) (lf 33481412297) (lf 33481412297)) (node (lf 210223) (lf 17614231336996) (lf 210223) (lf 210223)))) (node (node (node (lf 43324037) (lf 211321) (lf 15965762910250) (lf 43324037)) (node (lf 32397157039) (lf 14177439076382) (lf 32397157039) (lf 32397157039)) (node (lf 15192072777) (lf 8458843629594688) (lf 15192072777) (lf 15192072777)) (node (lf 17343762993) (lf 8314937528044552) (lf 17343762993) (lf 17343762993))) (node (node (lf 25103) (lf 26894700584) (lf 17616110385202) (lf 25103)) (node (lf 8739115545) (lf 21239494686) (lf 8739115545) (lf 8739115545)) (node (lf 113363) (lf 17072528093280) (lf 113363) (lf 113363)) (node (lf 34559356649) (lf 5992632319232014) (lf 34559356649) (lf 34559356649))) (node (node (lf 20003) (lf 15420854419534) (lf 17623358165072) (lf 20003)) (node (lf 25684700831) (lf 6556823522405422) (lf 25684700831) (lf 25684700831)) (node (lf 117349) (lf 15349182918694) (lf 117349) (lf 117349)) (node (lf 34559353569) (lf 16237689075732) (lf 34559353569) (lf 34559353569))) (node (node (lf 28598821) (lf 16517131430936) (lf 28598821) (lf 28598821)) (node (lf 5912387943877872708) (lf 13768356040758) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65919723) (lf 31730751548) (lf 65919723) (lf 65919723)) (node (lf 198981) (lf 9023439096567844) (lf 198981) (lf 198981)))) (node (node (node (lf 43851399) (lf 211867) (lf 8319477576945706) (lf 43851399)) (node (lf 63792787) (lf 6556821374921758) (lf 63792787) (lf 63792787)) (node (lf 8600134121530564) (lf 8458294947518536) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16593399697584) (lf 6908249828777992) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 18977856170500) (lf 26218133550) (lf 15967641968696) (lf 18977856170500)) (node (lf 8202774059) (lf 16517131430952) (lf 8202774059) (lf 8202774059)) (node (lf 25475661) (lf 18275409928) (lf 25475661) (lf 25475661)) (node (lf 9024343482937528) (lf 11701390955534) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 5299825683971458054) (lf 17074685276272) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17331157561) (lf 12805209093166) (lf 17331157561) (lf 17331157561)) (node (lf 62245573) (lf 14525355555882) (lf 62245573) (lf 62245573)) (node (lf 209815) (lf 6696735035905060) (lf 209815) (lf 209815))) (node (node (lf 14910510607) (lf 14594320924696) (lf 14910510607) (lf 14910510607)) (node (lf 54368971) (lf 17066890424374) (lf 54368971) (lf 54368971)) (node (lf 32408721101) (lf 31193878608) (lf 32408721101) (lf 32408721101)) (node (lf 216399) (lf 12254362756134) (lf 216399) (lf 216399)))) (node (node (node (lf 11279883) (lf 27431573528) (lf 8316179847344176) (lf 11279883)) (node (lf 32795871380) (lf 7472302250819614) (lf 32795871380) (lf 32795871380)) (node (lf 126675) (lf 17069306867784) (lf 126675) (lf 126675)) (node (lf 13097123769017444) (lf 9019861925654536) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 15482395) (lf 15419384053818) (lf 17617720998972) (lf 15482395)) (node (lf 17070651) (lf 17068231524392) (lf 17070651) (lf 17070651)) (node (lf 114383) (lf 29967808526) (lf 114383) (lf 114383)) (node (lf 16807942717) (lf 13075775780878) (lf 16807942717) (lf 16807942717))) (node (node (lf 6587436553) (lf 21238922264) (lf 6587436553) (lf 6587436553)) (node (lf 35395) (lf 14042160207918) (lf 35395) (lf 35395)) (node (lf 64868007) (lf 29976721456) (lf 64868007) (lf 64868007)) (node (lf 199973) (lf 9019315927932964) (lf 199973) (lf 199973))) (node (node (lf 32128197295) (lf 15420568410136) (lf 32128197295) (lf 32128197295)) (node (lf 58038981) (lf 14181209250874) (lf 58038981) (lf 58038981)) (node (lf 6597710796860988462) (lf 6483700898339848) (lf 6597710796860988462) (lf 6597710796860988462)) (node (lf 215393) (lf 8175853332626470) (lf 215393) (lf 215393))))) (node (node (node (node (lf 83595) (lf 205711) (lf 12667216490538) (lf 83595)) (node (lf 25135) (lf 17074673999896) (lf 25135) (lf 25135)) (node (lf 13040393801) (lf 7473131447949376) (lf 13040393801) (lf 13040393801)) (node (lf 15195755089) (lf 8174062599686152) (lf 15195755089) (lf 15195755089))) (node (node (lf 23529856647) (lf 13770109259806) (lf 8319478382252080) (lf 23529856647)) (node (lf 8668436978558118) (lf 14177451678750) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 56994505) (lf 27681945678) (lf 56994505) (lf 56994505)) (node (lf 127609) (lf 16236078473224) (lf 127609) (lf 127609))) (node (node (lf 7824008685366414) (lf 16519569137736) (lf 13494539814974) (lf 7824008685366414)) (node (lf 8470158879) (lf 17070915889192) (lf 8470158879) (lf 8470158879)) (node (lf 117411) (lf 15972892200996) (lf 117411) (lf 117411)) (node (lf 17347437121) (lf 6485626654315540) (lf 17347437121) (lf 17347437121))) (node (node (lf 12805221467274) (lf 14179586563096) (lf 12805221467274) (lf 12805221467274)) (node (lf 52792967) (lf 23386978350) (lf 52792967) (lf 52792967)) (node (lf 33483510473) (lf 15972897443896) (lf 33483510473) (lf 33483510473)) (node (lf 199987) (lf 9020278000614436) (lf 199987) (lf 199987)))) (node (node (node (lf 100997) (lf 217465) (lf 17615036643370) (lf 100997)) (node (lf 32262677166) (lf 17063668109342) (lf 32262677166) (lf 32262677166)) (node (lf 43603) (lf 8459668263321664) (lf 43603) (lf 43603)) (node (lf 6633810030940430384) (lf 6204150064894984) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 41481) (lf 32263430184) (lf 13493731358776) (lf 41481)) (node (lf 10981929802813464) (lf 13767268129832) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 114379) (lf 32245348464) (lf 114379) (lf 114379)) (node (lf 34559355609) (lf 6696319766251534) (lf 34559355609) (lf 34559355609))) (node (node (lf 85667) (lf 27681397827) (lf 17624968783952) (lf 85667)) (node (lf 13219823971486) (lf 8456779629358126) (lf 13219823971486) (lf 13219823971486)) (node (lf 27576869) (lf 15972892725286) (lf 27576869) (lf 27576869)) (node (lf 34559090912) (lf 6203878945082404) (lf 34559090912) (lf 34559090912))) (node (node (lf 89647) (lf 13219120837656) (lf 89647) (lf 89647)) (node (lf 27030030985) (lf 7895480012938294) (lf 27030030985) (lf 27030030985)) (node (lf 62772939) (lf 32804497468) (lf 62772939) (lf 62772939)) (node (lf 206149) (lf 8174478943081510) (lf 206149) (lf 206149)))) (node (node (node (lf 6977933276680327) (lf 219519) (lf 8390121199556650) (lf 6977933276680327)) (node (lf 48588437) (lf 8456777481874462) (lf 48588437) (lf 48588437)) (node (lf 8600133718083732) (lf 7895482428857416) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32303731) (lf 8597099701624840) (lf 32303731) (lf 32303731))) (node (node (lf 109205) (lf 14182432414774) (lf 8600954434801720) (lf 109205)) (node (lf 25684698779) (lf 13219120837672) (lf 25684698779) (lf 25684698779)) (node (lf 32815693) (lf 15972884860936) (lf 32815693) (lf 32815693)) (node (lf 32831091) (lf 8596688190067726) (lf 32831091) (lf 32831091))) (node (node (lf 31050256007) (lf 21216902168) (lf 31050256007) (lf 31050256007)) (node (lf 33849913) (lf 13217525956654) (lf 33849913) (lf 33849913)) (node (lf 60132005) (lf 29975158826) (lf 60132005) (lf 60132005)) (node (lf 222127) (lf 8385584908751908) (lf 222127) (lf 222127))) (node (node (lf 14914706959) (lf 25802342424) (lf 14914706959) (lf 14914706959)) (node (lf 54367883) (lf 7472306008916026) (lf 54367883) (lf 54367883)) (node (lf 16524545476812) (lf 16248990390376) (lf 16524545476812) (lf 16524545476812)) (node (lf 214357) (lf 8175441015762982) (lf 214357) (lf 214357)))) (node (node (node (lf 104075) (lf 30107549720) (lf 15966568216624) (lf 104075)) (node (lf 7664854567) (lf 13215378472990) (lf 7664854567) (lf 7664854567)) (node (lf 114327) (lf 14183625169996) (lf 114327) (lf 114327)) (node (lf 33484564181) (lf 15961199507464) (lf 33484564181) (lf 33484564181))) (node (node (lf 95899) (lf 13769707917376) (lf 16381571008572) (lf 95899)) (node (lf 97855) (lf 14595394670632) (lf 97855) (lf 97855)) (node (lf 6345578553394901072) (lf 16247764342798) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 6849983639568037948) (lf 16236883769358) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 14103629321) (lf 24979722264) (lf 14103629321) (lf 14103629321)) (node (lf 100933) (lf 14179598638126) (lf 100933) (lf 100933)) (node (lf 16270021193) (lf 29976731696) (lf 16270021193) (lf 16270021193)) (node (lf 197927) (lf 8175440747327524) (lf 197927) (lf 197927))) (node (node (lf 32123999911) (lf 27413485592) (lf 32123999911) (lf 32123999911)) (node (lf 106063) (lf 15418160365626) (lf 106063) (lf 106063)) (node (lf 32409245359) (lf 8172550771186696) (lf 32409245359) (lf 32409245359)) (node (lf 197987) (lf 8319477040074790) (lf 197987) (lf 197987)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 199017) (lf 6486041923969066) (lf 4650039322884967428)) (node (lf 32128196263) (lf 27681397784) (lf 32128196263) (lf 32128196263)) (node (lf 6020685853485730830) (lf 17067427819578) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16524813913262) (lf 10188757149704) (lf 16524813913262) (lf 16524813913262))) (node (node (lf 53302923) (lf 33337176088) (lf 6909217270168624) (lf 53302923)) (node (lf 8470154775) (lf 8739489411272734) (lf 8470154775) (lf 8470154775)) (node (lf 111193) (lf 8459669873934412) (lf 111193) (lf 111193)) (node (lf 65399509) (lf 6909211901459464) (lf 65399509) (lf 65399509))) (node (node (lf 49100427) (lf 14594341644352) (lf 32779575356) (lf 49100427)) (node (lf 8740695583) (lf 14595931543592) (lf 8740695583) (lf 8740695583)) (node (lf 34418834648) (lf 14522669618212) (lf 34418834648) (lf 34418834648)) (node (lf 6886012573489609790) (lf 17611278557198) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 14107824677) (lf 28476198936) (lf 14107824677) (lf 14107824677)) (node (lf 28642218693) (lf 14591915501614) (lf 28642218693) (lf 28642218693)) (node (lf 6489413298765219880) (lf 16383601597488) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 199979) (lf 13078728570916) (lf 199979) (lf 199979)))) (node (node (node (lf 9703941) (lf 218023) (lf 8316179042037802) (lf 9703941)) (node (lf 17064489) (lf 33093656) (lf 17064489) (lf 17064489)) (node (lf 29663823) (lf 7473268886903872) (lf 29663823) (lf 29663823)) (node (lf 17343765097) (lf 5992768952880136) (lf 17343765097) (lf 17343765097))) (node (node (lf 14177456166022) (lf 16518888349726) (lf 9023440707180592) (lf 14177456166022)) (node (lf 94777) (lf 15414401744926) (lf 94777) (lf 94777)) (node (lf 47691) (lf 16521161662548) (lf 47691) (lf 47691)) (node (lf 6777925770117435480) (lf 8389841758244872) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 49695) (lf 14595960645708) (lf 8601230118017086) (lf 49695)) (node (lf 25954186935) (lf 30097850408) (lf 25954186935) (lf 25954186935)) (node (lf 124651) (lf 16795915315236) (lf 124651) (lf 124651)) (node (lf 17346912865) (lf 12114513125396) (lf 17346912865) (lf 17346912865))) (node (node (lf 12867109) (lf 23386414104) (lf 12867109) (lf 12867109)) (node (lf 10890808901) (lf 7261199237939254) (lf 10890808901) (lf 10890808901)) (node (lf 17074703682760) (lf 17622164897848) (lf 17074703682760) (lf 17074703682760)) (node (lf 205113) (lf 16377276047396) (lf 205113) (lf 205113)))) (node (node (node (lf 10228231) (lf 212349) (lf 13491855460394) (lf 10228231)) (node (lf 10774259140674578) (lf 6767377853209630) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 109141) (lf 16518476783680) (lf 109141) (lf 109141)) (node (lf 34557255345) (lf 11700585649160) (lf 34557255345) (lf 34557255345))) (node (node (lf 39660179) (lf 14044991363118) (lf 16792278825016) (lf 39660179)) (node (lf 65368759) (lf 23386414120) (lf 65368759) (lf 65368759)) (node (lf 108187) (lf 14522662278152) (lf 108187) (lf 108187)) (node (lf 34559349433) (lf 9018488341415950) (lf 34559349433) (lf 34559349433))) (node (node (lf 10280713976038404) (lf 16522781974624) (lf 9023585662327912) (lf 10280713976038404)) (node (lf 8740698681) (lf 7049679613228078) (lf 8740698681) (lf 8740698681)) (node (lf 30722597) (lf 14523476500522) (lf 30722597) (lf 30722597)) (node (lf 17694254547136) (lf 8174203796737060) (lf 17694254547136) (lf 17694254547136))) (node (node (lf 14911036967) (lf 16517668303896) (lf 14911036967) (lf 14911036967)) (node (lf 15971962424516) (lf 8459666921144374) (lf 15971962424516) (lf 15971962424516)) (node (lf 121453) (lf 34418262076) (lf 121453) (lf 121453)) (node (lf 216393) (lf 12116923801638) (lf 216393) (lf 216393)))) (node (node (node (lf 9808654857) (lf 23396637720) (lf 12255704933424) (lf 9808654857)) (node (lf 48581269) (lf 7894102402167838) (lf 48581269) (lf 48581269)) (node (lf 6165082517612825622) (lf 14595405686856) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 64349875) (lf 12662653087752) (lf 64349875) (lf 64349875))) (node (node (lf 48053911) (lf 16518894641206) (lf 9023991536740408) (lf 48053911)) (node (lf 33737762475) (lf 24997557288) (lf 33737762475) (lf 33737762475)) (node (lf 113365) (lf 15346492262414) (lf 113365) (lf 113365)) (node (lf 33752208570) (lf 8386131711779854) (lf 33752208570) (lf 33752208570))) (node (node (lf 15829951136902) (lf 13765120637976) (lf 15829951136902) (lf 15829951136902)) (node (lf 34544647857) (lf 8739491558756398) (lf 34544647857) (lf 34544647857)) (node (lf 29150759) (lf 16383600024618) (lf 29150759) (lf 29150759)) (node (lf 198933) (lf 6697147352768548) (lf 198933) (lf 198933))) (node (node (lf 25682075307) (lf 15420031537176) (lf 25682075307) (lf 25682075307)) (node (lf 11687544482993220) (lf 7261749530628154) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 17075330639) (lf 16799286225004) (lf 17075330639) (lf 17075330639)) (node (lf 213335) (lf 13491315439654) (lf 213335) (lf 213335))))) (node (node (node (node (lf 83589) (lf 207209) (lf 12117465915434) (lf 83589)) (node (lf 8386960926004390) (lf 17070915889176) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 16385086166158) (lf 7472856570040384) (lf 16385086166158) (lf 16385086166158)) (node (lf 16455422287022) (lf 6203737748031496) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 73231) (lf 51182616) (lf 8176266991667248) (lf 73231)) (node (lf 24878343847) (lf 8458289310373918) (lf 24878343847) (lf 24878343847)) (node (lf 23374361) (lf 8742244364378188) (lf 23374361) (lf 23374361)) (node (lf 33353271) (lf 8598061774306312) (lf 33353271) (lf 33353271))) (node (node (lf 81439) (lf 16518487007296) (lf 16798721298492) (lf 81439)) (node (lf 17062723103) (lf 27412961320) (lf 17062723103) (lf 17062723103)) (node (lf 58983) (lf 14524548673572) (lf 58983) (lf 58983)) (node (lf 17347443313) (lf 8601223675566094) (lf 17347443313) (lf 17347443313))) (node (node (lf 14105727497) (lf 32526360) (lf 14105727497) (lf 14105727497)) (node (lf 7473132551373956) (lf 15416549228590) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 6489413298764681256) (lf 16246163167282) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 211245) (lf 16239836559396) (lf 211245) (lf 211245)))) (node (node (node (lf 18106885) (lf 205173) (lf 13079533877290) (lf 18106885)) (node (lf 29655601) (lf 13215362732062) (lf 29655601) (lf 29655601)) (node (lf 15192072781) (lf 14182014557248) (lf 15192072781) (lf 15192072781)) (node (lf 17343765041) (lf 6696456399899656) (lf 17343765041) (lf 17343765041))) (node (node (lf 7689) (lf 24470383656) (lf 8316180115779634) (lf 7689)) (node (lf 7664849433) (lf 16513913905182) (lf 7664849433) (lf 7664849433)) (node (lf 38427) (lf 16522771751008) (lf 38427) (lf 38427)) (node (lf 6777925769845846072) (lf 9023435338471432) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 25461273) (lf 27431598156) (lf 9023993147353156) (lf 25461273)) (node (lf 25954184863) (lf 33318563880) (lf 25954184863) (lf 25954184863)) (node (lf 124579) (lf 14522670142502) (lf 124579) (lf 124579)) (node (lf 17345864257) (lf 13076581087252) (lf 17345864257) (lf 17345864257))) (node (node (lf 28595749) (lf 14180660309016) (lf 28595749) (lf 28595749)) (node (lf 14116229701) (lf 13218599698486) (lf 14116229701) (lf 14116229701)) (node (lf 28628523) (lf 58499132) (lf 28628523) (lf 28628523)) (node (lf 209815) (lf 9023164218658852) (lf 209815) (lf 209815)))) (node (node (node (lf 43848327) (lf 219517) (lf 16240641876010) (lf 43848327)) (node (lf 63794867) (lf 8737702704864286) (lf 63794867) (lf 63794867)) (node (lf 6128138514200037396) (lf 25802897472) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34557252273) (lf 9018899852973064) (lf 34557252273) (lf 34557252273))) (node (node (lf 76309) (lf 15419380908078) (lf 8316593237949496) (lf 76309)) (node (lf 95803) (lf 13768341875752) (lf 95803) (lf 95803)) (node (lf 8811378329097370) (lf 28355622920) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 9024343486091448) (lf 6204150870201358) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 5298136284355380230) (lf 30115952736) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17071673) (lf 7894104549651502) (lf 17071673) (lf 17071673)) (node (lf 61196997) (lf 15349183967274) (lf 61196997) (lf 61196997)) (node (lf 203659) (lf 6204153822991396) (lf 203659) (lf 203659))) (node (node (lf 14910510631) (lf 13769684058136) (lf 14910510631) (lf 14910510631)) (node (lf 15971962424456) (lf 8742241411588150) (lf 15971962424456) (lf 15971962424456)) (node (lf 29678157) (lf 16385215880254) (lf 29678157) (lf 29678157)) (node (lf 218445) (lf 8315628749348902) (lf 218445) (lf 218445)))) (node (node (node (lf 26879528068) (lf 25812566040) (lf 6908804953305136) (lf 26879528068)) (node (lf 24742807700) (lf 7050089782607902) (lf 24742807700) (lf 24742807700)) (node (lf 126681) (lf 8742243827507272) (lf 126681) (lf 126681)) (node (lf 16808995443) (lf 8316174478635016) (lf 16808995443) (lf 16808995443))) (node (node (lf 14955017) (lf 13426116558906) (lf 16243326221372) (lf 14955017)) (node (lf 17205419660442) (lf 14594320924712) (lf 17205419660442) (lf 17205419660442)) (node (lf 65119) (lf 14524542906382) (lf 65119) (lf 65119)) (node (lf 17346914877) (lf 8316175283941390) (lf 17346914877) (lf 17346914877))) (node (node (lf 5513169417) (lf 15414394371096) (lf 5513169417) (lf 5513169417)) (node (lf 34410429624) (lf 7895341500241966) (lf 34410429624) (lf 34410429624)) (node (lf 61197991) (lf 17622161227818) (lf 61197991) (lf 61197991)) (node (lf 218393) (lf 8315628480913444) (lf 218393) (lf 218393))) (node (node (lf 23802498703) (lf 26876612632) (lf 23802498703) (lf 23802498703)) (node (lf 11688645606021700) (lf 7473130642643002) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 17074789935) (lf 17624993693812) (lf 17074789935) (lf 17074789935)) (node (lf 207763) (lf 16377544472614) (lf 207763) (lf 207763))))) (node (node (node (node (lf 83591) (lf 197999) (lf 8597104265027626) (lf 83591)) (node (lf 8386960790473870) (lf 17072526508056) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 13040393805) (lf 13769697693760) (lf 13040393805) (lf 13040393805)) (node (lf 15195757137) (lf 6696318960945160) (lf 15195757137) (lf 15195757137))) (node (node (lf 10615537167) (lf 13424767036446) (lf 16241447182384) (lf 10615537167)) (node (lf 33200369319) (lf 7895476791712798) (lf 33200369319) (lf 33200369319)) (node (lf 23368217) (lf 8459670142369870) (lf 23368217) (lf 23368217)) (node (lf 64874167) (lf 8387367857063944) (lf 64874167) (lf 64874167))) (node (node (lf 15281266963606) (lf 26222852160) (lf 17623895038012) (lf 15281266963606)) (node (lf 8471207455) (lf 17070110579752) (lf 8471207455) (lf 8471207455)) (node (lf 120549) (lf 15349987703844) (lf 120549) (lf 120549)) (node (lf 17347441249) (lf 11289874155540) (lf 17347441249) (lf 17347441249))) (node (node (lf 5372024291182003210) (lf 13217510218776) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 20746823) (lf 16516061388846) (lf 20746823) (lf 20746823)) (node (lf 33483510501) (lf 29978818616) (lf 33483510501) (lf 33483510501)) (node (lf 216367) (lf 13078733290532) (lf 216367) (lf 216367)))) (node (node (node (lf 51712645) (lf 213369) (lf 16240641865770) (lf 51712645)) (node (lf 50422446) (lf 14589757509662) (lf 50422446) (lf 50422446)) (node (lf 25469513) (lf 8740318608402496) (lf 25469513) (lf 25469513)) (node (lf 15194169905) (lf 8385306272746504) (lf 15194169905) (lf 15194169905))) (node (node (lf 41487) (lf 27700010024) (lf 8316592432643122) (lf 41487)) (node (lf 16257413673) (lf 12530312829992) (lf 16257413673) (lf 16257413673)) (node (lf 113355) (lf 30097864800) (lf 113355) (lf 113355)) (node (lf 34559356601) (lf 6203738553337870) (lf 34559356601) (lf 34559356601))) (node (node (lf 22051) (lf 15420862808142) (lf 16386939738192) (lf 22051)) (node (lf 25684696735) (lf 6767929756511278) (lf 25684696735) (lf 25684696735)) (node (lf 28627557) (lf 28363487270) (lf 28627557) (lf 28627557)) (node (lf 34559353537) (lf 17612083853332) (lf 34559353537) (lf 34559353537))) (node (node (lf 28604977) (lf 17066889341976) (lf 28604977) (lf 28604977)) (node (lf 5911824443228325896) (lf 7473130105772086) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62248651) (lf 31733897276) (lf 62248651) (lf 62248651)) (node (lf 200005) (lf 6204154091426854) (lf 200005) (lf 200005)))) (node (node (node (lf 52240007) (lf 213375) (lf 8389846321647658) (lf 52240007)) (node (lf 32664022707) (lf 6767927609027614) (lf 32664022707) (lf 32664022707)) (node (lf 7755433910044820) (lf 8739769926326344) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 17624595028144) (lf 12112902512648) (lf 17624595028144) (lf 17624595028144))) (node (node (lf 76435) (lf 26218134574) (lf 16242520924216) (lf 76435)) (node (lf 8471209515) (lf 17066889341992) (lf 8471209515) (lf 8471209515)) (node (lf 32817757) (lf 28355633160) (lf 32817757) (lf 32817757)) (node (lf 9024343214502072) (lf 8174475721856014) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 5299825684776764422) (lf 32263436400) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17070641) (lf 12805209617454) (lf 17070641) (lf 17070641)) (node (lf 62245541) (lf 15349989276714) (lf 62245541) (lf 62245541)) (node (lf 215971) (lf 11704343745572) (lf 215971) (lf 215971))) (node (node (lf 8468057615) (lf 15418957791256) (lf 8468057615) (lf 8468057615)) (node (lf 61709003) (lf 17066890948662) (lf 61709003) (lf 61709003)) (node (lf 32408718029) (lf 31730751568) (lf 32408718029) (lf 32408718029)) (node (lf 221519) (lf 8315766188303398) (lf 221519) (lf 221519)))) (node (node (node (lf 73355) (lf 27700010008) (lf 13080339183664) (lf 73355)) (node (lf 32797444244) (lf 7894514719031326) (lf 32797444244) (lf 32797444244)) (node (lf 108183) (lf 26876639304) (lf 108183) (lf 108183)) (node (lf 13096848487663700) (lf 13074970474504) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 81563) (lf 16517681700922) (lf 26327681084) (lf 81563)) (node (lf 16794286651) (lf 25802342440) (lf 16794286651) (lf 16794286651)) (node (lf 114335) (lf 15349981936654) (lf 114335) (lf 114335)) (node (lf 16807934525) (lf 13488094214158) (lf 16807934525) (lf 16807934525))) (node (node (lf 14105727527) (lf 21239446552) (lf 14105727527) (lf 14105727527)) (node (lf 101059) (lf 7895478939196462) (lf 101059) (lf 101059)) (node (lf 60657319) (lf 15349990849584) (lf 60657319) (lf 60657319)) (node (lf 204069) (lf 12666411184164) (lf 204069) (lf 204069))) (node (node (lf 32124526223) (lf 16520084232216) (lf 32124526223) (lf 32124526223)) (node (lf 62233285) (lf 8459667458015290) (lf 62233285) (lf 62233285)) (node (lf 6597710796859939886) (lf 9776435043336) (lf 6597710796859939886) (lf 6597710796859939886)) (node (lf 217441) (lf 8316590822030374) (lf 217441) (lf 217441))))) (node (node (node (node (lf 99979) (lf 209263) (lf 6697697913892906) (lf 99979)) (node (lf 29647407) (lf 32244817944) (lf 29647407) (lf 29647407)) (node (lf 15187877449) (lf 7895343916161088) (lf 15187877449) (lf 15187877449)) (node (lf 15195755057) (lf 8314800089090056) (lf 15195755057) (lf 15195755057))) (node (node (lf 27824823943) (lf 14044987168798) (lf 8389847126954032) (lf 27824823943)) (node (lf 8668436978558102) (lf 7895889108576286) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 65385173) (lf 8459670947676244) (lf 65385173) (lf 65385173)) (node (lf 17345866345) (lf 16373517950984) (lf 17345866345) (lf 17345866345))) (node (node (lf 15897) (lf 26886338632) (lf 8176268870715454) (lf 15897)) (node (lf 17062194735) (lf 28487231528) (lf 17062194735) (lf 17062194735)) (node (lf 120551) (lf 16246159497252) (lf 120551) (lf 120551)) (node (lf 17347428929) (lf 11702191019028) (lf 17347428929) (lf 17347428929))) (node (node (lf 16105367754402) (lf 14591904996376) (lf 16105367754402) (lf 16105367754402)) (node (lf 60661447) (lf 6768205708162102) (lf 60661447) (lf 60661447)) (node (lf 8742248285587656) (lf 16246164740152) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 202035) (lf 13491050154020) (lf 202035) (lf 202035)))) (node (node (node (lf 43330181) (lf 219513) (lf 13079538596906) (lf 43330181)) (node (lf 32262677166) (lf 21238927390) (lf 32262677166) (lf 32262677166)) (node (lf 109267) (lf 8741143242129472) (lf 109267) (lf 109267)) (node (lf 32409246441) (lf 6485625043702792) (lf 32409246441) (lf 32409246441))) (node (node (lf 21258761) (lf 33328787496) (lf 24717064248) (lf 21258761)) (node (lf 10985779033828392) (lf 14179586563112) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 128735) (lf 33319090296) (lf 128735) (lf 128735)) (node (lf 34559355577) (lf 11289074092046) (lf 34559355577) (lf 34559355577))) (node (node (lf 87715) (lf 27700033614) (lf 8390129521055848) (lf 87715)) (node (lf 13219823967390) (lf 8738254608165934) (lf 13219823967390) (lf 13219823967390)) (node (lf 30726757) (lf 16246160021542) (lf 30726757) (lf 30726757)) (node (lf 34559090880) (lf 6485353923890212) (lf 34559090880) (lf 34559090880))) (node (node (lf 6589011495) (lf 13768878748696) (lf 6589011495) (lf 6589011495)) (node (lf 31325523593) (lf 8458429970553910) (lf 31325523593) (lf 31325523593)) (node (lf 62772907) (lf 32807643196) (lf 62772907) (lf 62772907)) (node (lf 209221) (lf 8315216432485414) (lf 209221) (lf 209221)))) (node (node (node (lf 70153) (lf 221567) (lf 8601227433662506) (lf 70153)) (node (lf 64320179) (lf 12528184224798) (lf 64320179) (lf 64320179)) (node (lf 45639) (lf 8458432386473032) (lf 45639) (lf 45639)) (node (lf 30729779) (lf 9019312169836552) (lf 30729779) (lf 30729779))) (node (node (lf 14430743) (lf 14594749278262) (lf 9023166903013432) (lf 14430743)) (node (lf 33738815155) (lf 13768878748712) (lf 33738815155) (lf 33738815155)) (node (lf 59095765) (lf 16247762769928) (lf 59095765) (lf 59095765)) (node (lf 32831035) (lf 9018900658279438) (lf 32831035) (lf 32831035))) (node (node (lf 31052353159) (lf 11978407427096) (lf 31052353159) (lf 31052353159)) (node (lf 33849905) (lf 13217526480942) (lf 33849905) (lf 33849905)) (node (lf 8601235784829092) (lf 15971283161130) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 211217) (lf 8596691142857764) (lf 211217) (lf 211217))) (node (node (lf 5442533085787212814) (lf 25802866712) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 8247326714725514) (lf 7894518477127738) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32274502860) (lf 16386432490600) (lf 32274502860) (lf 32274502860)) (node (lf 217429) (lf 8316178505166886) (lf 217429) (lf 217429)))) (node (node (node (lf 40705675) (lf 30115938328) (lf 16241447172144) (lf 40705675)) (node (lf 8470687271) (lf 13215378997278) (lf 8470687271) (lf 8470687271)) (node (lf 126663) (lf 7895895282591820) (lf 126663) (lf 126663)) (node (lf 65399539) (lf 16236078462984) (lf 65399539) (lf 65399539))) (node (node (lf 41760403) (lf 13770118172736) (lf 17618526308412) (lf 41760403)) (node (lf 8740697655) (lf 15420031537192) (lf 8740697655) (lf 8740697655)) (node (lf 17622443342040) (lf 16385203297294) (lf 17622443342040) (lf 17622443342040)) (node (lf 17347436095) (lf 16374323247118) (lf 17347436095) (lf 17347436095))) (node (node (lf 7663276581) (lf 25786601496) (lf 7663276581) (lf 7663276581)) (node (lf 11428729413) (lf 14179599162414) (lf 11428729413) (lf 11428729413)) (node (lf 16270021161) (lf 15971284734000) (lf 16270021161) (lf 16270021161)) (node (lf 200999) (lf 8316178236731428) (lf 200999) (lf 200999))) (node (node (lf 25681548943) (lf 14596199980056) (lf 25681548943) (lf 25681548943)) (node (lf 14919441935) (lf 8742241948459066) (lf 14919441935) (lf 14919441935)) (node (lf 32409243343) (lf 5780425768183816) (lf 32409243343) (lf 32409243343)) (node (lf 200035) (lf 8389845784776742) (lf 200035) (lf 200035)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2de4d9f36788de36b4eab4199015083cb662ed420b083820a0114ea72d89d3d3a8c20a1764e9f2ab8bb53a6c6ee1cac7ee1ca4e971ba8a8a2258709001c2768ce800672b8aae74e836e73d4e934208f3533cceba3b841a733c81a63a9906133bc6ee1ca4ceb2b48b412fcc0aa0b24b170b082c60098a3e0d24a7f4208ef91d4ce9e3c045832898eaa40244872da8b6e267400f4218f0d001c0061609d120f682768ce8a7e7038ab675080068c78aa21e58cea3b39cd674d8d4629a8a2a33d9c8e1d49d2201686ea09d82c60b2808a02a9bf603a84862fc9d1214c9cc60628cbe0038cee2c58e91121c4f229f9c0e2ad9d42001a31e2a8879633a8ece7359d363518a6a1d4858274485321214cf709d83ca32e829628a8a2e8cc475309d826e09c9c8e73183ca32e829628a8a2e0b184961d44cbb00480160b28a3e0d04bf31699cf51d4c3ca0cf458329fa31e748848e7508ece735827601d82962a88aae74d9d3a35187521609cf5121dcc632f848633b8f362c5d082415458370388962a29cd61a38dea33d905a3a68f4a8a685811d4caae74e8a2a001827613c82c60f29c8e0d89cf5121c18a121450707e85d9140c2760a540070019d42123cab611ec2768ce40077188276001847a8d09d3511ecece73584fe7449cf609a8aca0bd848e37a8dde74e9d462ab86ce3268bb62d58b662dc9d3e723839e11e9bf603a815a3bf8e9a3c385f20cb447b0f98479123cece73582f62b28d4629c8a7e703848e2c5874a33a8cf64158e963be8ece7358d4629c8a7e70382f62b2848e2c5874a33a8cf64178ea23dd8b0e141850213f8cda3b4875e1d49d211d7c6ee0218aba1c8475329f9c0e1d28cea3b39cd60bd8a7266c99aa1ba86fa016875e1d4870a2338fd23ab8fa642c8bf22e79d392fcd02e3fe8c222b28a7209a99b22ab8bba2d58b662dc8a2674f9c8e74b8cba30d815a3818bf21e988053b4ca7e70387c23b49d221ba805a1c24ed33b39cd613f9d1229f99ae1bb80862ae872627288b224f89363b487ee74e4ed33088c4e75186ce3a24ceb2238896748857f1bb80862ae8725123cece7358d4629c84fe744848e7318a7e70382764048e9a409905a33d8cea22388962889d221bb80862ae872a1f09cf61fb9d3a2e983623099c8e74f80f616d83ce30644732dc8345001c00671841a324f88b5001ca7e7038ece735a31e74886ea2a2805a225a34674d8d462b282f68d28cf60018efa3a58f6a403870a2c387c23088b962ef9d39001dcd60bd8aca09a9c0e0a887a20de800611c8c222c390123a68ed28a681a111cdc0e73584721a2857e8a68f520688ea73a98ed98d2c2f62b2826a415905a3a58e9a3be8f4a40482a215f8b0e0de868a30884718d1c2768d0caa28cec0760a5448f09a8a7e7038ece735818a32f84fa1238f363a58f6a415a31e74886ea2a2805a2258cee1c18d3a3518d421d29d367518c9e2d34a7f09d807e29f9d3a2ab82958cdcefe4218f3929fc07e3b39cd609d84c21369cf67319d4237a827232f8a7e0a58a2a28b8aa274d8d4633a90563a58efa3cda336718a33a122859e16a9c8e8cfc0f60d1633b13c84f60b183da744633709c82f613e87a2001848d8ccc2ca00983418cbc8e2151632b24ea32327388b13dcd0663dc4ecf09da31e748a322005804a01f9c0e12d84d27319d4273d82720628cbe22581a63b38e963cd849216785aa1689c8e744a3270f383398c8e31e74882760a584ce12d84d228b8a6a2ab9c0e7319d4273d9d3a062889609c8cbe37a8cf24158e963cd849216785aa1689c8e74483ce0cf631f09d80862ae82958c6cb8604383458c3cb7e0d04bc726f89362804bbf2ef8a2e2f1415b09b80920e682a5055c1560098159628e30e62898aa20d98bd628c86621398a18c5c56e15685724bd631315885764d6630f21c885a21098f53e3cd3e3e3630b0238aca0a9507b595965233996353e3cc4e37699713b7c8d623481f63adc10e2674eb33338a9a3444b532d494625438afe54248cb41e907e3ac8eb63e38ede1dc88ca07863074138f8d8c0c0320048ab21c95d2f8c0839e74f875674b630372387567224b532d4947a2be94752d4cb022c195552d3cb5228a8b4d8bfc2ee0b59c398bec9e62518e6a28162cf279a2cd8bdc1ee08a62c727aa2c58bccb820d062ef2dd8c098bac5e28b9cdca3718a658b8c20201147a32b282a91e5c7a223687952dec6ee2298ab21ca4b772de8b7626762df07c81f60114b1f3f98b1b4248fb5284cb1e2848b198b6d0923f962d71e987cd8b4c9ea1cca2cf1ea88198b2c9e68b1c73220862c31cc89e620662bf27989c227f62bb1ea87f5306cb7e0d24c173068a3e30545d70ce834207e8b822e1899d174c5d626685d18adcac62d88be58acca9a2cf62af081822d8aac9321598d558a9cc3a30ba2158a7e29e53d987e09193b58a7e29e552824250b62a307b822d8a7c25e09492e58a6dc0e0769cd503ec9aa275886224989f903cc0f203e899d) (ReplayFast.packedGroup 6 0x22763f72798a053cbd04e3cb83c58fccc7a41c907641163ef09d84e18fac6fe1da4297138829613963e72a58a658f8c322712429701f82953f0c87284a4f673fd8fc13b2cf663b25c6f7539c420b89c6d3e8d0aa3e85d3b09f9d39145c63e14563df735904122ac87e22a4aeb21f8ae9412d04e41262af27ba2ad145c29a14563db42da3d74138f2d8efcd56423e3be42363d38ec8d558f3c1ae8d263cb27b81ce08182398f1c7aa26763c326d8fb58efd09241b453b0f2853714d890614e4fb736d8d1621e891a3398fb58dee37a35363bb25c897617663b721e8ce62284f3b27b8f393edc8a23ed8fc24248ff641b90ae4278d4e3808c2637c63b32c6906d3c0cd163c0632b21fa3298ebc87a1bf88998eacdb641963a701881198e8c4d6086639f06b80458e6dcd641a4fcb42a8fca233632321fa32127fc9e625089fd3d8cf663d8639706782198e4d0b63ead04e3ea638f24a8afa35644af8b984ad8b6c9de191a2d98e2c64e1b5638707b9d41418c88626744af19985da17784ae41863832b78b458dfc132011505b2798946416637b23187718dcc9ee8dc637727b865e8dd809608d637727b865e7508ea607f80458dcc6568ab59ab21f99a98dbcb968a5636b3498d2229963672a58b45068c87e06863630eaa1018d7c87e22c48ab1c388a98d6ca962ed4ff321f88a9039cff63fc40e303880120394eaf2b48a963ab635733f8d0a299634f12585d18cfcdbe17b8df58cdc5961b7630f12585d98b6cbd23825d4327b865e073822d3d1cf663d15d3f2528b3a36a4f133c48fb53f7c9e62518fdd74ecb720d05cd742a90a5731c49614f59b72778d1e1848e0566bc6e235f86d5419c9de347864238150630cd8a65416c9c628150571cc879d400d0924234fdf2718e722814fbb1dd8f433ed90923e14f3f41d8fb93cec66a073a2ad3c0c9de36d8e263c08e063c5d08e3c4d09242b4f0f8b6908d3c1cff23fd907d3c0ce263b3cdb637d4bc72798bc53aecd0e24f8da13a9c20208b4daf24e89ce22b4aeb272870e22b4ac303d83fa8c34a8f2bb8aea2424a232df8c0d287ca7234f8b0d1e8c27a2bb8dad1caca5628f809e0b240030019c360008ecd122ca962d0429f2a58bb9002c27e8cf40034189d123b49cc63c38ed2731829e7508cbe0019c362a39062744837a09999ae66d87a27238002718827a0f883de1ca9d3e6fd80ea0cb8f124198f3e400848a12484f213d800a7358a260d78ac22b19d3a0b39d3674b80b602c8d723658909000c7a27238ed2731829e7508cbe0019c364189d120de8266142848a3d0903a3c18f162879bf60fb9d3e2d88ace0004a1f03a8092415832d1e8ced2731829e7508cbe0019c364189d120de82660f483ca0f59bf67189d3e14280922b3848a8cd82ad0a7c00670d87a20a78a6a2a48a8629e9d2274e9d36325905a2dc87ee2ee47a31e89d3e0f590591e8ced273190627448f0e0de800670d82661ca9c622868ed27319062744850a2d89c8e0f49bf602482ae3bf90863ce8a22122472b0f283e23a99c8d0a7d0627448ed2731800670d872a0a7850a13d9c6273583ca0f89c8e74f8ac674d8d8274ba34d0a7cac24189d120de8ed2731800670d82661e89d3e0f583e20fb9c8e7189bf616b8aca02480ea74d832e2a68c8a3c490663c0829e0b68eba2d047a32879062744837a3b49cc60019c360998ace71883ca0f79c8e6fd85ae03a832e3c490663cf84891cac72a1e89d393c3c5a273d47a30018f0e70d472b1ca8fde74d87a273d428f099828d8d4cf0237f906640d8be11e8d0627448ed2731800670d82660d69c8e0f483ca6fd9c62024850a0b887a23b9828d3f7d062744837a3b49cc60019c360998c9673d85a20d69c8e0f483ca6fd9c62024850a0ab8f024198f5a3f78481000c2ae000832d8d3c35e74e506373da34e4189c8d8d3c00670d83ce3b3cece72b634b01c80458a6cade8a66343042899d8c9c0f68c948a70a088a58cec01204663332b98c863034fdf1a28fdd8a6c0aa0b45d2f3258a962b78b41703c3de2b78bf166ccad230359ab26f88b1417c1024175063001835a70d505728682ad3f7c2221924ed30019c363b49d3a3c3c37273d4ed33c38fde07e8ed13f7cf0e0019c3617390553b4d9ae66d900a3b44f7b3f78f79417c3d20d04ed30a0905a2dc8ed203d83413b4cf0e73d8b7216d8ed20019c36099837a0f283d60f49c6274f9bf62b380924178bba29a8aaa2a59d2274d805e0b8828e0a98ee729f8ee5417dd3e744800670d8c96326846a74d9d460b8869a37f95f1416c00670d9057723835a73d501712e8219402c7e61fc899d3d4c2e27184f4b37f989d3cdc7e22674f0f0a0800670d9cf60d683727239d3a11cc0f611c4efb1ba88961c14ee30a08a3e29382d200a84b13b6c51e0a082cd229c02600d82d229084b11cacaa60019c36012805e0159d2270386ee22987293b4dcae0019c363b3c36673d4ebb3609cd53abcc7e2d14daf02d82cd2dec082)) (q (ReplayFast.packedGroup 6 0x975cd1e4db65d324689325054adb2b68ad624265cf26988a1249d41e2499941972d42a08f9545968cd1696894bd971d442091955d96ace2e96a65c30d6836680c65bf269887642965bb34790a742989d596dd36608f94b596cd4ce08f938996bc9ee1a165ab269a4d1969dbd637a9bdd227c6fe2274f673d98ecd968c23e966659f08f942590bcdb690b8e053c1cd563c189d5966cd163469375965e5924b9824e50b6593096823e552658f176a2f2174658b50ca58708f954d942c6fe94250bf08f95613d1cf4642f6583246a57f33989b69346437266a43595ee2aa95de39a9004daf1c481b636b6573236a3f595bcb3a165a51e36788fe342879e949e5261e3656b1648d2a94750a74298fe1959cce635565632528b3a1e3655f1658d9d956c01603565570408045954c146209654f040a2f1952ca263da65472df83fa0d065432dc8e9d94fcd2a1649cc61258da613984e201f8aa2140653b3018cb194dcdc218c8e0594cc0f60d0652f301881d94ac09e90a652701b8ced948c6f6267651f39b9d3d946c46a19486d992bc63292b5cc723888de1939cc5945cd1635565132a98b66299650f14d84e233d85d13f6cfda3de8701304c3e23044f7f3df8ef5080c20204d8229920c89a92087dd942c9b28b5a48222663b38ec8d4d3e4cf921f5471b2ac8719941c07a22b65031cc881593fcd22335471f01e871d93ec07a2ac872593dc72e42a413b08e813304c813a01164f3274a2de086637b0328b068de64ef347a46d93ac7aa20964e72ae8ced938c96a0864eb31378eb213b64df3ea8fed936c07a33b64d77358fa236d8bce38088c62034fbb1bf89b23ee889d934e3d222864cf06e88ad932c07a1c864c7226a4c33d98df1928e4a242d64bf03b811992ec7d62568df192dc06e03564b302580d592bcbd238264ab23f8da934bcd2e1278cd5929c95a38048cf03c81191dcc8ce8c1877140fc93640f47b71ed8bf620564a33ea8809927cdb63458e01926c5ce2674f43419a39a8aa477701980d5126c7763d08899071c1c61266497018811a00980d58fec5668fe64931cc8819201c72e201648f2a98bb5922c7ae2676487240881940ec94639a8a0d074c1d240e4b1f2c78899920cf9a3ef647f203a392382647b06e8d1191dc1c20116473345a46f36d8e0591acb9631c6467238a2f5126c49a06664632ac8721917c7aa205645b251a4572718a018f0c9a63918ce62758b1e228637722e875e13b62ff3708e051dac76a3534f8b4018f8a8bf86fa33688b98c4ce468c2cce68aa476b23187698bfcafa3968d5d3e2cf8a4018afa396876a2318d5942ac7a620050931258535421cbd218f8e0d420cd2a3695077028890941cc7163fc50532a98aaa366904f23f878d40fc9be8fd503b07180453edce2a3ed502f073a375232c92e23245d709f85d5145cd1e145502738aa3c12c5c27e2c54ff715ba31132ec2ea8bf49fb0bea309124c27e32e427309c84910a9c26a0a942af09a82ad0a8c26a0a8432f09b832d1c0c6ea1c047071ba87051c2c6ea1c248072768805228c87a228489b21e8899275c9d627e4e072778e05382c9de3824e032778e01384c9de384480f276880d200c9da200480b27688093b1cff63b14fd74218fd53dbd0863db4eeb4218ee9408d0864094f9b4138f993c8d04e3c84ec34138ec13f4d0763f4500741d9071330d092330496342489613e5d0923e54f5742a8f553cad0aa3ca4f5f3d7903d3ffcf5e4084f7f3d78f7d3d3d03a3d34ed740e8ed5289d0822894ffb420902d330d0523304a273fe8a253f6d0062894fd73ff8a25258cfda25848cf3f588cd3f4cfd22334fcf3f388cd0aac26a0aa48ab24e89ca22a4e0f2778e0d8aacd1a8aa4ea727b8ea536bc87e36b4e970168e958a6c27a8a6505f09f905d2fcc27a2fc4ac309f8ac18bdc9ee8bd62f309fa2f1306c27e306471b1bb87191c9c6ee1c94cd72218cd5066c88a06642cf09e82cd0b4c27a0b4433b09f8339282c9e62824a032798a010b2c27a0b242c709e82c50b0c27a0b048bb21f88b922bc87e22b48b721f88b51efc6f61ef471f1bb871d1c8c6ee1c8481b27a8819283c9e6283434b09f83490cfc27e0cf434709f83450d0c27e0d0481f27a881d205c9ea205482327a8821209c9ea2095c370019c3512cc28212c423727b823508ac9ee08a422f27b822d914c94290563cb19aa3c911cc27e11c5c0f09e9c0d8c6c27e8c6644f250a2bd912c9c627f4a0727989462816447271a4432798942280643f02580d2005814d90ec06e034423b27b82398a8c9ee8a848b324f89ce21f81ba22c643725c821922ccd0e22c6433081866e08cc9ee08c642f8e68d5590ac06203464272a68d122908b41908c2fa7a0641f1df8909905c9e6905641b4278f9f3fd8f9d3d9cf6642764172708a01904c5623468d55903d08e37d640b27087f5901cb063564f8b41d8f89429d0aa27790a6381640337089de18a8d1e38163ff158a3fb3468d59227c87a) (ReplayFast.packedGroup 6 0x6605a6369883b60e799d9698d9d20ea9a619c8c8f623ea721a09c0aa0b0682313486e5a00e8229e2e78aa00682327ba7aa530a81f19197c9a01e80669999960b79a19a01e8060b582ea6616807662830268267ab27b96be9eaa7f2a01681ba02972da05d4a6a04cbce524680f524824e5bb56f327a89ee52681265bc680b3888e1e5c5680759b948e184948559bc61e190966da00c9eea0096ae1879489a00c9ee181860a529675f27ba5ea529a75e5a162b71ffa2b59ffce5638997219fec9e69fe972239197359fece229fdce1a5c667f3260897e8c367ef5ac8e225af67eb68a9aea0b59a719f9e7e60c8830a68e67e766e830e66167e32b7a7b19f7e6ea9f9a7e26b882da0c2a7dd9f9e6ea6869a220b98316682a5a666167e30b582fe0c09a6a96999999f7e6ea699a5a666567d79f59a5966fd9be66867db02782c96d0db426cb67d768a8de269067d30b182c22b7809e66e67cf02782c166fd9be37899c5969c09e6f3cade0b25b7f6f39b7e6e38dda6db5b436d08de26d35bcf9698de23779bcd9f2e7ca9f39a0a0c19a799f3c2ee0b59a399f2da1a6c082e26995b2316a9b21561d586388a7c73869645561d65e38b964955fcbd22f3957d514d5862f7962918ec9ee18ea7c6514864255b463b27b9482564863a56d67c7191863e51567579d5a7c6191862e57367c727b948218c94599c7d64638896613f3c9ee162a71e3f3945618d95b59f0cee69da67bf279964e38996499eec9ee9ee94ab187861218294a99eec9ee9ee974a18194bd9eec9ee17f860e53667b7260897e23d88fa27b85da15086819ecc2ca00c8a6556ec9ee56e89ee9ec945e18d95f19ecc9ee181860a52067af190862a53067ab27b968a52386365af67a7023a7459e8c6265f2679f3698e819e6c62e18c94fd9e5cae60b2679319f867a0f685419e3ce6638e8e5265b678b27b861a185860253667872798e329e0ce62392996d9dfc9e63a1677b27a89ee90f677727a89ee05558bb218883621698b99dccc3e9dbcac62c4676b02483b69d1671327ba7121a0676720b90a59d8c6a66b8675f18996ad3f3c9ee18a86265204cc33308fcd9d6c636515671f27b945a9c795cd9d5c9ee9d4d572564863651455bb56e945a9d3c61e573674b2b489ea2d98c7e3024e8b3a29a599d1cace0a967139c4867d9cbc9ea27ba72d97ac9ee97a674327a89ee52281265a5673f03b814d9cec0922b282a59cdce2e657673327a8b7e2b98c1d9cbd4a69cac1265bf672727a8b7e2b48c1d9c8c58a151671f19095959c6c84a21d96299c4c98225fa7119c5cdaa3688b228d5671312585e19c3c2a69c2cb129c1cffe3c26703025814d9bfe6fa51c825a4ae66fb093823e4c466f713082199bcc5aa96c66ef2b98bf19bae6ea6ce9ae20c19a219bae6ea6c0830e68666eb0bf831a68e40df25280dd9b9c1020fd83419b8cb7241766df10183419b6cbde38266d7493924a01166d33458e2a38066cf2ff873e2056473386a4719b2c7862a7806e1c96483245a4819b1ca962a98d9992bcdc292b66c3073865e08d64df2118bce22f8e0223088c6275a4de20048bf42d90ba3ea80e620088be27565c797199619afc24e4b051774a4929647191764678afe158829a7ee66bb0f583419ade6b27be9e8e0bc9c399ace6b20b6830a71966b373682de7ee66af45da6ab09690c999fd04a3fb5c5371483060bb831e7055c5399f83120b89c5199fe67e70766a79a9a06a7c6834e83e66a79a983520d99eb19a9deda0d6a0219a8cb7e94c669f13b819212c669b82d835a7d766970b882ee7b2669331f84897b3e0167b3835a83b668f9a3a6927cd836e7c366930d9836a877668f7b3a1120dca0ed9a2caae14066879a185ae168a0699a1e1da16aa0819a0c3fa0b165b396ca62f096a62d99fc2fa79e65d72b58d35966e59a975667b21888764fb62ff345a2fd99dc9aa275667326a885e275666f04f8136011666b273a601999c95a200654f08d899624088258dfe54e17641b707fa6528a881ee08c81b6072a37d998c97225d85dd997c74220647bb1ee80452bac93a2ba650701ca505996dc7a0759e35995c43a0caa0118b8c1fe08d8232072a2e1994c9ce8a881fe07b88e2072823222b80ee01e8045993cdbe37d664b03b8151991c1ee2748219990c6561b8663f26487f598ec65608185d998dc20608c663323889021e6662f09392c596acd1696a41ff07f81c208b662b3889449989c65608c662307b8219987c7a6202661b38b92ed91dc1ca91d6617246892a4f249db2708a091dcc9da1cb8771984cdbe2e58df9983c14608c660b535823e4e5660707c8219980c1fa086648326c86fe92065ff346a58197ecba237e65f797d981238b97f597dce1a39197f9977e5de5fe65f30d3836a0d9a06d97bc35a0d7a0fd97ae5ea97b864618c94a997bd48618d966997ae5e618a864252265e718e862218f94d9978d43608f9551977c62655465d3248a5d1968cd1a96865db0208ced))) (q (q (ReplayFast.packedGroup 6 0x18e89820dc99d26e69b7e17c8de29f59a0213185da9d059d39e799ce33da6a267483b267f679f0ee83ae9a89a4a33d9a856e6c9eea0c94a25cea7f218d96a9694c97e18e99be26088f62359b566e69ba2378837203da6a29dd9a2e0ce9b9e67b8cf61769a7613184b60ed8da2a0d463b66f898225f896608680f60ce85da130863a6d59b9a0dc9a2d18ed9be9698966260821a25f80f60ce85da13084ca9fca7769a886d29e79a529f486399e7c9e627b99fa6f183ba08894964afc25a4af5a530dc99ce6929a520ee8deaa11679327ba75e979a5ea52f677f13085d9969d9be260897e25980f674e833a176a5a69df821a12e84ca9e765a7094898227989ee259821a1329b7e9ea585b2f798596d0c9ea3218c15688c33a0cf8016a2d59bf1ae99be1b3846d66fda2233da5a69f5827e09480f68c983429e4872a193852266f9b420c281de4bf65a7688a73233d827e09480f68c9a7921938522a0095ee9699a49a22c9ea27b81229edc12a54d66cb2799b4f5619665688c27e8c985b69dd9a221b3a7b66d35a2303d834228b827e8c985b674e897a23d8966235a88a9ed86c60a58daa343a3461378072688a6caa295a2323c88fa68867b727b8682163a7b5a22e88a1b1846da22c96603d83422938a2e09fa32616d88d60a58d129418502a225a2302e9a21a26d95a65ca88f3889975a22c27e03da3260d085b628b8a4e137a47a138639f6f59b8e0dc9a59688c27e03d80720d08a528e75a0b17786bb03d9d39094c2521aea762688868a11b9a0aa2ca88da17ccd62996843a109aa60d79b6da10c35a0dc9ac927ec26a27e501740585d966ed9a268a82de69c4ee73b9828d094c2526889a3a66e5a0b260897e6825a7b260897e12d9a0968ec98225f896608684ba682c5da0f385e166ec2521a2846d662c5f658159876629a0a68e82fa661598b69e998a0b899b969ec2de0c49a799bcc4961a042530949a221a2898225990169bc67bfa10a85d9e4c2c69e1ca3e0d066f3260897e27b85da1788522a265a8b6be83666d746bf6c59a5a0d99b8d094c6be6a282522608966363a7ca6f0c4ce086425327989ee09494720909311094c9ee094825e4ae5b4f2798e816a2c68a2798e821af59c76a29b160b582ea0bb9a5a671a89e6f05b2709f83462948045688c9ee1a2a8aa19e9a2216389e63a09b256cec34e68a5b2727b868aa2a867a688858e146867e27986be0f3a7866c99b8e9bc9add1afc6be1ab86b26c546bf6ba86be6e346bb1ae86b21a99b4d1aedb2e1ae9b8d688da229d85a6b6db9aea0da9a29688da2227b868aa2a867e0f39a6a6cea77e9ef9bdd9dfcc9e9df5b3b69a868aa205a6b27b868aa2aa79219f83ce6889b3a69aa88a9ef9b8e6b7835a69668b31328982259821969ac8f6a2a89ee1a2867e0f688f20fa8af29e482826889a6aa2a89ee1a2867e0f3897a25f83ea2e289e6259a7be6f78e828d5803e00886eea29c7f60465bdf6e39ade0d89bd569ac68a23d88d669a5b3b1a288f6235807614084c62ab9a6b369a88e9ef9bc26df9b4e6f78d465975a2327b868aa2a867e23d88d69d8a7920f69a6a68884c6369a8a569ae8aa1a2a7629e4898223d896623584820868c9e1328da2a295a236889a6a68e82da69e5a6b0bd830e6825a2369a9b3a0b89a21a2ae8aaa2ca8c7a319b9a11c9aae0d69a2ea32c0769a268c70d883726ab9a2ea30c0f6a2fc346a2ec076a2dca2e14068b31a5a8aba2a9b55a2bc0f60ce68a71a289e627ba7863a0a8a66d368ab279a8aaa2b82521879435a2bc9ee4b1860a4bb68ab27989ee0978242533860a55468a715ba29da28cade0b1427332f82719efe7be38f8e56599689f2a8a7e5a26c3f21a0679f23d89e6235a79d9f9c06a140679323d88fa27ba791666e7e66669a21a25cffa403599b66683126ce689328f8bb9a23c8f627988d63a08e863278da5a22c9e6a21cc9a3a168833258481a1fd97a38f995da1ec9e627b9b8e6b785a696c6843a1099ba0c09a39a10c306a1068772b79ae33248489665dae2a1d9a1a0c29995a1dc3160bf99856b8dae26888302666687315d85629afe6be96d686f1e180e1a1ae5f6602686719686d5a18ca460ae8045a17da1a66583126c0685b02780d1a15c8f22358ade1e48b499d8e8561aba761a15daea1ad9b2da0fc09e02584219e1c9e69e1a83e3958e2665a67bb27ba7baa15a7ae9e8e7a253f68579ee89ee52b97625cfc6365cf5a67a159ae268682da6996857a159a0a0bf9a69a15c2e60b59a21a14cadea13c09e0b3684b38d9729a11c9e627b971e52882464d368430c799859f4db2e68a82da0c3830a9f49a71a0fc9e6a0fa78665f8e3e659683f279989e6208e2e625680327a96ba6278bde61767ab620824e53e679b2f396f99e2c9ee9e2a8029e6a7a9a0ecae60b16837279973a5c78e2e5cc683327b973a52886425a0682f9658dfe9788e5a971682b37fa72d969db4a0c3830a6efa5a6670598367899ce0c3830a67da5a6) (ReplayFast.packedGroup 6 0x9489e627b872a5a5d4ee09692c91cac3a218e83ce0f982520eb89ea27981261ca4e8b18e83a20f983ce0eb816e68d9aba0d69b5d18ec2523a289ea27989ee18e94e61cac24e614463b18e83a21ca83d267b83d66e787fe6e44e8b64c863a0e8846a660999a6cc96963a29a760f287295a5d6961ca83d66e7599b27989ee16586d26e8a59638b8e2a55159830e8863a6d5872a0f483ca67b9a76a3199823a29a3a6cc598327a89e6049824e589472b6d5898225f872964cc9e627b999a27989ee093a5e13a2c2f60b682f26e59a2ea2799a50ebc3ae676472b177a8c518ec25218e872a279988627b824e53f472b18e82521ca89ee4b289e609694ed1cac63a17e83a209489e618d872a9fc97be09193791cac64217e89ea260897e279a7ba5d3975217783d2049884a67c463b18e83a21ca8e8a670824e64c85fa9c899ce0969981673c9e627b862a96c598327b92c164cc46a27b83e20f783ca6b499da08899322f39981670c72a09389ee6644e8b1ca89ee3a2999209387293a2c3a2260897e17e85de0f283d69fc872a11a824e3a2577b0bc82da0bd99c2692a89e6ef4e8b3a296f327a89ee5bc4e8b27b8e8a56ec25a4b04e8b27b8e8a66055a327b99813a2ce362f39bda6a186d213f9b491cac3a211a863a17e89ea260897e27989ee1caa7f217783d60f483ca3a295a2551952e52d8bce6a184fe6d285961b4954a38a9bd9568c9ea27986425e3977a2f3812667f4e8b27989ee978472b17e89ea27989ee1ca955297799365e681269c883de0f299d91cac46a17e89ea27989ee1ca94ce551952e18a8bce52da7220f883ca6b4472b11a85fa27a89e618d86425fb97e25d08bce049a7220f883de67f463b17e83a227a898225f89e60c985de18e872a1698e8a56e97fa5f88642049974256883ad66fce366ed55bb260897e17e8326177872a169824e3a255a30f7a7213a2c9e627b94ce09692c51cac3a218e898225f85fa0c985de27989ee5688fce3a2a5b26dd85ae0f89b1a12d8729568d5a267a9b2e56e822227b89e6666d552664c25a4bb55bb56899ea0e8863a11a898225f85fa0c985de27989ee56e83e26dd822264c8bce661d546660c25a4b8593327a89e627b952e5bcc25a4b5569727a89ee51d946b2f3946956ec5fa27ba72269c84fe56ea75a56555a30e8863a11a85fa27a83ee0f79b769c89a723a29b2e13f95ba56a95b62f395a156ec2f20b682f66689a2aa279b653a2c3a218e846a260897e17e832617789e627b85961b4a82ea1e463b0e8898225f85fa0c985de09488f623ea7ba56e863a151854a16384b63a2842e5a5a77a66e56970d68362690a8829de99853a2c98225f85fa0c985de279872a0d683621699a425f297be5f08c8638b8e891cada7268aa8420b8a74a6d9463b09483a2260897e17e832617789ea27b83e20f783ae18e85a66dd872a18d94e61ff9b5d1cac9ea27b94fe049986118ec9ee08894c10ebd9ea0d68362673a8ca67e43a318e898225f83ae17e85de9e2949e162a7229dd827a23d88fa14f849e9d596f266083a26a79a120c2a8420c399926b0872a2a5a7e10e8c98225f85fa177a7560e89b9a5a5809e0b28ade64c85a69d059336cb9b660c39a295a5d99a5a5835a668830a6cb569727a9a2a69283621699a425ab96963258bce5a856f318e898225f83ae17e85de9e2949e16288f623e853e259a6f5527c9ee97aa75e9e4a5e618b974918ec3ae18e949e9dd99d9527c63a52799be5bca77668099f227d99d26d099fe64c99e3325847564cda0267889ea23d89e623599f636a8d4a5c6996a2f79931674d9ea0d899f9527c63a52799bf9dd99ed18ec3ae260897e18e949e177a8c66d5549f0eb86c69c4463b04783ae23c88f6235949e18e99be67483aa6989a9e6b79a526b2a8ca6849a8236aa6c63258ade2ed8bbe2d1872a1fb87916a0c25227989ee74b9ac22b18c36352830e29e8b0e4068f4e696e5921615a530eb99d20ea9aa66949add66fd49e18e83ae6d0a8426f799be6a99aca694cde2a2259bf0e69a520d89a7266f9a29694db426a099be690463b0eb96f26ab863a27a8c8e30556f30eb86ce9c4549f0eb9b9a694949e69687fe9cb8bce5bc8c9a6ec9aba0d89b5d696c9ea27989eea03549f0eb949e6e39ade6f7835aa329a59527d49e6f189e65c7a84a5ce5bc7279a80a5c88e4e5cb549f0eb9b9a25f897a23d89e6235949e3688daa2c88a9a33f8c96a108b8a9cb91a69f58e2209d919e29951a746991aa299549f27a89e627ba72e5278e2e52596f704996ed527c9ea27b96f6049949d6e6c9ea23d88d63059b423238c8a6f78daa9fea835694c3ae674dad26dd835a0d89a4aa329bc566fc9ea2b982ca3078012a2d463b0ea9b9d0ebc6ba96999be23d88d618e9a529dd99d267a9b8e0eb9b9a9fe859636aa726a0a9b750ebc3ba0eb9b769cc9a71674e776694863a96999be67499fa6f583ba0eb9bc69cc9a816f5dbd66e6a3369fe59d39dd99be694897e)) (q (ReplayFast.packedGroup 6 0x5e8a5ee03e8cda8ca907d984d38e9009441977c1ee977a2a197bc0fa97acce6979c25a50f65df08c80ee06357a306e907f096941903ee386977943e5e8a2aa41f80e603e65df248974a3f9886266165ab36d90a5258c09e03647c74008b1a26e891a339889a1f189612c7c8521bf8b1e27564bb273a35f92ea35d1f1c7c637c64bb24ea375661d0023e589ba2e8a4b95d2c86299d54bf09d84dd423d08e66145b30ca85b1423c24e9724d534238d51183c60e181974952ad4aa52f94d9969c94241563f38fc8d59964c19e06ea58257065771999091958cd4e937d08e37c60277b79b9a80964d782fa22a0d69f6585bd4fa08f93b9859ddfa761835a76c603780da08685b85aa8776037859a06e168a035859c5ae169a165933e04e351a0bd845c6f22208909843d37a08f94c1837c48a2a5a891797c3ce0f285451abca2e28f8b491a8c6ae1a88696792e0f2841889679146af79786ae8459e4a225a10d797de5e874889687960db877a1d21f2a1d51ade0ea83787ca838469f83686a61a786b683b60db933a0da1aba175933c6a21a5a0d552fc60652f64c31e787922a78ced920c09691ac0620366173829a17216aa211902c1f20a084b2296a2dd357c24a098953d258c87a26c8961354cd522308d5d8fecc0694063d32f3a393383a3929875a432469a4144bc4ee1378cce12c512b44a912e01163c319ba2ad6a1d0023e58ce66a163bf27381fa8c9c1ba0866267301a2c5895c9ba1bf9aed7ffc3320465e1709292e9731c8da2805c6f07386728a85c6726c889d063c1ca0638045714cafe2be930152fc5fe18294bd6f7c24a09892dd6f6c27a9ec5bd738da4dd6f1c92296a5bbf26ea6116edce1e9354fbb2458fb9414ca964145ba309ea8616e7c6129eb566f191966d421cd1e4215b9b0d3a5ed249e5d22495b9724ca3f9673c9a667359a736d99a56e4cad29a45b672b9a6816d2cb7e9ae5b4324ca6156cec58a7315b3309fa3256cbc9de40959b724d99b56c8cbce9998e096c6cd1638147bb208881e1d087b96bbcce68f488996b7cd168ef8ecd6b4c4ee1378cce3445acb08182296b0c6ee273a4cd6abcdc29375aa717ba6116a7c4163035a93827a12e0d4a20569dc90636952af69d925e2e792ad6a2cafe8a05a8726ea4b969dcba22e69255490c46283f523742b900237c4fb71bb8a5a28d8fde69d9a863f79a4a2918a369118b3e47892364979a9e6a48fb548de4466a2823e44551e31bb86f69024fb739086ee69e8022010803e00c89e22719aa69b5923626d891a2bea2564908d163ed8d4e067906a9809cd6478863691c5aa71bb86f61fd5a9f1bb86f690292596a2cfde6a2823e4435a8b6a29a931bb9a7a339823e43d5a8b3f78a362918b3e6a18b96692a2822be916b2bf91696a1c23e441517b2c191796a0c65a10a5a7b24d89be3fc5a776998d1169ac6ee699c93626fa4cd698c3ea1b759fb67e9c6e0be83127a55a53373899d692ca362948bb5690cce66715a3b898a12a30ca26568dc24e08f90fd68bcbce0499e1567edd4e7ff82de7d64cbb71499fa32e9e8e0c09c6568ad0ee096926d686c5c22675a13216a481682ce8a1b85a0307b899d67fcf9a3fb52b367f8e6238f92b167fd22638b923167edc5272c9eda0b79f9967dc6ee1bca56167cca6667c8e4e38d92b5674d9d243f59f329992a6387929d67bc6521b859db3968e2a4a959d308f9149490d26249086fe4a259cf24489d5671c9b693088a1670c86691a59bf714a6b266f9efa0c59c3966fe6b27b659b726f88ad669ce2666d599b11899972e68c71660c9228f055a30408b7e9b7558724ca5768fe549f1c987f5405ce8a1b549670e882525de8fce3a289661b54fcf3f390166a9836668450170d49b393f3daea686835a6a44e8b03d9d3a1948471259d49e09483a216589661af89e6561a6ca5988e46593496752782520e8898225f89661b28e8a4058fcd527c2520e895a2699a8069f2858a66086ca260897e5de8e8a9dea74a10a9a0a52759830e895a2699a7caa0199c65de872a27d8a960188252165898225f88f627989ee25980e2034a596978802600b803238a811a9728baa086a3a22c984baa1755a309483a25de95a2162a7de665a6ea196a77a9d2a7f211c8425568c3a25de825294aa7be6658ade16582ce56899330048026046577b69a977a0d983726c2577b686836e69055a32a587eea15425309495a13a6c07a2aa8e995bcd83e5a5c85a60855a327989ee5a5824e08f93ad3a2da2e6d583666bb472b6a29a3518ecc022fe8a650ebd5ea5778ce657b43a33a283a218e83ea64c83ae6dd872a56883ea0f39ad209489ee1b19a7a12d9b2253055a30f683ea6a1825227a89e627b9b4a5de945e51c846a1b3a71a66f95a11cac3a218e83da0fa83ae6a189e61ca86c66d2977a9be43af5bc824e0e8863a0f383e65bc998204983ad660c9ea279823e50056f366083a211a99325bc89ea27989ee5518bce54b56f35688bce5bc5983) (ReplayFast.packedGroup 6 0x34e811a004807601884ea12c8a322908b420b3a6126a286d23398cba08f930d6a2da8a8d7594f02580d148dc7c204647c736d9235079c1ea271a6023549e72153821a079858a9d6994e1f15e7310f81ea64fc9c608681f61f0993e13b594f339823e506443f07a89c69808d529d687c234e8cda9e2821a079843e16284d2909994e2e599be98486d279c661327fa28608f9c5179cc9c608681f69809e718d7e1aa8d7a69224689324c361ab3468d1656d5e730d1846280959bf28b8a4e344594f15387c766f89e299a9636355906e1f197865068f4265359bf24689325065637346a61510fc1ea2718d3a35487c29d6a78a10fa4261239ad258d8a2e2e599be1b389fe872a28679c81da71459bf271a6020028b9608681f61f0a1aa66f635f36f8db657361ab0468062331a1aa2bf9f560c29d4986ad3224be9c1317c863687759bf861a04e0d69efd58dcd3a271a6029d6a42608681f607987c29e2a35e27887c20468ba201894729c8963615d86364e3547386d9efe0c49cdd331c1da0779c111adc1da79a45438678222777443f2718d3a08681f21f0a75a9e2a6021b585422e5a4261238d3a6b484de28a8a2e28c84b2196833e303a6fa10f8afe7d582fe84e443f809843e9e79571150cd3a1b585fa271821a07d81f2265898e07987c2936a75a9e2a602278a66a909a35e66f82761318ab601d8d122908a4e2968cc68b785429c8857691c947250645438d7a66a1b589e2150823e506936a51ca611150c27627987c219681d230385422fc80b6027890a209894262880061ad831e86a59bf6b484de28c84b214ca3a666f563799a89ba9c8a47242b90021f1a72e15d96359c8d44215d96599bee0ea86d8c3e87041eb1a2821e07a8b96354a75a1f0a7229d7a7d29be8bbe8a566fb9f4a75e1b48bbe85284669be67d3339a7bb08f94159dee662980675f34ea78a909a7ba9dea2859c8c68a08781ea2e58d529d687c29d7a7222efa1ca79ca2960768ce650567232e587c234e8cda9e2a1ca79c86de07685fa21999869c894359f2c32a0dd67bf018a405936cab2936678b9e2a62d9eecd3a39e4d532f18d519ecc23e4e6666b36f8db6601635f08f9315354c9ce980868a08781ea2e5a75e1f089ba9d6a35e2ef854e34ea6fa3548afe336a2868ca8b4d8d7c7c2273a35e336a75e1a2821e07a8b9626ea66a1b785fa96ca5e236f923748da4719ebc8d62674d53087a5b29be8dbe2bf8d5237c679f17ca5f27c767932a98aaa22e678b28c8a4e2ec5e5b79681d6737677b2bfa6f99ddc5f24e2675f34e8e7a9d6c68a0878c2203ec0fa9d2ce7697bc9c628240fb03e81ea97ba74a09692e99d5cb720cf674b096819e218998206e92d997be5ee55367332c188c997bd2de06781ba54f9552345a5ee96041eb09381e99b5c82e99d41eb07a80fa94d819e26e823e50da3aa42b8b1a06ea5d28ed941507ac24e07a66939378d55901c0f604641eb03e823e4d9943606781ea4e281fa19381ba1259416176943236ca37507ac9e207a86363709b1a42b81ba50587c650c63772e89a4151cc7c642b40fb8dd80fa901954e4b7955226e947299a953e339a2aa541d06e40097a151cd54e533955290090b24019b968aa8cda339947254f8b068ca9505901c0fa8dda40608f943650ca3aa42b900226ea66a5e8941598bcaa63446407901a53708f943192ee07a80c83667b0640708f938a50d89ba8ea90ae400a6f5535c74220940fb8dd80fa90194b6535864e125a3ba98054d7553858a4b789321f0a53617e955234594d642c900692e8d5697bc57651c64bb3368ce692e953d94dc58a5548d1653389ba9bd908a735a5369b59495904c9ce26764078dd823e4d994321f0a5ee4e2943636f89ba18da47242b90029a4637798ba732093892209692ce26a885227592ea34692ce3fa900690187c29048cda33992da273a375901c54e901674327388b99cce62e093825a24889aa21889d64ba8fea401a732904e4124ae67333368ce68ca92d99cbe6f64e167272658219901e4064ae672342ba4719c6c7362bc671317ea47198be62e03e66f736fa6918cbc8de8cb41c707c81c598be62e41f59c707699c59bae4ce82a54d76c6a47237094d59b7c25a4b6662f218a62d9b5c46a1b5662f1f0a5ee162892226a89d63f89cd6093a6ca345a62e370a5366c685fa1b5846a4af66cb09399919aec6368bf669317ca5f997bc58a193a5eb12585d2137a25703d993f01d81195e8cce697b55bb11a86e141fc24e56e489f2e887d503ed08e03e987a09693b103ee38603e907e50a978e634893215997a2067a3865e3928e4a481ba06c993e26c889e3ec9cd69778656658a4025fb57a38e1978e34681ee657a25664f89ce086507f41fa5ea5e8661734597a541fe5ea07b821a273907d97ac92226aa61697a8b1d985c25a4f440fb03e942a985993e9a0c1ba273a621987e4be8bd66178e1978e26c995e339a2aa41b9002657996297bcdb62e88df103ee5ee)))) (q (q (q (ReplayFast.packedGroup 6 0x15c856e4c1687b869876286f68632388549a17c8765c16523220a521a15c84a606622b88aa0760d5a1053b3c9ae3b354bf0aca5753ddc28252f4ed73b58f75a12c88a22184b134bcdbe2e68d2d8d2c3328d268471ea881d8f1c9ea8f16843864a1ca0d8a0598fec7aa8fe683727a87aa9b3a2ba2eb8baa418652f1eaa52da0cc3ca174682f0388b4e32e682b1f98815a03c2b610a680b2c48702a01cf6e4045ddb1189dd9a00c1d215141c706b81c59fecce635367f31eaa5019f8c9ea9b39063299a2e641867df10e832a0f067d72c987959e7cafe9e767d374d9f460b79ff18ece3b222863ff2bfa3fd9eccaaa33b679f1159dd9156c55a15c93659e4cf5e3c2674f181a74d9e2d02240c675f3ba828d183c61e183675b181861e5f667330baa7a59cbd2f204b93099c8c28209f85d19a4c0aa0b365630cc842d5f9cdb6345a5615f5caea13588a95afc62e5af57cf28f8bb5211c84621a883a5f948475f388465f55aef4018d4d3c4e4723c4a50537eca562ed4d2f17c8df9340cd0234b4f073458db66bb8f061f2a6919becc922bc66f70258045959c91a959476b33987699bcc3aa0cb669f1d0a2cd8b0c96e8b0666b01d80f6a2d8341985c1265be6613271a60197ec0aa05264f720aa4f5941c9b69856463239899d8cfc9b68cf561791898aa2c19615918cafe2be95f5731c9c2731a45d1c5c71669e4b8b2998baa1eb83362e263eb26b8f072488f05665c84e21c93c54f4d3d22109405117c45e665476b2158769570cafa570573f190973d1dac9b21bf8afa1da47cf3ec8fbe7358f9a1f38e051dac92a1da637b26e85f697e40fb03ea37a9186307215a3e91dac89a3ef8b1a8c1906e1da637b092a3791efcb861ef62d720da2d58dee44608f93ba26e939e24a885a94193aa1bf8ce62268fbe2c6a30641ba37a4bf65071f0a5051f5d09e3e787d5967c9421cc8791964c8ee23980b9941c1ba4d8c9c624da5064d865271cc8942949a5a594dcaaa2a5878d943cc0632a64e70d39f293adceb617564d3346855a355646308f80fa4eb821e6f7642726ea6f58edc4ee2a99ad18eac5e29bc85dd8d7c7462bc624b07d899d868ca362918b41866df5686d82da7fe4d372918a5a34da115694ca5a29486f66944b3f28d8a462cf4fbb032885a2c18fb9857ca3a2928b4179cc91a9345e1f03b8b796c6cfb23ef9cd63e69b1a1f3c95a1f34b7b0258149079c0ca4c340fb07989c691080fa2de81e608f94227878c221f08d3a4f68afa1bf871e4c78b4e03880ca7494087021a4e5796c19e9805e1f08f89c610f943d786ca2e28f8b41776cb9e31e5c139809a8b01ca40566ae69e138593f03b8149633ca2e28c8dcd5e2c9ce22ea32a9e4a4c958fcc2239e4b7b2de81e52a3c2c20b180b22a355a708f931d4e1e22a85283667d9536324d99aa91899b5409e19a0889dd92dec1ba2de4d5b084899d2dec93627989ce21f87c2086a50626688cd1f7cab293247db0d99f691f4e24a0889e191c1cb720d146271f4894e1f7454315086361899799150d7fa1909741119ccc679641e794d80fb079870679c87da15089c6119807233980fa06787c212e858a857854e17e86ca8fd89fe2438d5a2de454311980723398cda03ea50e6a28542354d93e15d856656945432e587c2872811a03b854277786ce05aa0e92ded42658f978a6338afe6e58856033a731119c0fa067a50e1198b963088d524098ce62de847608f993e4e1865a70450273399025119c58a3398b9608f930e509936221984662bfa3aa8f78c79354c6d617e8ce62e58d5291c90b6412823e4c388661198afe31e4d5b345a47242c90068e38d5a570cafe57e502787286ce8d7a19e08f86364e147db79ca7d21c1c1e603e8b961f09e7286887061f680728dda2961b486ca852a24e0889e1e653817675649e312e85e11f6c70603e8b9606789ba1f0a50e87189e201c87da1f1822292f9e1d1f6c9c60679a8a1f649e32e589ba27890252ded63e15d94251c1c9c603e8b96308819e26e87c234e8b7a9e2a42606c84ca13684d6570a15e17e864e1f187da86d8afa2bfa1aa1c1615f90185d1570cb9606789ba57085fa96755c32e5819e26e89e2857902735490261f186364e18576570615f861a19e857a1b61688afe5738d1696447db26e87d9354cb968d747db984891a8ed9a423ef8b1a2568f9a41b87da1bfa4423546617246a3b5984d4261599789967c7c68d7e7b236f9a4296761a307980fa2e58c2234ea1a28d781e6943c0fa1f0a3773088bbd8d7ce7a8a561a379c81e603e8b9630889ba1f08d3a9e2a4261358c2234e8e7a1b7a28617e8afe1f1964d1c1e1a27bfa5821c15e7306e81e53bcc23e4c84d535daa2aa4f747070178a921c18f7a3bc828d03ec19e06e80fa08f944236d8d516a2c64e8e28496943593f4c385624d84d538dd941903ec68a08780f910fce7628241eb3328dcd079cd5207a843e07987c29d6993e26e8b962ef858a15389c608681f607ca602) (ReplayFast.packedGroup 6 0x33cdeca7c783567a941e3a6481e2a659675078d71e078934213c859e1a1958215795824d086c617c80c27338fa6991a3a5078d34206fa1ce5c699e2336819e343970226d891e2288fc633c958215780c2078696b8649f2a0b69fe5873d7224d0a98a1b385fa10c823e52586565a7971e17c8e1aa5a59e3873847a67861cf1b386c6a618d9e5c699e22aba1cea66a9a1873d71ea6ba1928738dea87269af5c78e1a5c869ab00684b1a69c65619784b1a61e346678d9e256093421579676197a985a68e9a23528d4288769a388d8d46888699f0c282f27a0698f7f482da7c55f07387971d678df061b186ce10c85faa5aa98e863a9a2678a181a63e98e8635f077c186c613886cea678dde5c769a32bd8d3e3679719a67df0a0d68372816a99e8725f071b184e27c1835a0dca056871a99f16da755a66d71e17ca9935a78656a64698ba65a98a59d6997197a993525823e4d0698f8618dda5c7698b1589581a61c23e525449b21686fe1264067019994d928cbde04aa4a238069832f3884e36d99c241090ab3e89cd642a88c6380453b1b48539a5bc9c6a5b697f33d86d5a5ec64e12585d216290920f286d58cdc64e8cd697719586dd8e3c5668e355bb19895b9a5cce76276696f086a5df06ca5dd99dcf0e99d45b336f85f216c696b864a10a1b1a1e99b6cbde1e988be9b6648b9228a65a59c1ce8a8696319b85d9a57e22e7caa95b0d7a079a55e2ba1eda6cea50cbae29968b73428a96367683336d8e1e38067c3073822d3f6c6ea3f6661b0d086520d14a1f3138a1d983c3f62b78bf157ee8b661e98863879881079c1e603095f9079c1e64f247272a78725656c8e214aa5d5397d95a397a9423968e2a62165d71e882ce02c8909962cc9612245270f983ea14952b34aca55b486929e392929558bd62e956971a39296b1956ce5639196b558bd7325c78e625ae55cb9f0828d51ed82221098513e0ce468fa4ad7009a559149c52635c859a14b8f8235c8ad61228c963a28421460d54a5538e1a554517f50d9432386942d421ce4638b944d3f4cfd29788e1a9624fd30938fcb096a6193e9c02600580d13e0c52635c8f82166852635c8ad61b28cae9758a322d04f831498d721b1859914bc52ea144ebf29e828d277c2da0a3492f193858a95d8496a0c86d91dbca9e2d2443f4c6a956591825608f95ea51e89c68e181ee59895ae1db962e200958a10f965224b90427359086255ce1697b492fa5596464c689c6910960209595ea10f965221c892ea55a5ee591492f4c6825657a823e51e81ee1db962e200958aa55964659889c610f96522f4844a3858c722e6965d200c662983476f1dba95a580476f4c6825657aa956591823e51e96628e195ae34781be27781ee271918245f892e031872e21088023f28fd23e08ebe42c876e255963a1bf961a0868072044a5de06386628bd958a047843a06149574c6825657a823e51ea38656ba95659196628ef903e5728e169004803210872e3e9931a09595eaa559646598887a255963a200903e2f38e765944fa74c6825657a823e51e96628e195ae34781be2778fa6a56960224b872e3f4887a9a09639a56e9569119645a55c25a4c663d3025a64920cc8328f469530b783027e95bdf6f792ca09393ada53dd0a1d8a1fda52c03e0088119a51c03a0078119a31c02a00d81518a4cc3e315a291656e8c66568e3a3999969656d95a38f9975a50ce5e6248e2e61e4e5f38c8e5e3989961a31e8c661f693ba4e8e5a3919655a4fc7a20b38ade1e6693b594a937393965da4cd5663889561a4bce463868e42658692b040833989ae26a8508c3a84d626b3128c3e89a692729b8aca1d98c522c4692329d89faa47c702a46cf6e3bf69172a4a75da44c0ca21680058c9c9ce8c9690f271a621a42cb820d158bf21298bda41c9ee07ba521202cfa27358809a40c58a1b743c70a683c5a3fcb722da85dda3ec816207874205268f77b19efa0bb9e7da3cc1ee08c64a72e0833d202c80e20288c692968ef2a58b49a3ac7621c04c1b16d8c19a37cb860d05aef26b89223458e4291c90a61f190b23149aeda36e39a66968ab07e811296365cf9738e3e3959955973d8723889875902e8de3888e5660c61a3a2a8e56a365073341893e41c54ab07ea409183c60e52a5aa73949aa5414c94a4145c67244a5cd3b8c91671948a714c83f216d88a63b8834945de1a245d4f8b24a8f8995bc94a95b449b24584996abce366ab5aa726e9aa562fc87621b98bda39c0e200068e303095bd92ac8da92a6893a24944da37d82e38f98eda36d89638f997d57ec0c657e68d72ca8da9a34c0c65805b2338388c66c868cf2c88a65a31d89a38d9889a2de8b66278e4e62468b738d8e2262368b338893b9a2ad89a3889895a29e8925108e4e513689338d8e2250f45171578515a23e2d20fba7f1a03e80e393a88da03d97238d997d535c7aa535412f55d812e57664633728bf627a87aa918a45d12bc666a0384ada20c3667d4456f)) (q (ReplayFast.packedGroup 6 0x9693451dac1be198876aa7e97211dac656197866217e876a38d96aa5a0970e3708d1e244a5bd1dac1be198971d089d0068ff959106fe4461da822606fa33a19885fa5b296d65b08e2a5b48b9626e87c6339a9ed1dac1be198a4525b485fa5a381be198a4525b582268ce96ca38aa2fe42b90022f197065b1422706f86623f789c691096cd06fc6624d381be3f7973506fc6628ce934e5cb967206f96ea5ce8e421da41bf198934e4d489c219786624d39686346a33a5cb8afa21c9672245887a06f80c615987725bf8a0a2808e162369b968b388ca089a3954d3e33a198934e5a68fde5c98e1a5ca569b4d386623878e2a5a6534f59ca33a197866217e934e3b096825a88fde59f56a391c8d168e696914d3e33a198934e5ca86628ce934e5a3a40242c900659c8fde5c98ce68aa93454d3d68e90090b24018d1e4d3a38e5a890ae400968e59c970726d8d2d5a8c6625a6cfde5cc534f198934e5a3a40242c900634796725a486623f793495a4c9162bea7f959ce6825a3a33a19786625c196725c4969a5a4933d5a6ce1e5c35693347a40242c90068e38fde5c2568f8ce8656197866217e966a5ab96a2347aa023858e725aa96a691b90b240196925a38afa6e593295a4e4525a48b9626e87c63398bc65a66a03195865e198966a5aba33a5a885fa40f969a283890e251932a5a98e2a159967a5aa69f71348d99966dca68f3c16a6fb633b3b3933739d933327689c628388e298752f303ba33a99250cf43392f20319579433c0c203293313b3c6561988ece5a78662195a9fd3b3cece197866217ea9f2a7a825a4d4934e43490ce4d2a59a37089ae24890a6212886e218933a4cc93368b4a64604d813e8f369f3197866217e96765c8971a4d0a9f25c74ecfa7d8ece198825a4d34ecf19586623b3a9ff09693293b3e9fe388865e19885fa4c9a4ee09690ae4bc900217c8ece3368e6e1658d9ea28a346a5a53270969325a7fc662a7ec25a4d469f739b8662078a6d1a7cc9321598e1a59e97039a09701a7be6825b169eba7a8e2e3919739a7ad73638897310a5e3ee0a569e73869679160c26a2b38581a78dc2a0ba9e819b4c5961b966679999e560779c09999c1da0759ccd93dd0b63eaa4f51cbc72e20f8bce999a6d1a77c14694b6903196a901839c2da839632326587f56c8dcd63e88bce2139b2142ac93e8c84f9336d89ba2e588661e98bce42a8f91a76c14690c69d70fb83eaa3c69d30769679a3ac3d2a4a651334a8909838c65a9f65fbb3498d227ee5fb7944a0e27ed82d67bd65139449ed60b99e89944c2da0bf9f957eeccb69448cb1145c1be1455ce3014a8e96fadce271f83aa6fa5f8b7ee83067e2696fa679c59a48df8e770839a8046917103a8399c3c522a0e670b072a2f506dc66206d59ef11a99ed987c1ee98780720865d271bf80e2749449b26c84999c1e9722f066db2a58c7e2ed65fb29d875630e8702a018b09942cb66321a48d2eecb663218bb903fc22603fa4a3a3e8155926d58e55d8e565604a9f2a7a4c991fc3e29e5632b2b2a32990bcaca0bea32b2c4a7060564f3701e8f3623349fb0be89f9823e7f204649fb2b287620148a82a4889fa2e7a7093bec05a3be41ab3a5805a22581a9149cc8a14957a702680d1149c52610b42730b88aca024a70d062c18a09c472301e87228ca8ced5e7e916404578f2b2a08d5e1c8fe366577fa018a113b5ca4e2f041ab3b581a95ddc74a0355767225805a069c18a32f81a55d5c2564fe57470f7a5f9256e47624246272e88625203c72e210880d254cbde91f489f1e9889d22fc84a2f7a4a2383895222f494f2488d16256894e429567b3398d1690b5637025a42952ec5ca926536b37a8625384cbde38451cf39c8a0524ac92a339a509472c1ba8c84fbb2518e7d3b0d36a3b082565d54ec306394ba08f9369063d36a063825a5e343c326a882e9b6418f07b936a47291ce3f7979e5e9963656a97463708fba5dda4525d9a646a5b811604485fa198818e031967a8bd843a0ca811e0f090b6a72977e38443c391497663b0a3d606183c2210977f2f29cc65df4fbb271a4423ee55ab07b8656a5b4fbb27181ee08697663f7979e0678fba9a097853eecfba56a69cf80486ce81e69cb18c8bde3708e11495d23aa449255516c94a1e7462f516862e18c9481516d45a19195cda71d58209692f1a70c28209e8535a6fce2a38b9641a6ece363879649a3aca76a3a69b723c88da24088e62b6877e2d169b3a6c9e8a0bea7d1a6cc2860c4a7d1823c2a69c18b0d723e08e1d89c8d7cfc3121d89f3d1c3c9ca1c387f5a6be23281e839e7f94f0326d8ce63c043c711083c5a66c1320ff81fda65e31a2dca3420d169931bf8625a62c02e00e8151179c28209f85e5a61cb1a94162a7116845211895e5585d6162d461cf26e889d585c0fa58557cf28a97cd7a9d9be9235b9b09e827e10859e316b839614296693f1cfc68a9a202309a2053f1e20a8868c528894cf333ca5f26e6a011) (ReplayFast.packedGroup 6 0x2cfe6265aa42d34438256489422708982d22cf8f074a5825a4434b3f08982d244382d20898b3e43289c61678a522968dcea418f052cfc2260b48b3e5aa4f073ed9151253cce64a14227432894e089a972a524ecf38692a5253c94e089da36089494f0898fb643243c30f08afa45e43c345a92390d2c19e06e99824514227089834a43282d2430894e43086ee2918a364a09a6aa5c913a451913e03191262d28b0674942270d290ca0b4859e2fb888200f803227b81ee8e18b3e3b3846a054a2f6a3c88e20899ac269489d20f04ecf8e181ee27b859e2209a5249d89a227389d297483c23b386d61b8854e38591763458f06474929e497862a9d94f073c191c64a1862a59e4f07475862a46f8f0646d51d7345967a429882e493517745d92b50f0d27647583c24a98e4645d43c33458e1aa72863242c90ba40180e649191c60f091b5491e5d2491a6d643fa30a4a1524743a925a8aa51d749d91d24a7925e4ad862a38b83c145dd1d64a9911e498928a346856620b8ce68fa50e781ca02a0d99eb93e4e06680783667ab4b3f432803239d8f92283434b16788820d289e627192462cf4f9323896712cfc2d20d29a6a2fb8a522968a4628d914e45191563448ce63e4913a2cf8afa302915a2f3a2893e4d14e4558e42914913e3e491590d2c34a34dd0e6452494f096914922fe9be4cf434b432a3860b4859e0108a5a12c81ee27b8a52220803e28d803239e9a522748bb20d2a8f21b881520f492ae80d434b294888216781ee27b9a5227490ca8e182d222f8a5a39e8a4600c82ce59a8d3601084b200f86621b1834a0b48a362918b421bb802200c80d29aba63232e98a249599da85c48bf432a38629180320b382d22fb8e7a1b785fa089866245d884a2538e2e22f494f096911d22fcd1625388bd59ad0ca00f8032238a2f659aa2a14a0c6ee00886f200c89424a05267095911d482c25644150cb499920a43256c73399d61482c9c6296859e2948dcea4192095aac23e454569b81ea10a0d5a22d432d0ca5a6525b33686ee4968ce649396a306ea7415a6d2665a3c25643f56870329d354a0c0d21e4526720c928227b859e49952834a091354d3c93a6b0527366d84da69e48332c792190b4c2d220c927209690e949cd34e0b49a36296859e2948dce274a906439c25a43050cb49c8b1d20cc2d249c88322c7c25a43848330b48bee4d3968e26a87a66ab88320969105063e38606348331658bee0b4884a4d3968e008803239b883236780d22ce825a44590ca4398e220329d4520cc2d24d3968e3368d0e67d825a26a911643d90e638889122c742d34d38a5a1678a52373927248685962fb968e010969aa4181ee8e189d212c91c64948d1e18a82d208c86de0478e1639b88324a442d32fb8a5200f8a4600c81be198812a2f78c1e05482d25a1569b4d399d15a3d11e09692a55a1ddce77884fa76653530b3842d4d3d2724d38fde167926e44d534f49c8fde4a0c23e438527f08f90e949cd272482c24a48252773708dbe4ad5273098825616790fe49bc9ee499c882271924707b9a51482c25643051932518e6a8af516f0339cd9450c6ee1bd89d21fd50ef27989c607ea5212fbcbee482825643b4bef49f8bee49d927249b919215391424998ce645b819e6f1928145bd19215391422fb9276499927249b916e07e821a27492464a08f0733989ae39189223c1514349c926e45b9ac243b88e2091a372450519345ba3be45b81fa464819e08689d2a5251932fb9276499927249b99824d48bee49d9266339927249b9c663ec9cd66608a5a28d8d123918a5200f80324a08f1292785fa1b5846a46481520d0816e0e99db949cd16e2fb92761bb8a5a28d89c69809282067a47a3458e1a69e92669608f126cb854e17e927246ece761b7516f46e91429a0916d46ed0ee5a1824649b516f49f8bee49d92663398a5a28d8d124d391ba01084b243b8022291803245b82ce03480c27329c72142829a08f9d1e4648662450568749f8bee49d89f24a08e1a03e8fb6a5c924559ce2a28bd8662992534f4d3858a1bb90ee699a386499914249f96721b78e763ed56732fb927624c85fa4a08e1aa748f1159ac662054535321d92714d3e38668d91412fbcfde68a4beb34a89ee073a115286cbea2868bed4c9d32686899694cfd65a396964d4c9e7826278e466214f1b7759d7e0c29bf534bc3de2fc48cb3d78f1921ec4868d6476b01f850106fc65e19881be4c9866206fa9fa17e86621da81be9a0a33a388a4ee42e80e621e825a06f487b4d1933e21d99cd06fc76a06f866221e89b65c0487b17e876a19881be5c8a33a5c58e1e1979676347a46e42b90021958d2e5a7422706f8d3aa7c887a06fa33a1daa92e195865e19885fa24889ae089966a5ab8876347a5a9089c76a26b892221ea33a06fa92e197866236f88ca5a1887627582263fa48cb26b89228ce866217e8d166bb90a6339a682a17487b06fa33a19887711dae68206fa33a198876a1dcd716))) (q (q (ReplayFast.packedGroup 6 0x23988ee0f883de0f688266759aaa08e85de474822247194c9474c57a69783da0f79aaa675822215e9a5e26383da6a888ee0f7823a23989860f8882647185f254d51c715e9a5e0f89ace0f799d61ff9ab546fcd4610f51b76a391b605d998d46dda8e15e9a5e09e91ae05a99d5277c762580457b15e84fa6a5828227791ae663817a6ad48bb6b6854e23a88d222e9abd277d9d605b9ab522ecdaa3529a5915edaa22778eee3d382da1a988ba15e9a06077807246d998d46eca9a91e51b726388ee25a88d2653822a280a6fd22ec6a622e49df21f89de21f8a922a19ab23a69ac5277c9de0179ab23a691b34689aa146bc062220888a03ba6f546ad1a268f836268351a30dc835a6b1519f234a7ad465c2de463cace9da918b9e48be545ed756612517728a8a2e303516b6e987626ea515b21b887662a515721fa411453cd3a453515300c803e052514f4c990d238b8e1a6205147245a3ad44ed13665d8e5265f51373898e3a65c5133219887662950d34c98e3e38c8e2665950b31719a19353cd4e84f8c4e8514d4f30a8c3684e4c1b048a615291d0d201086f21bd8a462058bca46b8a3640e8bc646891aa4658d163868db6306891a33989b642b90b22c69002401889a37c8d4e2e38af6478a5264544a4701086f21bd8a522918c0e20550d3467825a434512b3258bbd445ce1ea60510f241995914ec6ce14e50db38690d9227c9ba2274a8b2a29765441cc6a8a4470b2a4870943dc40e9c350ef2d9a6d93beca8a3be4c1b386a49d1efc402306410f04387bd41cc10ea374f8b27290712fcc3f62fc8a3e9b944af6e684ad21ac86a3e250eb246a3b1436c9ba5e850d739ba56d432c86677650c366593d11f1ce1a1f14ff3187973d1c2c05e1c24fb72b7a0e2a1445470ad85453c1c9d22738ced3b3c09e91f4413104a6ed383defa0be9e7d380c39e0eca03d37dcdf63809ed60bb9f45380c2e20b5a12937ddff27e583067a242ff0bf8df6a3d82e60bd9ed90bfce027e282fe0c39f99380de7e79e831a7a34df70b582e28394bef09f801600f81028b84beb218885a4f34b4b0759e4d227c836227494f01a846522ec1da15e48af54f954e33995490f0d4fa53a8ce653d422723f9459035c94e4a7404303580420899a3508cc0fa4944227008803e48d804249fa9723ed40d7010821e08c8d3a2fb8a5a00f8a3600c80d6089922e4869a6a3449212339814e0499e0a4a0884247f42270928041035c24e010c04208980d60f0926e47a480b2209a510f0c0d601082320f090fe4a7880a8e1a37247188e234685666b0928622b819e3b3a58122bc0d60f08232010880a8dc88e26b092868e191c64a790fe99192524a98e1a15989b63469506959480b0f080d64a7823243f893234e921a956857220291c634688ae22e92862d2a56522ed29e1bb89ce22e8cda9348b4ba3692a522bd0fe4718d1a486857234ea55a4a7819e96081ba4a1480b3ce80410f0c3c2238a416a52445f3268a0d0f0c04200f80328f081526b240d7010913a08980d63c1434b3fc84da22b40d7195a6363ce834a00f80320548022035823234e8bee2918a36117846a0f78b4a9aa83c221285029f4445f00880320358d3a2918a360b38b4a9aa850232e434b4d390ca19582322fb8022096911643d834a43a882e660819e980a406998434b445a646067884a66042d32f7861a383404308c82d208991322fb8042008803200f914a4309156117912a212880a0d2a601202c9ae39189222758fe273584968eea712456445f26b8e46248884a2758fea40186ee8c4a2aa4518cda5a842d34559a6a08c82d244d822644c914633989b639290ee36c915a345845e959906e40085f637d445f15c90c10b4c22644c823269a89c6451a602455891a067915a3c48d163869b2e17ea57e453854e46e42330b4845e3f7880a08c845e2fb82d2294903a2918c0a456915645391362f385f6455914e2948a362ed8b9a889480b092880a48c845e3f782d1202c45e271824a11782d22fb880a2fa8e1639a922e4888bce049884e4434beb0b48a06117480b0b491ce117d1066748233441845e43f825608c445f08c82d249989462fa8bee202845e0959115117ce3a2f3884e09590d61849b22410845d202c9c68be920908cc2d208c8fde40e89462fa82262fb91de46c9222213922e43b8a0e36c8e1648c8e022f390b6412999908cd106486910608991ea0b492a619582062fb803e00c8232054880a2f390d9202c656081823204792a620290db4369291202ca522968a622918a3621399f22029042666929d454d18e1bf918944fc94a1e3513b0968262438511f26a87a636d9bd5441c2d24328bee00f8032212824e096826243090e21959116447a636388811e05490da4418bce443dbb64109999436ce6e56e4e032f38d1e38050cb0898f0709690d92cfc89679a42d308991f20b490ca1948f0607e89c6443803e00c8b3e05391278a888e228050cb0b4822647c81fa443803e00c8152) (ReplayFast.packedGroup 6 0x514d45280383667a854530d683527b153d379d9e7a0d49e814dbd36e7dd834e7e3536f0d9835a7db4f5b1d48f594d3cc0601086390e2c38a7dd533f03d9b254c9c1328b85317215a9914add2b607581da71f52b770081de78e52af0cea92a04282294a9c922275528b1eaa6cd4a1cb6631f99b10c5c3167bf453f23b88ea14f5283031946149fd6562be960549dce4ea24526f49b9481499d26608f926f51d947e6cb946d499d3164c79b2e4c35263137912e086802a52a462f18ba751497d25e55b957218a9591497d25e18c862256d525f565863e5734ef33bc9481496ce4e59948bf22f9652a4d9645495d2f608f9455491d3061bf930d48ec4960ac8535335c4a6335495304a89513eeca023ee8a09089e51e2ce822548dc9b636d8e2615c8d16339a40e95952336f79232096823e53b52330959bdd154d1f28c58551488e0568168d3e812455315a85524db520b073867204e51ff040815147cd1f24bfa3164c651f347c959a15995e947cc5568c595ad049d8c6049951547acaa22d051df2528791249c9269748912247942d474ce4e47451d77419d0a3769cfd16be1ea85a85ae81e51d3217a6766ef51a34689c593c3cf0e37c51c729b8b5a2c3a8962f851a34689fd546dc39a0ea9fdd46cdca60bea0f9468c3127a0514f19b813944dc3fea4a50d332a8e85406e45239e4f4f624988e38698893bdce3244d4eef13c8599277dbba6f28d466cf488309f88862208b728f9479b2d9a48d102c522102a825168c8e6234879d04bc12e683848e1689ad63bb812e683807e6b5998e23988ea234a31e13385026ac9a9a2a89abe369879a35183222774eef04b9a0e3bba3466af4eef681812e683a31e6ac889623988d21688af61e6998e6ac876221f81d64f245a33bb9a9a04b9a0e263898a23a88d23bd84da6b5a7e6a278a2a2ab84c26af8da66a89ac66a585e23518dea597980a0bd85ea1689a5e6259aaa027a7da19682cd3bdda063bb9a9a04b9a0e21f88ea234a7e6a27a31e2ad9abe6ac9ad63698896351963a0bda52a6974eef04b9a0e1349ad61339a069f9a31e2ab84b66ac9ac66a89a9637a8a893bac06e9ec4ebf29e82e22b28b112f6c98e938457b1d280e10e3c38e9cc421f3ba8ebd04bc12e25a88d2280412f46c821e04ba88615e4bcb45390d2868987d15ec57a6a848bb0b795c9161c8d28fd457b6b6812e15e8cda087896a2348dde468a3f66b686b245388ea23495fa6258c96366412f15e821e04b9a9a263898a25a88d21b186d26aa85de6b6a3f66a88dde221888a162859612c9a96168a86915edad604b9a9a263896a8e8422f25a88d2326a3f5087c21e6a3412f04b91b5087c3666a8412f15e9a5e09e8886220812e6b38ae63b3998e013830a087868a46c8b662998a6a2a58aa60a39abe6b58eee3518f4e0778585087daa21a9857a697812e6b38ece6638ae609e854e221888223988ea234821e2d98a662a58aa62aa9abe6b58da66ac879a351876260a421f471857a697812e6b38ece663830a0878c8e11f421f6b69aa26b18de257b412f47189862398bca08b821e04b8816055412f22e822e2f291c66a8857a697898623999d62098bda6af8ade9f6998e0c2812d2f6c8e62618bca20999d622e822e4719aa20c3812f1a9812d22ec8ba08b821e15e9a5e1b39aaa08891d667548bb08b8bca471857a69789862399ada2f68dfe6aa91d222e9c0e3ed99d6209998e0c281de9cb48bb234896a6b6a3f66a886aa08b821e6af8a7a0c38ac63528c362c3901a3d388b92f6cbda2f2857a69789862399c0e20991dd2f6c8ea6b6854e23491e908bc8e62618bca205822e47191de47c998e0c296325648bda2f5965a3bd8c9e6af51f308b91c615e9a5e027a7da2b79abe0c396326ad87fe99299d5477d1c615e9a5e15388ea2349ada477a7da2b791eb6af8daa0c38d4a59851df6a891c6239896a234998e0c2837258c95926b18bd65968c966ada3f61e7884221295fd08bcbca26188e6205822e4749ada4719aa24779abe0c391ea1a995753bdca7a21f8ef547ad1de6af8bde2f491e93bdd98e0138ebe3bd8ffe2c38b12351874a1d89ad693e9ab147ac30e6a891ea58a51df471857a6978ade327a7da663830a55f9451474d1c66a8857a69786aa47491de2b7a7da663830a55d8bde57651df385854e23a88d26af8daa352985a5ad51d36a886aa3858bca15e9a5e153898623988ea25a88d22099c0e6af8daa8fd8a7a0c38d4a2b18c362c3987e406825a3d3858508bcbca15e9a5e153898623988ea234822e6aa86ce6b691d22099c0e6af8daa0c38d4a10f51d3471857a697898e23b91d208a9d42a0951d308b9aaa234896a1b3a3f66b691c64778bde474952d477c8d225a86ce8fd9ada07891d327d9ab508bcbca4719aa2263898a23b85fa37f85de6b6822e474863247794922f3949a47acc9a46851df15e9a5e26188e620991d703b9745474cbca26188e65228bde20594c9471c57a697898e2628986)) (q (ReplayFast.packedGroup 6 0x3f6a1fd099df2a27480f66e19b8e17583ca7f98ace0f49e0602483ce87a837a2a18b5a1f09b826e295ca0a2a21230b87fe2f9903640c87523dc90220ab8ba614385121428266a1ba1fd099c2661ba870a1c08fd62458ce21d38dba33055cb2a18b5a3f6a1fe6ed8c2e8844fdb01795c9014e23288b8b5a6b387c27429bbe6f1a07a09ba3468888a6e2b1a31e87fa94e6b680523f68322123a19288d84b632fa1696f1dd0a88b8b5a68a9ace1f08cf67f9a3468888a6e30982fa6b69bb76e19b8e6ed5bbf7429f2a6ef9bc67f95bb76eda2124639e056f1e2320b7a22e0d7a07a0138a866f195ca7815bc709f9a2a6b39b866e383d2417907228f8a4e2949bb611d89d231d5bb70f480f66ed5bbf88b9f2a0d7a07a03d8a86742a23268a9ace1f09b866e383ca6efa22256b9bb66b6dd0a6b6a1fd6efda2a7039a996edc7ea1755bab6539e056e9c3de025a64a9fca4816e6e16a3a58cbe9525b971d582716c9c06a9a25b231fc87e611c90b21ae806212b994e10a44af2a5827e1ae809ea14a60e018847208284ad6bbc06aa165adba539ce2a019ac16b3d87a6b35ad709c9fe56b3e21205e9d096b2e67e99c5ac72b983fa288515b21891596b0cc269db5abf1d587016adcaaa9325ab37429f2a56b82de2a5a3827f95aaf35ca5d56aac4c279b5aa303d85d56a6c15e7815a9711a92316a3d83e61986fe6085a7b22581e5686c0c2686587b3e9a3a55e1c1c60114ed761e825650a45ff5e197fa17f97992f5cbd62f48ed52f5d9362f59721699d7fa5e686225c85a5f0b79fe5696d39e03292fd4a0d2824b380ca4ae5a534b4885a4b35283030928168ae10a060a211686c0c657f5a0f03293cd681d3a203e93b5531c65a16486dd520d7f20ca9719181da0668394c618294820308605531d9225315a0f66392c9681da069d3a75a18780ce1815a0766393be18d9379580c0fa58059f78649f2aa5a830a3b39d0966cd9b26578b9e64559f328c8a4e2ed59db2e08dcd675d7ba5f08ce65f159d31eba31a986967966ccb9a2e8990d5bbc2ea7a64ed72f396ed34cca323b5454734c8545666d99a50f8ba24fb599b2e68b9e4fd5997048a729663c0c603095d1660cbde20d812a8e4597f39d903d658c6622008146953595b1b286ce835514f729a0f61d6a0f12f8c20645342a70a9a7922f8594b351a0f920fcb4e83e472f20f8afa1cb45831608f0931dd5861fd472f2f38c764108fa2735872d651c0c60329321648c0c603292f91eed4aa1ee45531a28551642cc3a642570b246a9e5443c8ee44355fb5c295f95dbc2faa494cd71bc976d1e6cdc6335452f3208799149c52e149579f1eaa955015c0565e75693390969109cca7a09c590b0eaa2b503fc99603f590702fa9b124ac82a24a59031d99f3d2e2c27ea66463b8b9863a2e24d033718d01181d39a18192ed463c7fe0ed918d179e47617942d32f7a4f60b4480f2f7880d201c7a6201576f28d8a5a5db48271bc86f620958ab1e88cb9201c82a20156ff62aa5ce38999453e2cbde5bf45e7081866e179914d272c87e3e289ca63fe2e692247131c488b5631cd2a1638da562ae5ce65257735b797720a69611628c81a01056cb2e596c9616cb2232c583b09e827e1064ebb34a858e3ae57e31218bb55f7e36a9c557a334a894639a8da1521c61a5215787184860a5d0576f4d386f695480415d9e2027c582e27f4573f2388906366572f5cb8e2638f97955cbd7b2395979959bd44e3959435521c68a184966e52157278b089fd5c4c1429a7570f19ca7c13d9cf66228570b9e3a87e3958e2665857072e78b9a6485703770a36280456ff04a83c55bacac697e56d77f58c4e7f6484721197ee21197d2211883e5f856cb2178c71080c20204f804558cc8d258c480f04a880d5adc2d67c556ab216800159ec99226585d9583cc3a83e55872eaa941546caa22ad8da54f9c6ba52d48272098041493e36a242524b49298fe09693e5492e5ee38596aa546924e492990a59e983a39c8e7664199028e195aa4f9976e5f795862bf960d5aac23e4f9523b199858e071923a97aa34a8d3567b09593e559cc5faa595247491930149fd27e597566b2e7961d598c3220c39c3d591c2e2715563b58e993a2f5973958ecbd29e65633270a3c5573c27609e879632e916621b917156ee42270a55b70b89fb156bdd0a7ca8312888559b73982fa7f055974efa8b24eb557f973986555cce6238c964d55bd36e0b582de55354cf25d85e1532c34e81d4f933e494ce0d694c9533d4ce7c555530d6a019553dca60d69c79552de460d39e3d541c8da2378af10e4e0720e49da5533cf920d49ed5532e0660d3a0f552de4ba52da4e684254b797083527ba54ab1bc86f620580413a8ccf23a894aa0d4836e7ad54ab7b783627a74ea333ca5f20dca025128c4a23a8549b15094b6533862a55454933008b2632c546f51b881551dc8da5e1546f5688c0641c8819515c0f6986514726c9145514d4527bba03a0d3a0d5) (ReplayFast.packedGroup 6 0x4169079594d3b2389943d462ce22979507b57e859668a41a75ca832e83f80528408c2a01581a683e87233e3a106a0896521c88d4a622856a50e4f4f3e3a8228414723134a0d5069d72a069a44a2d341a70cb972a0158aa2014a0fe3d384ce06984d21c8a0f13d3c6e63974a8364991891dcc4d284141a71339e462a0805a13484b684181a683342a72b382a50cbd72a65ea2a6165805201587725ca997a8a9832e3d3903e1b8807604484d21408a2e986a22a11490793d3c32e1148f4d65ec6e68a9972b67d8055595c6fe87d513ba0697290e4d6560e496413d3e93a5904ef73d38ef644e8e4a65e5a9b9029821649d9266468e2664559273958e3e649518b611984a388983d43dd18a51147736a690f60158052329832e01da4066aa80d2653a83e05687716aae44a0385a9b43da89e015565359595e6392965168ac6e657e5a1b0c782ea7f54a8b3f69d067028a8a73041a72258dda06959f78d18ca55e1e9ea5c8a7f65c7576fa26a92e9cd99795aed5ca68680c658ace2258255cb4c48e224c8518b98a942d43dc0563db8e95417cdda2a24fdb73f8dda74142b30ac97853f5e7ee5ae4f6f01da4bd3a5c1768f3439338896590e1cade3659aad056c3920e1838277f4057056805683d96363a4c16e77040570569ca60568cf27b280560b79f8e0c48e9683e4cc30daa215056c15a3a48cc13afdd7605c9f153a4c0560b5963694a9d9205c9fd1287ca1e70a831e7c64a1f0c1830273e415b2878e920569c293a4ca1e01583028f34a1f01587de2fc8cf11f7e9e20c082d6716405701480561f7a0fe8409ca630a8e9232ba0f62879dc2a1187fe58a4a1f32b8e9283fa10230a9ae66ba8a1e33c4e93018a40633c47df0148cf20cb8cae1f78e923f59a267c58f6e3af4fd73a4805233c8cae1f7832e0da9b6a0628f6f5de8a1f03d821e0ff8a1d3afc17275d4cc30609f15287e68e37f96591c0ca920178702a018ebd1f7c05633ca4060189c2a0da9cfd062c16a77e405701480563dba0fe840a0f630b9ae66ba8cf203d870a062821f27485d5062e0fe2d68cf20fd8cc27e3416342ca8ad015c05205880567b2a0fe840a0fa0138a860628ac66b08a1e1d287621f7a105062c21e404405733c8e92015815a7c79f1a29ba40601e9f121d8a7724038a7e0e38bf2062405733c836a8858a7a0daa40601c807a79aa1f61d880569dc47df1f7a0f1058c05233c80f632b81625de8f6e83da0fe6b9a10230b8b5a4639dc233085d627189f666c4f6f3db8f7305fa2053dbc36a05f9f15058ccf20589f8e3a5e0f6983816677041633a5817e0589df13a5c05232b8cf23a5817e7f44e9703d83f602aa29a052a38697b95f93a4e2260da9f2136ecb3a2f24cc32b3837a0ffa7a68d4a68d304cace462a7a51d3c27e8b9a909062c18a7a0470b0579dc10cbcc5e311a225062df8e0da9fd9056c16275d4053062a8ca0149a2a0628c866b39b866e39f2a05699f60cb9d0a3b39fe60b8a2222a5a9b63ab9b921e28d72242850f01897a50cbdf2a2d98c8602f82de56b9ab27f98ad2703a2d2304415b062805268a9ace1439d0a0cba07a3b39fe67ca87e61c29e06330a2222b2874ea468159330cb663218a962b4a9b62068c091c2cc860fb8475143c17a884432f062805268a83d61ae418b0149a2a6b3a22e330a22229b87c20a2a07a09b8b5e1c29f2a0cb848e8c7a23687f86ea0629d0a3b39fe62b2850d062e31e87f82fa0c89ce27f9a1923da90f613384b63a49e6e85a85ae062432f1c29f2a01d828a81e8b5e29b87c236e9d0a3b39fe68c78aca87f832e11d8c2288487568ca9ba90cbe31e87f848e88d8ece7f9828a81e837a58d83ea78180ea0568efe0038f6e0cb8e966aa85ad36ec70a7ca87c236e9fe6884976e4048f6e738a31e87f4dbb1049a99330c05268aa22e8d19f2a1c2e95a0a2c3d69a84053014a8ca014a2326b39f2a0a2a2221c29fe61fb874e884a1fe3de8c3a1d5901e3af474f29e87c21fba21287f805e6af470b88c828a8888ac67ca8a7a0149a2a6b387c21c2a07a1fba21287f8c3a01787561c08f6a3de8ffa407990a2c49e066e995ad1c2c70a014428b7ca805288c9a2a6b387c23258a963309fe60a2a9ae1fb87f2884a1fe3389d0aa6da45e144a96a58d9e061ff8a0a1d34ce32a4805e0b7808e1d6a91e9d14cc37039e06884816694a9d091d3d62a21d96251c2da2a0f286b9144c47612096361b1842d0a2da2a014826b32582672dca359014e23268a9ace1f0a22e2d68052099a07a09b835e7caa346123a7e6888a2368c78a6a2b1a1fe1ba826a94a850e7f9426b87f86ea88ba232888a2361f0a52a7f9a9ae0a2809258d9e05099e22e2d687c2099a89e9f98cf68c7a22228b8a6a2ad9fe687f8ac6417a23609a86ea78180920ed828a143c2f686484ce12d9b9a79b428b09a8c262b18b5a9d1978e3bf90223f58cde2e9426788b8b5a6e19b8e7ca8a8603d89d217583d20f29e067f982668888c260b89bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x5b68cfa90a8ef657b81663f64cfb0fb828a5b6a9460de8a822f28c8a3088d064d38cfa9369655341c37a2a08bca3088ab234196576e6957e59598a56afdc2a73f835e720562f58b8a9d68adaea881591b6469f1a70a83227bb591b646830a0c39cf9646e1820c49ccd645c15e05b80015bfe05e7c3835e87756bb90a8ef558bc2f60b89eed586d6225878e1a58642c70b182c228a8012140557f5bf957d562d58a5608e465634493124905f8d18ca12a2cb922a2962e0bea2168879e66417a16158bdfda7f89e324179fa9468d62e5ae95ed3bdcef646858db0b082c6009a78562edace7f658b77c6835e81a58a78859f1e09c9fd93bdcef60b882fa70a56df30694a15b6d66677e4ceb9028cea38998d9599dd760d79da558bc0ca030a40a68355ef592966638f95ed572dc8274083aa6fb4fd73f5a7fe5c78e3e5ce51ff0e79c59465c25a4bf4ef77c69cfa0b79fd52e4e1f273c82fa7f34b272c995ca095825a5784b27592826257b477f2c9877e7f7839681c4b27817a1e20e79fc92a7dfd67a0830e7ec477f0ec83a67dd44930148f4e1248ca1149c23648c40a741ca8ea04091fe02980ae205a37205544933088a9e889a2067c7849281b8b62149846a64c9bce7f6839e1df9dfa1ff919690a9cfd1dfd93211aa2068899b8264fa38607b81be177a1de27d8dfe699452781b8b628819b6e6da8c222c9837a64c8b927f68ef677e87fe46391960b69cfe8618062036877e1e2850e14989093bdc37a58d83e673fa1de0b7808e37f82a52e4e2067039dfa2f28b3a059a46a73f4b278818b267f6839e58ba49a2ce82de0389cfd2c9dc0e2b7a7da77e816673f44932a79f1e881a22630880f690199320189cfe2c9846a124a532a2b90727f68b5647f82de4639df92c9dcfe881846e0f4816677e4a9f2e48ef611a9aea64c8a9e2ce8b265e182ca46d80ee4bc993e046a50207b80725b0c96e0864a9f2a79b7e1f296da2c882ca6b3977264f91b65b0886e5b757738e189f65dc56db62b886e64699166444ef72e4846e2f29b9a2ce8a9d2e4d8ba30880f6901993201c806201e8b9211a849294ca8ae41c8b5647f8ef62ce978649198b66b652477f49c5a0599d913bdc81e07e8ef649198a61f296da62dd8b677f816674058b70ec83b677a9d766fb86560b7a6fd629df1287e9cf277b82de46351ff47f814a20589028dc52476d79f1687b9cf679891560b781d64914ef77f49c5a7f38ef61d698a662c8e2262d4b93901807a0188c2211b837a0f483ce0f28a822e48ba28368ef668a87ca7c4a1fa73c9dee1ff919568ae20a0009f1637f82de59958bb62e8b3a2cc8b2668a51b746d9fde7dd83aa7645a2b68a8bca11a99326e097860b29b8e6b35a2b266899225f89722e09a2962ee9462a794aa6af9b9a62e51b76e291b60e79dfd6e6c46a2a09aea1f29b7d62ed4aa6af8a9e26498ba6e0881e6ba9b7e1f296da6e3db8a0e7835e7c85b8b81c83b676956db5b6884a5b75b7f7c4835e8185aeb819835e7c558bb52a9abe62e8b2264c82ca6b358bb2648bca11a97866df99320b29ace6e0881e6b698ba6ba5b8364c899225ca64a03b814a20589029875b7f9b38ade4bc9ace6b69aea2188ba221698d56bad8ae21b884263c5adb88283b677c5acf7a0835e7dd5abf2e0a532002846a3718bca2cba8cd6abc76209c56535948e1e38e93b93e3cd3e37698e53d3e5ee015472383586da0bd840e7e340571c8a6d20158cf357e8051015c05632d4ceb90298d52a1ddc27e3a9220e0c0925e340570e080561c880528d18cf23e384026ab8cf23e383fa7e3840677080920dea0fe7b28a8634e9abe3088f4e33aa0f93d3e6965e34ceb3018042300840203d8b7e2cb8a660d181fa8b98a2312985d920fc1224a047230e08052015883e1c88e5e83f8cea3d3a0f91c8ce5e33c87222885ac30b79ca5288ccf283f8a225db8ad2313a0f920fccb60159ac26b3a34620f5acf32d80568d18f8d6b0cbca0145917386991562bd8a662b8e4662c5abf09d827e33c43070c182d60bb9f190c1de820c19fd56accdce07a8cd213959278d185021658d0a3674ef77f487ca7f3438301483826498ef568ac0f609f8346a52906167de9f636a4ef70e080560149a2a6ac8cea67d8ef61b884165db9aaa3a54ceb2a88ce96acccf20fe84026ac89c66af99f61b88ef56afc9fe2d35ab35db8c5e22f9f1e0b59fd96abc6e257e5a2b45d8cea67da5ee5db59f73178c6a88543830e0805555dc45a10e845255d597b140a31e281ca2a28ba2ba30743832818cf256883815cad862388985d256c9ee256507b91da2f53e3e6a233c4ebf91d8239281e34632d483f1c88cf10e0c18a0da8ebd0dfc382769837e764438b10586e10e0c3820e247736dfa88a67a472310086e10cbe5ee2f241a71738cd212c405706987722708052015832e5ca8a06913a0fe8408c2a1c8883d1dcd72a014907a5ca832e014805683f8e5e1b9a34683e8f8e1dc41a7014972a0699927) (ReplayFast.packedGroup 6 0x5168ce91c2e59a3a58709462c7625df9ce1026c09a41d437f0dfa921413cb3a0384e5b6d3a71e3918e1a5934d9735c8d965e9a41e0384e5746c82ee0ba9cf930dc2da0b5a0d530ac9768c84b7b1f79ac27b24b779f9a89e2ad8d9d1c3d84a60f8e2e61043931c383912d5d5e65788e3657c43830e0976d2b8cb762b88c092cdd5825638e225644a8b37f988525ec17a47f470fa6e925a59342c72b791e9019caa2367405701580662a282c6120811664980521c380660e0478709392e11c3c05601480662a282c61208116649976d0b1c2c601980561c383ca11d470f0b1a52a6af806601584760b180560f79589124d27650c8e1e50d43830e0a80e65a8e1e659438338a8e5a390996d0b1c05601984761c3806601480562d583820b1828a1248c362de449320f83910e0cb560158a8a044811601980520b1827e0a283d220987860e0849241ea6fd1e1c9d290a80e202680a22528b361e187f6261897a1eb924d0e0d07a972918a97142c70b18c2a01542c70e082c60144383015838230acb561c3859669843830198052015839230a96fe10b96366af83820308dfe5104c2b0f9962d2dee21630aa2192d5c05601980522d5828a4134b5701580522d582c60fb962d2a2ce560158b7a2a283e201d80660148482649904f0b1976d2a2cb7a01d80568d18066014848e64c848264988be5dba42a5b58a8a41382f60bc9cf9413e186313a18130dcc36313a2252dec0562de904e3955133a09a3865d1504f0f283de58b496301889613e3e98e85f4b7b2de8e5701984760154c5b80ea1860d79eed2decb7a015993201482c60a283ee5b6a42a3164b7b1c399322de8066014a42a0e48cf3165851d316c15e6af4b7b0148b560b180560a2806664c88be68a98ba3169f1e0b7a42a6af4b57019976e01449cb68a817a6af48137f4a0660e7a2091dcc87244c470f0198cf1147c51ea5b9fb1147c51e0b7a99e7bb451f70a82da73344930e08c2a7c79fda0b79cfd0e0dfde7c882de74042c70b1a20a30aa2050b1cc42316a225019c0560b184920e080668d1a31e3288ece1e5438312483820b18056395846a04489d20148ac20d09072a2b98da2fc8a2e293870e193a56a34497861dc85d66dc99e60ee9b51124c3820158e5611a811627484928d1a31e1408a0632844930e082c60158e5611a805204489d20199b4a0d090720298ca228b8a4e1c387f62ce8d121e197861dc961a124816667985d5019c0560e08112395846a68a851e2048b7a019a64520fc5962a7451f0e081120158e5611a904e58642c70158e5611a8382044811627480522d58962147a3460b18cf6649848e8c785028e1a2ba28a8a2e5d18c1e5e195ca20f9dee77d9e023e39df9147c3820158e562d5846a272962aa2b98da193a8aa14786dd58ac112045896211a961a328841256249cb0e0811204580563958b56258846a586827a2748c8a2b79c0ea289142562834241ca8ae29386ae1fd81fa193872627290ce6dd99ea0ee9b552d5c056395846a0e081162748b5665e80562d5828a3228e5611a80520e0811268a95ee58aa482204562b3bd961a1d9905f57f962a5814b5741780560e08e56328846a30880e22d5562f2049a292d5c11204589d2586904e0d09072a2ba2f20298b561fd81fa1c9915669c99ba6dd9b5e46399e9413c17a68a4e570158e5641383e211b504f58b80563958c8a01497722f2894a8c7904e67d577301483820158e56322811611b8b260fb83ea3bd97a614956bb5ae977133accea6a6562f0158e56322805211b83e258b848e2c98bca36780e22a2562f395805611b83e232280522c980e23bd4e570148e5636e8ca147fdc8247f9d012a7ca9e58ba1820b69f19395ce56328561b668999e0879abd562da2a05996d9395c05611b80e239591a20144f4f7c8835e81c4e57015a346014838274080026af83ce0f49cee6fba52e37f87fe618993a395993533ed5f60319305124dada7f4439b02aa6490e0cc223d380521248c8a0e08cfa11a83992e4d6ba62d439b8c7828a01d9932046992614080ee28a8a6a0b280d22e4a202001a2067f4a06677ca1ee0e689f92e4c796586a0627f38b9277b839a562561b5ae98ae58687ca81b9dfa7f6a42e73f58b787c97731d99cf15aec7561d69cf933ec3820148f4e1248c8a33e83e20b1848e2f296571638d9d3e3c7623e3561b88587ca87c4cfb0e08cfa1244a8b8c784ce12d8a8933ecf4e01da31e1238c8a01499322f28b2636784ce12d80d22a243830148f4e1248cfa11a99329e5828a11a8c8a30896ba68a96560e09619595c06204680ee204c16e5b6438334e98ba68a99320e092f2204993e51697723f6c85a21895fd0e0d8ba57b96565b68fda0e0561b5868862592a7c659356bb64c96b933ec0523d38cfa12458a777d82e275d565729b8a7a7c755ef62da2153f6d8ba5b6839a0599c81341e2027c5831273d4cfb3228bca2c98cfa3b383e2a0e858e6464cfb11b828a32283ee64c9a2a)) (q (ReplayFast.packedGroup 6 0xe480aa6f3837e1048056a328a1e32c8a110e4c37e03782e601583f6a328bca2c995fa2878b3a46887210dfc0de0b986e610286e10c6cb920df42e7037a52a03780560b9870a74b8e5aa3285290b9c41e0b980de015870a0c68c963088d3a0e486baa32852a2cd95ca14499320b286db28a86d914acd0605e816e6fb441f037870a0b980562d9a3310e4ddf673e8166880431b0b984761c242e7037a52a0e48bca015a8ca0c683922c98d060b987ee1e58b9233a42e70c680561dfa8ca0e480de0f68b2634182e66468bc264c8a3e0b3852a1494393037a52a1df846a03783e20c680562ef87e6207805611a8bbe1fb8796a3280de0f88392341841e62f870122fcaae2f044afa2da36a74f431b12b8bca22f80de2a1809e01883192a1c8be0158c961c244af01588be31f882632580de1c284ae3ed842522fc77e12080560378ade12288be0158bbe0378ade1228a962d187ee47794c61e848bf531a8511dfc0de94a87091c8c2ee7294593164991a0e447032e498d10e2c38a60f46db28f8bc1144c7c21fb918a87e9dee0eaa0610e2c77e214882e60642ef720834e70a42e70158aaa0b98b9246c42e723688fe9b142a720d8862614429f4eb85665d4426b8189e3e225a075037c2a6015826a2d987021c8829e22f838a0b982ee02580de1658d266a786d90bbc05609a82a61c8829e22f82e60bb83910e2c8be0a787220a9826a01582e62a1437f8809cf61d8a1ed0b9c38a4a1429f0a983920158b560a788be1c887020a9826a16582e6950837e1444b570a7872236e4a870c183910a7c05609a8b662b482a63028eae8b4829d22fc2a657e483f038994e252806e1e347230a980561c0872222f826a2d98e9e20f8476a75a6fd22fc2a612047230a9805609a8b662a592862b48eae302a88e2ee4703015826a6e482a622f8702a3283051c0c8be6e484760fba8ca47f8b550b9c2e61c8a0f90a9c0561c09b26015826a2d98c8631f82a61c083062a187ee3968b7b038a42a25280a21e34a872f08aa69578e591c0c97a09a805631f8c860bb8a861fb87962de80561fb87c209a8c7e3218c223a592467b2a0fa453870283c4a8709a805631f8c860bb8e5a2d98bc22aa90522a18b7b568a6a63e496ba4174a870a9826a0158c7e32182ee3968b662f08a6a34e8c222de8e962a1a6a50a9c056a3282a5310c22a48c4adb1bc86f662842a7015826a31f8c860c18b2509ac2a609a8ada015426b09a95f90a9c2a6015826a2dc8c420e08d962ed4cf3274a601310c26a120470f1c3917a38c8e3e644426b015a8ca09a8cb20a980563108cf211a8fa674e4cf309a8cf136ec306396a6d22c94d97165a8b533cccf22c94c430a9805609a8b723bd8c422c94cf30a980569b8924e2d54c4311aa531220ca962dc827e2c8a36a1408a668d580161e6870509ac056a32826a0a9826601547df193865a0cf426b015826a2de82a509ad5fa2f2826a0a98b260158c969fa8b722a58bc22c8888232594aa6c8426b09a87de0a980566828b2530dcb722ed426b0a9826a0154b7b11c99ee1ae4adb68282a5037c06a037431b2ce80d90bbce567e38e566869c590b9c2e67f5831a7ec42e70b982ee86042a70a9897ba328055204c9f6485477f608882a614451344e851238d9f05144d7223939739107cc66310a2190a9c5121df82a6398a9c50a9c2a6144877e107837a204477f144877e11d82a622f85960a985120de86de204c1be9bf477f14482a61df846a018881246da4828f480ee823477f0a985121df881311aa9c51dfc97a204451314487de01883069fa877e01597a633c8ada30d8d9669b82d66894adb0c187de9faa15e2b68b7a46b99e605c9ae533cc2a614486e52b6c48a2d3878a2b645131df82a601585128d68a3e9628dba33c45133bd85122a74dbb14496363e3816e7649d760b69dd11dfc77e0c187de413877e1f78dba399978536ec06265384211dfc0560a98c9611a8ef62a791ea5d986c61df89f605b80625c88dfe6539de90a9cdba28482a636e8e5e1f780628a98c370c187de9fa9ae67e39eca3658c3536ec2a636e925a9268e6310e8e61496c2a636e8fd6399c442398df8e804839e8404dbb36e8b252dee0f65ad9fd10c1c3067e3a69683e47df2de87de7e34dbb0a98422398a48236e8cb1398cb7a55b9e8138ed5e221895d50a9c4820a98b260158c9658d8ef50a9c2a611b4b576299d91284cb562848e6638e964d284d64238f96590a9c4820158c960a99d9275d9df60b88b250a9c0563258c2246d924e49682a67f7a21a7c8809229e95725e342a730891b62849fd27c5a06688080922d88a7a5e38e320a94a1330887fe284962694ba2c6584885a57f4a131ff8e3e398886e28690363aa8752284a76a7f5525b30891b6578925a7f49f16819a2020248a7a5e38e2e8828b620a9525b218884a575a846576524f0158c9647fc16e5d951eb7f7a21a0b89f21056c15a5c04a1f2879eca729831283e40df03799f546ccbca) (ReplayFast.packedGroup 2 0xe4c39287541070f781565d18106205440b03782e60df83de11d4057037837e0b983de015846d0e4e20a0e9a065015c2e6015837e03783de02a83923218d2ea098a2a28f8aee2f0a45e0558152073865e3a9439325e80de0b9837e0f79c0ea0985920e0437f0df96360b9437f03782e6))) (ReplayFast.packedGroup 1 0x1076519609037c9b6339891a6b74053014805703782e60df83de11b80de0df80560b983de9f68aee9f38ece10281068f4a6ce2659d41)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,23523794952),(1,22181617672),(2,61437099),(3,201515),(16,105667),(20,67223612),(21,34418524732),(25,9024343213699237),(33,28507736741),(38,8670640303837831),(41,8387167218390671),(53,7895894081202784),(55,2310320030666225720),(56,102537),(57,220001),(60,17209723298955),(62,8812358572575),(63,16380916741775),(65,26876596233),(67,27702433451),(73,7261745785114639),(75,55399466),(76,3500961729889246852),(78,917894696594268122326148),(85,27694546063),(86,8385998039316527),(88,4006951489216797867),(98,16236883769393),(99,16518620176438),(102,12252775786643),(104,17143954770068),(105,17273063298706),(106,8050397425685),(109,7507628783387807),(111,25954172462),(113,93843),(116,6838365632402564),(120,4042028999159365678),(121,28506630153),(122,33752995002),(127,49888915),(128,1912738515754624294532),(130,6838640511356036),(131,32275028708),(135,7825389254170250),(137,8777497072464008),(138,21381065870),(139,16593262585521),(140,4042416295539687455),(141,25543126158),(142,13078081645710),(148,114368),(153,32274502315),(154,4402421075440597034),(156,2021311946117892623),(162,62743211),(163,20079519484420),(165,32808988850),(167,4041993188775329849),(168,10351222040580135),(169,7895481351182912),(170,10351222039006726),(171,10351222040579590),(172,3501244099297088644),(176,24473325190),(177,17074703650469),(178,30915776134),(179,30917873286),(180,1182883606523214594607),(187,5992631518650888),(191,8175442374248489),(193,8174891275679785),(197,2180036227688785266697),(198,15969260966460),(203,34424848513),(206,25010198154),(207,31455796395),(208,31452649098),(209,31455794826),(210,15147331848357),(224,33349025921),(225,4493798471515860135),(226,2069753493730019549760),(227,20218437193225),(228,8386960095737903),(230,27694550671),(232,114353),(235,8740318607605800),(240,4475043132611002398),(241,5444222898795205134),(271,65073192),(279,16593262588081),(281,8316176096614425),(284,62223531),(286,116901),(289,8354875116201114),(290,17074704732902),(291,125605),(292,16522773062168),(294,4088545416614408),(296,33604335251),(299,1211226789076650370363554),(300,16655125669522),(320,59853444),(321,33604335282),(323,77449),(325,10915890115400217),(327,6485353944873001),(329,15418982476942),(331,34558303981),(333,13081444705446),(334,4636503600351501995),(335,14525359287986),(336,7894105623395871),(337,8140671397224086),(340,33333740089),(342,7893822558208569),(347,14035033555513),(350,70217),(351,28506688165),(352,5318266220830557223),(353,34418833619),(360,31193928328),(363,4618383304041723963),(364,11056491107474970),(372,25550480554),(373,7826077120026250),(377,1182384329753501452801156),(383,7894105623396927),(385,7050093563248137),(387,12806291751487),(393,22831664503364),(395,12805218008616),(398,1145039672863143739874978),(423,25549692993),(424,4402422453604756033),(427,33347719880),(429,8313696806793753),(430,62217387),(431,17622162819200),(438,62246604),(449,31858448010),(450,23659614268),(451,8741144871633484),(452,8599858837792901),(453,16798347274957),(454,16864779538629),(455,28507738309),(457,16040144767620),(458,29976774736),(459,2310319754713010736),(467,8847113526531722),(468,203559),(471,27432946341),(474,59853461),(475,17073763356869),(476,15420595692113),(477,26882675334),(481,16513910227480),(485,31191304328),(486,33081648827),(488,52260007),(493,32408182470),(494,8388127270444164),(495,16449637537418),(497,2292234987869616190),(499,1611509854265965989365822),(500,4403689086428172319),(501,13412679838374474),(502,4620000817442748977),(503,16106311741099),(512,14250881662618),(513,22962928652814),(514,15285302949018),(515,22969371628079),(516,7894515398779456),(517,31998186694),(518,27836124302),(519,31998186638),(520,31998184590),(521,62490254),(524,30115987520),(527,17142340198025),(529,4331351124728128058),(538,1990149273418728523207224),(542,4331810379952923802),(544,4494080980374083237),(550,11970670340647492),(551,44593094221),(552,11970670340647444),(553,25682597543),(554,32805067465),(555,4475466719465619486),(556,127701),(557,16796599290004),(558,2003119356790968836),(559,31871047845),(562,188203),(563,8811378329098372),(585,33344825433),(586,4406372997044809),(587,17618139180719),(595,4257883331314898969),(596,1182883747329690074159),(597,115329),(598,1163698193149439382459524),(600,52514441),(601,114340),(626,16240656584764),(629,12393708111573072),(630,67224269),(631,4403832719413408364),(632,8808968439280789),(638,3842321375841801),(639,34418833609),(640,59095256),(641,4313760521921071278),(642,67224284),(643,67224280),(646,12886153900104750),(647,8174890999904297),(648,17212533995162),(649,7011619336587609122),(657,51207214),(671,199463),(672,15420593603148),(674,4041989545300885567),(675,7825802244218023),(679,8175441031493673),(688,62740135),(693,52500105),(694,99982),(696,2282504773095641423002),(698,28642218644),(709,12806296000167),(710,213845),(711,26222838336),(713,30115168808),(719,4256613390003505724),(722,6202630720205321),(723,33349030600),(724,8742243837465118),(733,17625654577801),(734,33481132169),(738,6837817086647940),(740,8176261616931388),(751,63036108),(753,115413),(754,33344815233),(757,7895478943669856),(758,108180),(760,1792709036090150429828),(762,15420027607576),(763,25546276491),(764,44912271),(772,1035021001272032513545),(773,32275012782),(774,14179598614031),(778,31729223835),(781,32274499755),(784,15418973039758),(790,8316179056719928),(797,1145039672581669839275170),(814,8174891275718697),(816,8319468705964581),(817,8313700577473049),(821,16587612308639),(824,1025256141130255059465),(826,15420056732232),(827,15696548432516),(828,53835412),(829,23801450149),(830,14045636743177),(832,32670840503),(844,63822540),(845,30115970078),(851,4295746323644473904),(852,14592988457017),(854,8811378329097365),(855,15421658409025),(871,17625670340792),(875,55939717),(893,8174891275690025),(894,32274499747),(896,3429221338489839143),(897,13449243308649534),(898,13449243308645438),(899,2143142813759340562441),(900,6885977045511994415),(910,7895343912222760),(918,33344782888),(919,17074701303937),(930,31860293291),(932,12113708087344),(934,62236869),(935,32274502821),(936,31721608356),(938,203625),(940,8741764418586772),(941,4511425704490522266),(942,34425121463),(943,1792762621682010100868),(944,32260022326),(945,219921),(946,221969),(948,24060665864),(949,16522789576800),(950,15830356938374),(951,17209454057099),(952,23376050819604),(953,20285677914628),(954,16315023723145),(955,33336422967),(956,41483304),(957,8174203805136937),(958,22280832846357),(960,2292234983697579068),(961,30659676804),(963,6363594879814129756),(964,4477021452532756),(965,196477),(966,3320429339207553550),(968,217901),(970,211759),(971,7659993914521963534),(973,8811378329094810),(974,49114783),(975,215893),(976,1182883750152150728217),(977,196407),(978,6764280925683775),(979,8385584908786236),(980,2995182453471332872),(981,211771),(982,163623),(983,208751),(984,222017),(985,605636533943530016765972),(987,53561999),(988,16232307778057),(989,48318100),(990,207685),(991,166693),(992,2256065247200976952),(994,5444822202293444137),(995,6485353930192937),(996,23666968656),(997,213837),(998,217933),(999,219981),(1000,211791),(1001,71305),(1002,217935),(1006,32271349952),(1008,8174884146418224),(1009,16386971722300),(1010,10875023180318),(1011,29976777892),(1012,30106255993),(1013,15418978271790),(1014,15420027607592),(1015,65389249),(1020,6768205724679711),(1021,13218598908457),(1022,199535),(1023,208745),(1024,213885),(1025,215929),(1026,8812409389685402),(1029,16312468332715),(1030,17694254537417),(1032,201581),(1033,4186038148366626847),(1035,3501596492101915268),(1038,65397473),(1039,67224277),(1042,217969),(1043,33483510409),(1045,15971963998856),(1046,67236577),(1048,566865534806481813436712090),(1049,13449243308617247),(1052,53304491),(1053,4439367835568378503),(1054,6836922118378628),(1055,24469094966),(1056,8777707397673143),(1057,17345856024),(1059,32271055984),(1060,13081847623334),(1065,605636479971047367548990),(1066,33484286612),(1068,4006951489216804523),(1071,17063669198873),(1072,16520375738904),(1074,25305976983629),(1075,26889182217),(1076,4638090546487853232),(1077,8777498551751361),(1078,13378805576280653),(1081,8385998045109290),(1082,1182775522678407211540),(1083,62773993),(1085,17072528879640),(1089,9023586195264049),(1091,15835324567191),(1093,4477020377225776),(1095,4477020381945421),(1097,30256757919),(1098,31870785713),(1099,6556962062936210),(1100,6802770558262922),(1101,25684432527),(1103,17142341012676),(1104,61971139),(1105,23380213668425),(1108,26218151055),(1109,17209721459866),(1110,16520107311697),(1114,8177300461883913),(1115,2143141754107294929433),(1117,32275024558),(1118,27430812748),(1119,17072528867352),(1120,8741138681085982),(1123,2021525393510518287),(1124,33483506381),(1125,25795264552),(1127,17209454072986),(1129,4367733418490394670),(1130,16246161098813),(1131,28362481289),(1134,17075377132181),(1135,17058161259048),(1137,596127003011600776453160),(1138,64073941),(1139,33479309505),(1140,2255782325351905339),(1141,4620287241299982344),(1143,17138179475592),(1144,31734471363),(1148,17068247773736),(1154,1792636978496113550468),(1160,2365586930112693301290),(1164,58818718),(1165,2292234983697578009),(1166,4492776197492399778),(1168,16241448507452),(1170,28507678796),(1173,24469072936),(1175,12806295944744),(1176,3969724634148972676),(1177,4330925603913224212),(1179,4330925603086679060),(1180,30254925989),(1183,8742243828552232),(1184,26884979721),(1186,32407133901),(1193,12393711334111312),(1195,12805221465750),(1196,17072546218113),(1197,6485626675287065),(1199,11978420804638),(1212,27702418575),(1221,11688991352199753),(1225,3501490389229839492),(1228,67224223),(1229,32405553823),(1231,12804812246148),(1235,8531211577286306),(1236,2199312553989791882374),(1240,15490524221588),(1242,5985186402595539005),(1243,12117488454693),(1249,8601228251555948),(1268,6204154121833508),(1273,9023509438744704),(1300,12668050688056),(1301,31457640107),(1302,17142341012616),(1306,3716533966312591390),(1307,16589230017707),(1308,2180901626364667392041),(1309,17625670340807),(1310,4042487016464622144),(1312,4475464934907494443),(1313,6415534148846143),(1316,9023791705710767),(1318,7894105639665727),(1319,2180830838715845283972),(1322,122051),(1325,17615853013120),(1326,4006951489215751851),(1327,12875286273671),(1330,8596684685730341),(1331,17209580414122),(1333,16383072345223),(1345,16386434642598),(1350,8777844433973413),(1362,6204151678650900),(1363,6204150064892424),(1364,3537026248799969317),(1371,6204154114495013),(1373,50420785),(1375,15421667344980),(1377,4367980190407951522),(1381,15418966442008),(1382,2253823276285522374697),(1384,62740111),(1385,32526367),(1386,7929841251599519),(1387,4619860081033377833),(1389,3320497155124253221),(1390,2996169749554024996),(1392,7472847048200788),(1395,4187235246230278225),(1403,8319477591625788),(1406,32271073409),(1408,2291003655048931594271),(1411,4185540683907758128),(1413,1173364179025562400248416),(1420,8811584084089498),(1421,73353),(1422,14179598656111),(1423,34559082609),(1425,1700095637231528856072),(1428,16518478102040),(1429,17625670340791),(1432,4257177645632221737),(1433,5992632336807950),(1434,14035445930536),(1435,15410509939224),(1436,48053823),(1438,27296102066),(1441,8172134153097769),(1443,30115938369),(1444,6777820217000372809),(1445,4042275347587439168),(1446,9023440718200892),(1448,64072388),(1450,12044182262280),(1455,3464895261824546335),(1456,53294228),(1457,2365583548558642293256),(1458,3396511158398372583984),(1463,7259959078181903),(1466,2165640512876349956),(1467,2364179410627099641865),(1468,4042416647720444480),(1469,4042485216860192271),(1471,8316591373581372),(1473,17069842162285),(1474,4477021452532792),(1475,24607800986),(1476,15489719164551),(1481,17622439400078),(1482,7261192129387584),(1483,15417624265270),(1487,17625670340759),(1489,12185803234954),(1490,24206461153357),(1493,27413485633),(1501,18423023689),(1502,31733932196),(1505,17072540680750),(1506,16799417866388),(1511,1145039491980287370429602),(1512,8777708607991991),(1513,39654020),(1523,63036135),(1525,28642218681),(1527,1211226788970686950502562),(1528,4331810036355540122),(1529,605636534121103834003544),(1550,13080368858766),(1558,9024342813429424),(1566,104585),(1578,4186354674855645225),(1585,17143959761079),(1587,65915578),(1590,24473327271),(1599,300138674135202012910626620570),(1600,6907421035614729),(1601,8174203790447113),(1602,12885122160547343),(1605,45944847),(1606,8175440755718185),(1608,24983663625),(1609,17625656937092),(1612,104583),(1615,23395376774),(1617,33067529),(1618,4185541234463371824),(1619,37556868),(1622,9055672137183280),(1624,16383069216415),(1631,32405564097),(1632,2310319543990647855),(1633,14680696061730893),(1634,13753576094248),(1635,13769681941001),(1636,21239480862),(1637,14179599138319),(1638,32265787928),(1641,26267918565943),(1642,8601641915870372),(1643,17144083741872),(1644,16522792720992),(1645,30254925972),(1647,33350342356),(1648,6633810856246811184),(1649,605618033157360290394649),(1651,24206461151824),(1652,7226772282758794),(1653,4475043136369098810),(1654,33752183979),(1656,3357093644141876775),(1659,17624583206575),(1660,63824109),(1662,4295601049061874729),(1663,181069),(1664,8811378329097375),(1665,2291077966644354498072),(1667,7895056138907657),(1668,7985977137737),(1672,25010198181),(1674,16240656556092),(1675,2199346890149040528927),(1677,58820127),(1678,4295746323640275024),(1680,2310249455769659924),(1682,63036099),(1684,7191377029119000),(1686,13769681940489),(1687,4617535428350986761),(1689,4041782089664217151),(1690,59091651),(1693,8777707397673111),(1694,7472846499752457),(1696,4294230028402379918),(1697,3848456388753740832845),(1698,53565077),(1699,2069861580121076435520),(1700,16241463449680),(1701,16591505153694),(1704,15285306875051),(1705,13378666515169851),(1706,67224201),(1707,1034911610859244756489),(1708,17280044462228),(1709,31863181509),(1711,8315216171399176),(1713,32274994855),(1714,12991844585877581),(1716,8741420821203092),(1717,619755115091779163965114895),(1720,17694253765350),(1723,43862665),(1734,1611509854371519105632318),(1737,62212745),(1739,4477021459884564),(1740,25684435627),(1742,29175936695),(1744,28506649177),(1753,32125834919),(1765,1034912034653197847055),(1767,6768202503454263),(1768,8139638313653380),(1776,29576481434),(1779,31318429318),(1782,8530729332989095),(1786,2198483185216870440456),(1796,29581473451),(1805,18274600968),(1812,13760165368344),(1819,48062111),(1827,3536812811076276778),(1841,32002907853),(1845,211839),(1867,17074301002407),(1870,31855302282),(1871,9024343485289144),(1925,21238940184),(1926,33349031657),(1927,23395376777),(1938,4402421487757457456),(1942,57767445),(1943,4438028557263656598),(1948,1182775522676794748948),(1961,17075376610004),(1971,6697148184820784),(2029,6486041415426089),(2030,1211226897445001601048738),(2047,14043917932164),(2061,8316592448919611),(2103,17074704732876),(2115,13219145482298),(2137,8315216172996622),(2139,25811286080),(2150,2180901626505864466473),(2154,24459406888),(2163,22831664503370),(2186,8601228253128764),(2194,8811378329097355),(2197,53565093),(2201,16589229743758),(2202,9023165829276271),(2215,17072545414264),(2216,49888918),(2217,63012913),(2218,13238136269205017),(2219,25550470806),(2220,8742592823282888),(2222,16247378778820),(2225,31998186126),(2226,16385488818830),(2229,22827235056196),(2230,6886012574027243039),(2231,13353362459780),(2233,8847113526539938),(2234,2125489689979423114394),(2235,2217922837779799710874),(2236,33734350474),(2237,41757838),(2238,33483506396),(2240,16864778488455),(2241,3027305320353377849926),(2243,17205419667098),(2246,53310635),(2247,101029),(2249,109210),(2251,14937676148390),(2253,17625656948407),(2255,6849983638756688443),(2256,4511425704497862283),(2257,119461),(2259,25550483114),(2261,8777776389260450),(2262,32274502889),(2263,8671741968469127),(2265,16524545215688),(2266,8777913827689634),(2267,2365587066995849880141),(2269,62232689),(2270,13378874296015425),(2271,3429327449847837839),(2272,16524007018663),(2273,50687647),(2274,13288006053552),(2277,57750549),(2279,17623919970432),(2280,32941109914),(2282,4510367900752231578),(2285,8742039296493716),(2286,29712021170),(2287,109243),(2288,25144671894),(2290,25146769038),(2292,27694538377),(2293,217903),(2294,196399),(2295,196465),(2296,2364142396675182580260),(2299,32797451427),(2300,310057506563106747073982512),(2302,16589230805679),(2304,26268053304887),(2305,53565060),(2309,59093197),(2310,195405),(2313,26130613836347),(2314,70278),(2316,25144671886),(2317,128660),(2318,51712646),(2319,27690344073),(2320,59095241),(2321,115401),(2322,67224265),(2324,59087561),(2325,115416),(2326,127713),(2327,31998188230),(2328,4349753514347820698),(2329,56966798),(2330,52499078),(2331,13449243309435966),(2332,26267918594622),(2333,6836922120737924),(2334,17075377129621),(2336,52502153),(2337,27836100238),(2339,32946379498),(2340,27836125838),(2341,53579913),(2344,8387785286819466),(2345,33737497771),(2346,17625667178168),(2347,13449243306260015),(2348,26881102468),(2349,26895258246),(2351,53550724),(2352,3898583210733932676),(2353,605618033157360828066372),(2354,30655221957),(2355,2254760660663847146026),(2356,6777925769841639991),(2357,8601227446249580),(2359,6795940444041697372),(2362,16383072373902),(2363,13449243309407287),(2364,7226149638835332),(2367,17213353486002),(2368,31998186697),(2369,23381431069204),(2370,32946117297),(2371,8495682662785199),(2372,4493411031109430934),(2373,6777926182836940856),(2374,9023786601771183),(2375,8777846040658616),(2377,4187377981426866377),(2378,85641),(2380,61430955),(2381,16317308572358),(2382,9023791841501359),(2383,17143949522615),(2384,32274470565),(2385,32122949258),(2389,3500820990655270020),(2392,4294124750027431051),(2393,6777926045398510136),(2396,34418833607),(2397,12875286273702),(2398,2310319755110411801),(2400,2310249386641485844),(2401,15414401744921),(2403,6697905175475338),(2404,14522127028359),(2405,33344797816),(2407,15489718126728),(2408,24469107319),(2409,15973171958408),(2411,15350127750318),(2412,30113610810),(2413,15417631883318),(2414,605636479231831417322551),(2418,16522780663904),(2421,4439649723683007655),(2422,15696548432533),(2423,13357122403989),(2424,30106254432),(2427,131297),(2429,15418161164858),(2431,2310249382204698132),(2432,57767572),(2433,57747603),(2434,25005979706),(2436,59078292),(2439,29581459094),(2440,57753236),(2443,17075377134292),(2445,25550470798),(2446,17205822317727),(2447,17280321821380),(2448,17618139177119),(2449,53821076),(2450,27694538374),(2451,6849983638758520891),(2452,7507628377325204),(2453,12117460678191),(2454,3176525669672703001),(2455,27836095623),(2456,29712021162),(2457,12664283625497),(2458,45700773),(2459,3735817413582200452),(2460,12393710260367437),(2462,16520080302616),(2464,109215),(2465,8175853869495859),(2466,62212740),(2467,16243344099390),(2468,30917873295),(2469,6203733590430247),(2470,4619860497108357181),(2472,62741675),(2473,15966585571432),(2476,4185825804378198565),(2477,4185825808144715817),(2478,13449243308357151),(2479,15417631861784),(2480,25952075406),(2481,9024343484254936),(2482,41483361),(2483,32407133898),(2487,14589760940062),(2488,31856088719),(2490,2254762350482360162346),(2492,5372203513187933706),(2494,2374846651325789080742),(2495,58801192),(2496,14177456166025),(2497,8495751656227521),(2498,41753735),(2502,8671741968487078),(2504,49903267),(2505,57775764),(2510,10351427123695119),(2511,27690344070),(2514,63292097),(2517,31858449579),(2519,27020186634756),(2520,29978878017),(2525,7894097972984344),(2526,25550476436),(2527,8809174864835733),(2530,188269),(2535,6633810581361039913),(2536,3465319681634631223),(2537,10351839440555529),(2538,15418974074944),(2541,7258854982958095),(2542,15421642156063),(2543,53565065),(2544,25549422234),(2546,10562741398691887),(2548,4185192348241666089),(2549,16592450979976),(2550,30915776137),(2551,10633247850257934),(2552,583809385710531906607334554),(2553,59853449),(2556,31998188233),(2560,1163494918183321801921668),(2562,529875341137587553456132),(2564,1903154712806092987422),(2565,3717099046569794590),(2567,3465313213546520095),(2569,24473325199),(2570,16387099433670),(2571,4476028847214118953),(2572,13449174319686254),(2573,1140123200426475392943258),(2574,32125836455),(2575,8385998717784711),(2576,9023441791942712),(2577,31998188174),(2578,28368792755),(2579,30917873289),(2581,3718016174550978624),(2584,8670293209736358),(2585,13287603134639),(2588,7893827530813993),(2589,17694253765287),(2590,2365369490687534592009),(2592,9018486449797681),(2595,14252499100335),(2599,61164169),(2600,31320530087),(2601,32246120984),(2603,48848043),(2605,17625668504248),(2606,120485),(2607,25009408650),(2608,48846501),(2609,27694540431),(2610,121509),(2612,8739484290003465),(2613,4620463863129805496),(2616,7049665919332873),(2617,26889461768),(2618,25010984591),(2619,17074301029576),(2620,49888910),(2622,8388132646501514),(2623,16318107055770),(2624,34410426031),(2626,33737496202),(2627,59063956),(2628,11356987494953),(2629,32128199847),(2636,8736599300948510),(2638,17074676351528),(2639,3898195630326878342),(2641,104611),(2642,104643),(2644,4617889892538796553),(2647,9023439911321660),(2648,8808967501069978),(2649,49901215),(2652,32405560001),(2653,17618139181215),(2654,25953136303),(2655,6803665254698661),(2657,28672830777876),(2658,27694548623),(2661,4511953608862430379),(2664,9023997977327673),(2665,8527906587098770),(2666,16655125669509),(2672,25549696675),(2673,30110407720),(2675,3483510826905657386),(2678,27832180383),(2679,16589230792351),(2687,12805202015278)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32759,get4 s32759 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32759 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2748ada52a9142454814a32096ad34dca5228d8bb6450a94920cc58a12c423300c929608c914900cc03243890fe34d903a20c50ff09690e300c90e220c903a09890fd628c7567454d37095921920cca5228d8bb600ca94a4788832a5291e2098968d202c3727ba46f332194a900ccfde1bc803201089ea008803e07b880a274811900cc032a5289d205281fa01084762008fde1bcda3634d414b01086ee1bca2ba321a82900cc02200f811a1bb8042274a2ba01089ea294803e28d80322f08bb6274969a39b8ada05296af07ba642202569b0108c0652a568b628969a80c8362853548b1ac9325186c7ae12187f5185c61652296ae1879689185c61a185a81d186d4da18694c106dc1ee200804206d4f0f3c086a65c249a724489a63c341ff07f8132a3c58af339a5790fee34e125858e0fe8535179c3321794c5f10c8c5e5ec58a70db835681aa076351a039628d69a0d4836e83047831de87822425827a5798267da83627b058270d6837283058137749df63519e01601c84e2109825600dffa0b79d490e7c39e79d83aa759439f0ed839e75a57fb89aa1528a38c6e89d54c7531a12a84e8c2e84f54c75318c5230ea145531d4c684b57b368e8c4a318a27d317cc3e31ba26d311cc46317a27d3d4d9069f48f5270d438b56083895ebc36275a57ab0f484754add072172919d119d2b6119836299954cb8419f26a2b94c95e6e8ae3a8434b8c7834959dcdb693b8e0a3b08bd259d56f704896f5456d94e9c24bdf2f793451dcd15a1dc565b2c098e5395d65a3955773a7097715e4c0c2a39578f07e85dd1dcc772634885a643577f39b80515dcc2b2a00576f5108f12506576708f8b512c5c44a2f4945d033c55e033829a0389cd27158b16a45a8266fa575b7f19c760c29e995cee7f292c4f0f2e58f0e99c5723314a0f91f1cce61f1570313b81921384d27349894aa354633699862a18c96755bbe48210a56db0b69c49036e83e03656b77d7a1be0c29d51124c49250a55a769995a618a969d387d6b638797f926ac9aa26992494dcc25a4dc56d72ce8cb15b2c25a42156bb09693954d5c25a4d54e370918e355add2765fb55936599567096944554cd532096a58554cd59250c511754c9116559565b08f855958bd326888562b0969399589cde275655f397d97f1453d14e5e455a718f9a650b5c2d657ca9525bb547f569947d512cd16386a5813fdcff6512561b250a4c10b5d5f271282d671d55f372fa9527ba50775e9907603455e799895cb17484ba980559309392e955ac24e4bb4f473458db63868ce6937a565145c51618f8f4693b514f5e68e1a5e54e57395914e3908e2a55a558f1ae87f5562cb663024e37562956a38d9559209c65216590928d382b66b1a53e2fc8336209a355562ce4e388955d3f2cfcaa4c4f8b656a191384cf8a8f68e11560c86ea1555730a0a3ed391c9f297d980a388980d38bce2e3918e2e38897ad398c66239854c7309a13143dc28228e82762978d121384e2f5ec8e2e5ea508727c908643d4e13347863e38454af3889761468c66a081a34e8f284968df513ba68a1913b7c8d63b7455b44e91a1124cc22124429f156829d4f4c7b267451c701d9925443c9168c14fb72b191c515ac56a3ed40df38680dd2a1ce1a2a1472f38a872d0e6c3de0e648fb23e910d335c7ee6ad4a632988cd5498e6024984d673599fb9471cc264714f8b18f8f894dbd36e4f44133051804204c548f1658381517ce4e5b253fb1b586e21658e794e2d81238d9801015c056842532738580550b4cd160b452e711686c14b1cc0665852bb21298352b9cae632c44170f9841632a4eaf1828ead4a1c2564e252773938e226014f57794a122225a1493c9c29a0ca9f853c7c25650c495f620825a4ee45b30ca8ba20dd8f1e3c98f563e785b2257a1cd496c86e2189815493d9fe227471324e87113b7c8d2175a4a63b7524708f94e147fe00a0b79d5d47ac2564f551b709593f546cd8ea38798dd468d43a44e94463879449453d14e5584e57555955a386955d394ce52513460f1838e55462d6524ef514f5598e1e555513b44e944e38a943d44ece1a39094412cdc9b62cd4ff33fc9445449cb9a2e8951d417c2424fc4ad72b5803291a4ad791a8ad6004802e0259079414d3b239a93b53fdd2ee03e93f93fcd2ea03e93f53edcff615797593d9d37a90093593b3e4768a84eaf18d86325234ea7517823e4bf4e57395a7a25d84e573fc8e553a5d37a18d92c9399cd1a9594e6307f9325395db9e52b4dbb09592c52f7cbde5014d9709282564b84d2f63ea4526304d074788c8252a4bbb909a41a2274b5709594452d1c2564ba4b3726e92492bbc2564b64a872468ce626d8f65284cff647c497b68192c925bc256785477f27191251c8c9c69198a011c0c4aa0664593095824a4ae452b095824a4b9440b1028821144c23e51744131049bf9107d82a2169841104dbe60b89be1102c81e236896e280437f03080ca4f542e7a349319) (ReplayFast.packedGroup 6 0x3c58ec26ce94d217c80dd3c5c56662b97d297f46475569972190c18e8a88ad615981be1b386ca10e9ca118dc23e1888fde50e944250f89c618da6022f1941a4e389b633985f29ae8f1699346370678bc65db864619086364d18ec2a5e938d16cc43a16c4ed7193a34d188ced618897f11bbd32686446231888ed64a386ee194a5caa76a3c207f8b1e50a88e2240806201e8a5a59087925e446ef3b586221bb866297246ef5fba5ca6578ed617c9326188928e07b88022c7992e2ee990d188d95e3b5971610e98be55198d25fba8ae17c86221bb58d319584764fe58bf08f942962ec31282058b74c9a0795fcc18e97257df08580f1150c24e15057d379694d11bbc32a1bba05d254c83666088c6254579f04b979e0d4834e689579f6b9835a6854b3f7f29cee874a1da27ea1dd09ade4a09a83562cfa1f54e4d39217c94455dfd96617c97f120cc1fa07c88315dcc072084900a233537f12584e14bed2fa032937d5d6c37e0b956db8618d4688556bf0d8a0155abd6be5aba1395afc3520dba0a9052c14a5af836288a994a83556bf80ba00e351a0215aec36271e56b7891a0820d8a1d95abc3628085093193858a8d3a97e424569b4c9a22d356c216356517f8819f160daa0f5421d08645f45e72df8a65008c022179568f0089771596c02299b4e630088e61220c02222044af00884ad0acc0220ac474f008874d256c022256507b00890793afc0223af55f300897dd56dc02263f4c770088c7518ec02218e42030088201561c022561523b008923956ac0228da520b008920904ec02204e4be30088be1359c022359551b00895a953fc02291d4b8b0088b8952ac0225e75473008a835418c022418545f008a7e14e2c02297741d300881d1082c0220825373008a6514d5c02293c5317008a35540bc02240b52bf008a2dd4acc0228b952af008a2e9299c022299404700880454a7cf964c540df03781da2a152972e49cf52f7cbde5104b0371493d62c093194a4c5763d1527749499722c198e1494cafe59647c726d87c548be4023c5a425489c4c2174521b0d4a6e9052e13a052a0e937eca3a37e52137069e760bc9ea1480c3724809cde0b69c69480c30a0b79fbd47bd51a1da51e37099cce0d6837271f86ba51c51537f59ffa0d8a5327de4e1f0d68e1d453d14e7d5835a82a514f0dc83627ac514b452830e56d514b7a082f67bb51438989ff60bda1ad449c5b6138511b5ad911a0c3831273a511b8f89f09330d11a7c68cc283e511b44683660dca139446df560db9ed943fc35270650e30d8a01938bce2e4534f331b6a8ed3c9df267d9836e7b94e4739195f13b3c5b61b546f31bc8ea13b1ceae5af94fd387c30a7244b1f044811620fc0223b347772c792764e2468723a8da10efc8d623d8da1033d75a03382f25b640cf73a82de7c2403f39b86e600f86863f780ce38790e1033ce6e1b98fde00f883e03385f24dc8e6e1b98fde20f85f203383be096931d0efce6e1b98fde033883e06f803e96b85fa096829a17c832a39b86e610c87764aba2f6047a8260ef9e763c99f723cc830a27d8ec6061477723888ee24181ca0708a8e947912e1dd93da032886e71850e35ae97f5387cfde5df85f2a2b8e6e1b98fde00f85fa03389ae58a8e2236d98262e38c963678cda37c908a735a4ee4d540cf00f883e033868520fc6ce01440cf078803e1b386c617e883e0338d379dd943120fcb3a0899d3e92a890620fa2f5033cd3617c974257180ce5f44beb2fa93e934dd79659280ce635403f193865e00f8fde341d3262ece5b217c95312c7ce1e5fd403f196864e19786ce1b18432a2b982600f8b1e7b08476325903a82d830e9bf4b1f196864e197847640ea5b20ca81e22b6c24e4af4a634498a61124e8a61244a635568b9e5494a5b2988a5a20d884a6434a63213886621d98f1296d92e21898f5294c2564464a4735f8e8128dc9f64a649eb295827e09d8a3a3a8a7062ed49db479887647b45af4c985ad1bdcb9a80d46f31b398251bbd326a73444725ca63d10dc02209fa555035e69a88840434c9a1e900fdf0a3e2835a816403366a8296a6a8501008c03e0089a6a00c968e4864033098803e2c74023a5280222948a364788bb634189d9008c03200f8022035922e48992124808ce63a0803200f92b22968a36344a27a218804108cdaca51740d70988041008c9ea52a9142321969a1bb86f6274958e00f80323a092b228d802214094b5010c03200f92b22968a3634492964a780d601092923a382322e6a29508cda4a010c03e08c89d200c9296035921a01086ee5a6a2ba29184361bc423300c803e4ac9296035921a2968a3634482324948ada2988a4611186f22ec8e821bba25e1f2a2791bcc03200f92b22968a363448d361bca15534dc0323a04bb300c803e4ac8a5a28d8d123a0a2952b6d25200c9296035929e00f92b22968a363448a524a48bb23a3a36d27aca5228d8bb6450414b351a14900fcd36008803e046804227a969a)) (q (ReplayFast.packedGroup 6 0x5619bdaa628cba1c891620929121056e31e11ea8ca28189ad022e97211b89c29058942451811697b80e223688d230889e63a8a6a63e48baa3358c82a0a815aa4387221df9772a31a64aa6293ee19d81ea022936e32e84f22b282aa3c28ffe2c48b921d58766722835a70c4b9356f960617b95d12c4cb925328a722c4415b11b80e205594420568a1e2e49579534c2fa75947fb1fe95d152bdcde0d89c7d519d98e6964c5b31694667a8837281354670d683627bf545f17399d9510d44285b85ea982544317d85f2843543f1669407199a34d4dad36a6859a3e0db9a254dad36a0d983726c1536b6da836a6b951d746a812e6da835e68942736799a6e09c9b613d7d1f21548a123d7514b6939a3e37a9a25451c9e603d821e234a415414d1d6414962675850533778dea7574f7f611885a60b4f5f15a90513cdc85a1bf936a4514c5f41c8c5ea3e4f334c58799040cf32040808e27989c63cd4eff3bf9735205d4062054f3741c85d6239946d3ccc08e41ca6a22074eff52980fa5d54eef0958ff5304c0ca5aa408f301808e102428f7079caa7019cba72c828e1d58f7e3be42e70b9a12d2d8c38e1fe885a0929465286c1b206b8045285c1c616647539ad914a1d492020be832279f476f12585991d4d2029ad9c260bd9c1510dc4361db8752707476f0da836e70a443772d9c3e0d99cfd0b9c3727b5408f301827e04081420ff83f60f48b6250f89c602382e65428a1a9d2876e7ed86ae166834610d849607e967a13a8a9a517476f30183d22d889c60b9950a286808e00081460ff8102271943e09f86ae0d181fa285a45e1db9471285ca1633e4a1b279a502967898626489963cd4a1750f89f24a081063cc8cae9a38e1618780fa57a42e702389c630183d250f8b6205183f6050810227c827e32aa53a37d8b721c18e1607e94d20baa5a6000928233e80fa0b9408f2718c060f48b6205183f6050810209f808e32aa53a2dc870639d81fa5348cba96982ea2f08aaa0e387fa2168b9217d961d1fed46209093010e3d5d221695d50bac7aa2eb945d023cc06542808e0ba83660da94c605f9cfd0bac08e51094c630183d254287fa0e382ea72d87530dc9ca50e3e1020dca1450bac2de013837a308a7a63048efe285a75d023cc060f48b62542944250f837a1fe8c220ba9c1e7b8808e2b3a5ee39d8c927b78b5a2f98c1240d82f21d49ec63bb82ad0bacc062d8950a51083fe0de87fa30894ae70a9f0e7c882ea0e38c123c28b5a3d79f1e2868c9237f9f29542c0625cea7bd52bc36e531817e70f54432d883d20fd944252b950a7a09e7a0db94c67a4550b5429f8e0dc94c67e7550b0d9836a7f694c7324a5ed52bdf9a7a383667f554432718c060f4943e2d881460fd814204089f209f8af632aa53a1c18e1607e94d232ea5a653194ae51087565809461534cb72534a4b62aaa7f22f054d307e89c609f94729ef54c72bd8cba96994ae51086fa1d5947257d54af705817e79e54435108cd67e454430d98cd67f3543f39a919232b8cb22dc943b2a58bc110dc1ae06c843550adfee7cd82de746476f1cf876d506c4b213a5407236a4552d8cc06731a25503acb6203aa6f14fbc0ee02a80454f1dafe6c0899d2b4c8dea1845e72b485e54ece1960f3a0454e3ccd2373482b50093ea20a93cd4dcd24a218883664a485332e8b2520ed75e52b975120bc25e20b93c220e93e120bc85220b93c54d1cec6185533f27b9a014b8c13241e52ab2189695357cd5e53a824e619528f70b815e75e524f0f483cea3c522f2e69531440c19a01150a72df83453e2cf8a429a1120d4a085429c36e5af4f8b877a05e0d5a0ed3c5c3460818ebd317cb7e0d04bdf2ab820d29dd4c63178c565ec49af9a285022a88ca91e1cc963268d9d1add3266e1464729d87562b1a809063c18e510463758ca415063c636063862218fc9c63ee463718d818f50f80de440818e18f8786190c6562c7463f06380de388938e18f8ec2900862a42da3d61e1910299181162c7811206b907a04c804606f811e04f8bde9f7463f19080dd063c0de18f818e1e1463f4fb80de388863e48b938d18fc0de1e180de99e93ee38889ae36d8d1e07e910219586464d1863e42989124e29372506464744081b6200941a501924e67346438e1878518dc2624ec40df1888956188863603786424b89102510943e063a90e546938e067862a2f1976d16cc5f216c46433f79439037cfde03786424aa99725559976647951a063922e5ff46430378bbe27186425568a62557951e36d86461598ec23c594d217c86b607681ba69095413c5e6026a28ed5191c9ba3d18bc65504643271818ea43a61e159a94664c807223881c2546938a4cf8a0e06f86ce1b2843a8038f8a0d8a0e9037cfde91480de637950a638818ea438566067a5fe2f198c9037c0c691489c63f7a5ee28088e219180de4aa9556546a2a28bd97fe06f86ce44d85f299540df3f789c691480c697b8a0223886462f186425579542) (ReplayFast.packedGroup 6 0x9148bbd281c43a767816e3e442bf0af9d9d27fc0360068119272c36279d49af26b83620d69f3526bdeaa0dca085269e7565e6492b4af8219245c94a41548df6a28219223cd4687648071eb8a651aac6aa4c9458316082ad1feca5e3cc464730e86451f3ce4e269423339382311a3c9b64a4466713391ed008c27e008463317392b5189c59e18c461f13c95a5181d27649f43fb19983f9179c9b63d1456f334945d14ac27e179441f0f791310acc27a0ac43773588d650c9cfbe3e686fe26ca2d50b4c32638c820240e82d10c9c24a095820227189fe03893320229a524a09d450b4d33214a4203385820210783260b48db68de85f62e8909a3c8845a0dd42d3107810239a856e0478202385808a91182d115ce7d61e58b3241842d307e89c608680727ff824a55894a254d82d2544441f27c8e16080861e03e811e2d1811e107861e181820227c8e1603e857215b811e184862606ea611189d40652c4607187856e07e89c68e5860515cc56e0478572047841d187ce6a047852915cc5fa8d3948515bc11e0808e6a38589f214a80fa107860a36e441f27c8e160808e6a14a80fa2d1841e2f185721a98f024b6441f0808e6a38589f214a80fa2f18b465c28aed090c9725334203047808a2f1924a39a820254895264b485f648d42030228bc64928e6a385820218789f210782423fc441f15b9709080c08a39a905d047c11e271a2fa91182024cd91ea1074203080811e9a093323859336107a4461f3a90e0678ce6941891a2c68f3e41b9096934a33e18197da3ce9769181cf122a1868e51242030479332385a90e01c89c68bea44602298e648f98b263b938a34585fa06b872204c965a5b49982630411f047a6824cc933610789c68be8b56a438e1602282020959421080c2020959111080c19e4e285fa46d89b22168ee21bf82566c6944d047e6824cc8e164cd841ea43807206789c68be808a08089160478ce69418b1a41b87fa06b86261819079189d0f6153a516294460701c819e4e2965a17e8f125d5892a189411f0809336107811ea4381ae01c89c68be87225968256442411fa43819e271a2fa02287220478605080c2021fec0ee1c8420308087fa271a2fa2f1941d1fed336095841d080d33238593361078256a4381ee022a32601c924a43c94264e294fe41e8d1617e811e91b90b606b8faa08088064ff47cf09593c919dc2564f746270959411181c60609593f1181cee23ec8fa22018256502441f271a2fa1819896271a2fa18181ee107a32661b441f271a2fa0228606610a44660a841ea43819e3b886fe3ef8f9a1894607a43819e271a2fa181867622387ce3c4944a17e854e43d93891f3c08a612a446181867633998321a7cba2684467707b86768c9987519de90e022a682492920e4e285fa91c90ae3e5889e613872203b813e286460707b86068c99871181d89e911982e3459332a43819e911808a3858f7e611922a26c8ee21bf938a17e87cd15ad83260b982a3c4981d151d54e70743f328485520fc91f1113c12e11383520d89b05113dae60d59b69103d9fa1039c2e74584170b89c5d103c3b20e99c4d0fcc56a4ed42b70ad96dd0afc35a75b42b7306a7b505fc0ba011408b46489c2a5ca41625080e2022817e24d857e04482b60de88de045a8ca8d187f611189960af877e5a383f2103a77e984440f510860e2cf43f31df808a9058936250817e15f89c2a3287f626584468d18116464a97203881120ad8c220fc8cf60f885de32894421838f5e85d43f326ba546177860e3e242bfa32a346045811209d88e223684160af80ba10383da26b42bf28693550adc27623888da285859a12d8116a32a34601182b202e84162b4417f022a41623888dea5c919230882b605f82be09f83320fc859a1db866615281160ac43f30228c22464a9720ad817e0af833209fa416236894203888e21138546519a61228680ba0f283f21a7454723888da984833209f81fa06c81ae28680ba0f283f26e884365618dc6288444f46489c2a5ca41602288da30882b605f81fa0af833609f894203888de27995a22fc83d2113946610d8bae1f9a5ee9be9061113c08a0af83fe0f4869d0afc112464a9720228c220ad817e50f81fa9058936270a5ee08682be3268c5a3d790f652f8a190afd192a5c808a30882b605f943e07ea41623889c22798ea22818bae2ea87e6199a9c215190610addc6ea4387221dfa5ee01c8b8a0f98a0505fe41625080e224da9722709442045817e272800a8c68a2e527417f044a972905894251080e21c1817e70a9c820d382aa729417f044808a1c1a4162508cd6464a97251080e251986060aa8f9205f844e2879eca7b3a8ee55b82b619e417f05fa0f21d687f90aacc9a97b415b2b78ae5022e41625080e2236a9722709192308a5ee11b811204591460568ea23e487e6320a82a2818c9202281fa3ce919e08686763718cba0aa827a0af8a19281c59a3d7945119dc7fa164884257642ab2ea8baea5c846e))) (q (q (ReplayFast.packedGroup 6 0x11a86ce1b4853a131846a1b4864a1a2c2c61b486ce8cb827611a84320e884c2424807614081fe28b8aa29bf908227c89c610f800a6ac80de3bc821a26392be2339712914872e0388465192c2763b095b21308b9a49592f62538e6114ec27614d8ec256c8b9a14e84e601f81fe495453b1368ab69f98cc64bd42af1ce864a14e856e0f483d60b1846a0de86ce1b4a8f235595322e682ae0388bce01880d21a2a1992f3cdba7bf82e27ef468b2528d6a6ec9bae02642af1a2851e48085f27bf82ae7a4464b15b83d214e86cea3c864a9bf4acfa42899d05fc8ee239888a05f4a17285a17d192c2c61b48f8e1b4864a285def60dca1ad192c2c619283720b69ff5192c6d21b3837a11a82c615b83d60f4853a285864a0458ace0029e1a355a8f236e9f327609f5a96580e20888576a2392de4b58bce55a4acfa3ca596034857615894be9af464b14787524809e1a002864a709815e75c464b167868a7a282af0bc9c2e7109be208884fe2b380920ab8f5a1924a1715b82c611a86d21cea4069ef80721d48b4e36b8eb11cec53a15b86ce0f4873914ec56e2858e7214e843d285c46a27c80de39c856e0f582c61b48a163f18f52450a7be0dc8b9a91492527d14dbb0bd830e7a48c267a549af26b96fd2d5e16659983722b74827316851e4808b8a48482f20d89e9115bda2a14fc53e0d883727ab453f827835a7d242c72d582c615b83de1b386d2209a8f211a8b9254ca6fe6bb993211ea34628a853e0b385f2424a5b1355e8f24234b570b1856e1b386d220980766bba31e0f2827a11a85023988aa29bf908e54c8b9a14f85f2111978e96c482715b83de0f288262d58ade057a52a2e24b570f283de0d6837276ca52a2d54b8b706836270f4adf5eba165209c6d20f2856e31682c60f786ce2098b122b78dba94aa6fe6af830a0579d75209c6d20b183de1b38af694a991a1cee8f29bf42c711a8e720b1a4522d383e21b486ce15ba52a27c80de0f783ca09ea8f21ce8afa5ad88262e683628129c9276b81de08892e9209dd4a0579e111cecb4e3f1453f8859cfe0c8a1850b1ce7215b86d21b3a52a11a89f203789e60f289c60b18b4e14f8c5a2fc8b1210f9706598453f64c827a01d847a4af8a2a08682ce130909214f85a363388cd0b1c9c60f7a8f264c846a27c80de27983e20f284328b289421cea31e01d847a0b185a2a4f88ce42498cd1cecbf21ce97062e28222859473b5489116558456f11a8bbe11a97ce1ce83dea32856e11a86ce1b48dba94a991a9bf8e722f19ea610f9916604473b11a9d2e2a5a38294a87ee1fc827a47788e623c873a21e81164af4647017830e191476b2ab876915bc3de0f883ca09e846a1b386d210c882627c8e7203797ce2efa8769149cc60388afa1f48dba3558e1e2f1856e0dfa8ca70e4d57355843d36ee6c208d81ca0b34d573bc8d561cbd30a1cb9301355c1de08f946a7534afb2c08b1e5d948270f783ca09e846a1b386d22bea6fe39e97ce54c85f296c8826174978e372a84ea32a35a3558dba0d6830e393c31271f4dbb36e832205e9ef536eced205b9be1355c7d238799167604afb0f786cea3c47d3812a1820d6a8ca7be456f34e8576158818e15ba6c239ea45273199f298b87d24bb92ce1cb92d51f4c7d22be9a2e5138ce65094afb5038ce64ff456f1e8937693a935e68ba8f24b0453b2fc811291489c209f853a1ae84729b883ca9808a0203888da23880ba286453b2fc8d5614ea74a11d83ca5eaa45209f86d20448116038856e0749e5e23a88fe3b780ba4af456f2fca452038827e044811627092620848a1a9648edd14ee74a11d83ca1b38bf209f8b1e1b4a45227c80de38589c236c899a15b821a14e819e2f18d3a2d380e2354875286a84e23368afa43a89b651f4d572f18d552becd3a2d48afa714959e3d09609355c6ce2fc827e2c7828a1b4a4529d289f20378e162708d3a11d8b4e5ea83ca3938dba0868ede067856e14e84e234e8b4e33680e26d0875286a926e355902641b95c2a61860536ec1fa0848db93b7c27e044811691489c2279821a26793d2280819203888da238817d393db3e6d18c266cd4bf39d28d3a2fc8d6697b86d22ef8c5a90189c601e807266da60236e4d679d28d3a2ef8ea290180f6271807a01c88de66da6020d18a2e29399be3598e3320c84e9359cbbe3a8a40601c9ad12fce74a1538d6627186d62ef8ea22378bf207e81f2084865a44b4dbb36e8009359e5ee1b3a9462d189c61538d3a35988de90180f607e821201e834666d8dbb28b9ad1359c9c69d2a5ee2ef8e1634e89f29108b4e5858b11306e0ba889835a7d84bf3704a8ad2e4ca6208f99992e2c9ae8774b570579c952d1d38aa434b3f665953a04a94a5058d0720584b3393583620dc9ebd2c4d14e57b45c323785c23b74aef4f6823e5444ae775b815e7074ad34c0823e51849bf34ca62d0d2c93626f83492a1d13aa68a18234fa18d294cb9a59a4a2341ca4a68d08339285e4462d34a13) (ReplayFast.packedGroup 6 0x8824223305887677ca1d60e482210eccc160ec88760ee835a75f9f2e0ea8223088a8150eeddaa81f82220eea8122cf43b30ec835a21da0a10ecc8767d343a7762835a76d439777f816e882437f00c8e7611d41e7055a98a2c741ab00c86ce1b482da3088e763268c8e3278e6e06aa66a02f83968c7879609d807612386065a890ce0df81e609ba5b254c832a33985f281d439709d80769bf826fa3c8b1e92f41ab99aa31e13da7e628a8a6a2ada7da06a860609ba04a813a046810a03a7dca05281587ca1d58e0237a971e5b996d2212a7f25be426f8c7826e0e5a182861a1767eca17e85ea18e2d78aca1ba87ca1d583a63be9e561308536678a1590e9cf6a3de8a2640a901e2e98cde2c243970d8a1c286783a6169a9fe5a741ab9f98a2a9f68ab628b83b218181aa0e59f7681d82f646f43978c783967f29fde7f39fe27f69fd20e987ca1d58d465b3971a5b8a7f2096884a4ce43970bd843ea71839610b41ab8c796b6880a1f2454a21e885a06a0e587caa7181aa5c6825a4d241ab8c7a1f215d932a9a1a16213081aa79943b39f98a2a9f68ab628b83b21a296b645485a613f8396a71868e15d86064ca468f5a9909259f468b0d8868a0d89fee801a0021698d460e986065a9468b0bd843ea718d460e5a24d0ece7e628aa7da2ad83b282a9f7e93382f610f43b39f98a2a9f68ab628b806a09d868a5ad915282ba0b213f83b237a96825c7902e2b6468b1a29f82822a0c60bd83b2a71468b3518dea56444f78c782861e584f670d86261a2868e7259c8a1d5848e7268d4637a98e51a3e31e0d89d1a7559d2a0e9875612396ce3519d591a2c4f68c7879673b9c8274092960e996ce351848e741462752b9ccd187dc6a716836271344f77529cfa0d89c9110be1e6223a1750fbd93227189290bcc62618797410b6c03211d42c78ab8bee53f407f296a2c61dc403300c846a1b3807e0bc82c60b6864a213886621c8d2d0b6c6ce00c807e0bc846a29682da213887649a8b1d0b6c46a0d742c711a82c60b6835f188825a06342db0b186ce00c807e11a8b9a0b642f3051880208d899692142dba3c924e0518a5a2c782829c889da37ea0350b1c07e1b3877d01fc03211a8e1601f8e721928bc60b1886621c82f20b6835e91489c2280890e0fb823e4f593de4f28b0233989b65f943ef54095164b3868e543435f2f1924a2cd83ee54a835e54843ef08f89c628089424f0435f2bf891a33997e50b6c46a01f864a00c887221982da91198b10bccb9a2e482db9148aed0b1c07e39c843e00c8bc611a864a21988722b48a129148bf2294961e492962213d85e501fe6fe0bc807e0b6a31e00c82c611a86ce1b49532a32847a2e68a2e28c8aa22ad835e0fb8a5a1dc873244f43ef01d8446274868a002a60207ea77d0d7e32e63142f311a8e790b6c46a423407f00c82c611a86d201f908e0d782f20b6435f5ea842d0b6c16e7779d860b69d950bccc2e10c835e0fb9e960bc9c4258d816e76243ef0f583ee1c5c16e2d5435f0d783720b69fde0f59f7510ccc5a10c83d60dca18910ccc5a0f59f0110bd6362094143026a42902bc742050881901fc46a2ef807e1ce82c611a86ce1b4a88e02b426705b99dd02bd0ee8d68b722da842e5e3a43e099407f11a908e00c82c61b386d22a78e7a37e97ce2ef953227485f296c81fa980a8fe1f981121fb8b7a286a6b630e99fa0fba65e302403301f80322aa8a3aa3280ae0b1846a1b38bbe2c784329bf8f522de8e7910cc6ce00c8a3a01f846a2ef8b1e2a9a8ca02b8b8e0b186d210c8e1639c864a28487160388b522bea6b52d4cef210f8d166d0894e31ea3f241190062d493024c396924c74b53076823e49b494f2d4823e2c040331b3894e01f846a2ed8b6a5e382c6083842e2ef89d267ca8ca1b496360998e722f18a027a9a32e00c494f01f846a30d426737e8bbe2c7a6fe54ca5b217c851d02bc26601f873a0b1846a1b38dfa5f38bbe43b9ae22c7a7f204487ee045842e362814e65380ae1e4426701f846a099473b11a97ce8d9472f6ca91be6de453b39c82af5f3848901fc2ae14e82c61b4807e01d85022a89141181e662181468b27482762c7860696ca03613084b200a9355181d226980407f1b382ae09d846a01f8b1e181922e42346071b486ce0ab853a01f82762c78606123a3461a2846a39ca45219280e22e6872e5a193d91cbc57642f468b860a1ba0d88dea81295320f4a45240980e2544916e4ba407f11a86d26668b9209d8e62493807e01a8465181c27611a86ce2c786062e6908e192c9f2037460754c8e729148605159c34628b8a4e00c453b0ab86d21b3846a159a31e49c8e7210f853a98489c6086847a12381f228c84e61a284b114ec276067807e07f92663bc44f7192853a0b1846a1598e7213d843d159c2769bf807639844f713ca31e34e856639e818e4c7932249c8b9a35487c613f84f67eb464b14e84f213082761b3807611e81fe28ca6fe98489c698184b114ec2c6)) (q (ReplayFast.packedGroup 6 0x233c38a200488f19ba6611cec46a1ce481f1cf88030389466000477f49696f11dcc86e212886233a972a8fe8a811dadf5e7a682fa712473f56094791ced196578461f32e8c860f58b121ce83120b8861d1cec6f61ce82fa2e29c291cede760d887151cbc2f60c89c151c5d5ba0c482e271646f77a49f560be9c3d1bae44a5d646df51586e11b4ca861a38362488a0b2350a0b51b3cde231399711a3c68ea10a1c634fa1b51a3c68e8a58d468a1468f3528d428a0460718192f91a2dcb67298de272f462f2df8b663a84607648a8e1176d63641e45ab02580450abce2a9d280dd08bc88621f822e32682ae34441ab2f6876a06a44e7280923106ac1aa1308bd906ac1aa263898a17885da0f3a66906ac62e04b84e613681aa0d884fe1819b2a8d19b6216a88ea23484da369872d16ac3220bd999e2589a6d06ac8ea23486068d18da618b812e21f9b1e2779b6a6f285aa60285f637799d606a9bd1139c60612384e518bc07609d8cf603d800aa3a8a2e9f9817d181c96a2639bc113fe31e13f45bb21f8e9a11345a72a8829514bc4b636944ff23988d21e4a89e1e3441f4c9a2350c7c4fe6d79b5a12140cf52d8f92319a6a5012e946033804a1b186d20c780724e2a40697b84960fdc4ba174431f033804a1b18bbe11a86ba9de80ce01286d297b805234c89fea32831e165a62e9a08bb10c7c58a506404b61e804a08582120c788de03386ca012a8ca088834fa5193890c7c04a0858212a3286e23a28fce5e784860d380520b6807292f831e9bf81be05d8a060d68ae50c7d43a0b6a6a60c783122b9434f01282162828e762ef42db151836614b404b0b68b72033a8ca34c8bc22a9804a107428f69583666c4404b16980ce0b684722dc8bc22a9978a2aa8a9629a8bbe1b68e8a1aea8ca8ee86e232099320128eda10a404b03da3ba04689c626883f632e804a8e1a6fd012ccba01286e239b854e0d3828e3b481762d2428f32e87961b88e6e0a392c69bf428f153834e1b88e164dc828ea3485ba86a81d679c428f060828d16ee8d233e8ce62189649169e7be0b6d87a0b6453759285f2571441f38c82190b6c9fe033a8ca5e7896616582da2a98d322efa62e2f0a682273848608881fa65f84950b6d932033a8ca0b684ea165858a15386da34c82ce12c978a9848bbe0d38cba324908652d434f4c792f64c393064c693123468ce62188f810b6e8ca0d3841e0b681d614bd0fe707434f14b834e07595490d3d54e0d39c8114bde2e0759c29107c3660d6a6590b6de2a0d49e25033c0ce2ef42cb1b580321b740cf033803240580ce00c82da1b5a8ca3f3979e10740cf97ba8ca34c86da64c82da13b86e644a878611a82ca1b7993201c811a00d84e2a69a42a033a42a9bfa5969ad8d3e3529599033c0ce9bf44ff13d84866be83526ae44f704b83526bd42db2a98d322ef8bc22dc8b6e2da82da01c8212085a47a473919e39b82ae23386e623d912a36a42db2a98bc22da8b720b699be21fa68227384f60888076086898223344f72a98bc20b699be2da8b6ea32a682259915607e903e125cbb201442db2d98b722ef86da39b8fde22c86e61b7912a11a9932a32a4aa0b290d61eda64a0ec89060b643b31b786e63f78daa23882db038a2f60b6a6fe9ac830e0c491e10b6c0e29bf80ce3d499fa27d839e07842af23488ea1ad812e36a83520d68c96a329a15088c2ae0b6822200c8c9239da3be0ec42af08882da3248e6e39d82ae2a980325e78fce34489be3328cce1fc97728ed86ca17483b30eca6fd0b6c03208882ae2ef8f921fba48e2da97ce0b6852e5e78fce5dc84f67a999b62baa2b212544f708882ae00c8f9214b8e7235d84979a9908e0eecc6e30e84950abc0320ab82220ee82da5e78fce1b584ee5dc899a13d98ce16f84e1125d0e6125a10113dc2da5f844970d69ee110be5964238afe9bf42af0ee8032088859610ba596423a6fe2bf82ae9a9442f16583ba08880321928a1214e894e9a943bb00c979e3f382220ee86d6107c4ee1388216084977212185be4e343bb00c82223248e761b283ba57983b39a98bb2287a6960eca4290eece769bf43b3027936d0e9c5be16e90090b6c7f22ef424704582d9088c0323a841e70859ad1029ca62666824666c4033079822202981aa00c86ce1b4847632689ae15b862e1c580ee787974620941e708880a607981aa00c86ce1b4a8f28e1813611d96361078c9a26b882649743972978dcd0dfd08e54c86f696c422302981e600c86ce9c8a6625e3a6022648dca4e2822209942db0448045099c81a207873e3238c0d088c0ee11d8c8ea3e40a700c86ce0a28222029a8f1088c0f600c8c5e079c37e06a80321b386d208882da39b81e6a3c839603da8ae07ea58ea2b83a6285a53228ba8ae03d83a28ef9ad2085826617543a79bfa596125a8710e5c71615b41e707992f1088c37e06a80321b38c9a1ae8bbe0798d56a3c8c160888bd60e583a60e4d6f6525812a54b422330583b20888876) (ReplayFast.packedGroup 6 0x9d740eb00382860e885520168372050848603a841632882de0f383ca50a869a47f42df0dc835a0a18c5a46a9c960e182de7df44170d68c9610585561a6860e0f698ba721460f1839f7a0b79c91183c3120b89c4d155e0b60c49c9d105c3ce0f286961059fea0b79d15105c31210544870dc835a0388b3a1438485149cd9a9c69315143d87a1fb8b79121cca20f583ea830869a82141430dc8c9a3278272038a52a25284860b89fbe69f8d6e0504487038a1b66ee8d6e2de850e1e042730dc82720f298020c482e271a42730dc835a0a18b120c49c95016d03a00382860e885520a8809a3268c9e0168d6e327800e0e8837a30880e294a874a2de963614382721e042a31bb8c9e2a7a52a646409b4c98c221ad809a038874a2ce962e0de963694a9ad6781409b0a195ae7428386697405b3bd83ca6af83122c4400f40e846a003805a3278b26026847a7ca409b016846a0038c9e2c9847a7d480930248929016c00e154805a1ce809317d8262592405b11e9f1624a932634e837a3089eee7c59f1a7ca8d7e3238c9a7c99f227c78a722b18b5a3ed8b0e4038a7e3fe8be61ff9d760f783e67a09f0e18482a1003c46a11e800e06c80920168c96026802e09e8a56034876a1558bc248c948aa77881d026c3a20038212016846a0248c9606c81ae02688d208584861498bc1026c09a23a95aa160cb6a0859771026c09a36a4557252945a23fa4aa026c4d6366405b024800e154847a268846a0268b3a038855609f83ce0169ef270989da7c2455711a98262e289da277405b00384ba13581b211e80920268b3a22c87262c8805a27484461fda4fe201405b154847a268800e024809a2ce80e206b81b264c804603d982601689dd026c09a03a8ca1026c1b203880d2252802e15584d63668d224d38ca1024c00e06c855211e89a222c83a211a8c9a3278092038994e034894a899802e028878e9768f060268c5a0f38235026c0a2027802e3278c9a323846a35f8d6e0268af22219a464529a32672863a1ff97ea17a985d024c46a3268c9e1de8c8e06b81b2268837a25789622b1860e7099c3e2e28d7e12e8b5a29b827e0f483ca2569c4670887ba6f89c1637a8cbe14287fe024927a160460f11a8c9a327877a26887720be84ba183861d1decb1209f83ce1bdd38a48c460f326846a09e83ca0f689ae174938a183461f3268c9e1878a26258461f0f483de1bd400f154847a268877a003861e3268c9e28183d20f78b8a1bdcb121bd82fa2724a073278c9a2819be22b79d820f294d1281cc9a327896203a895e34e837a30887fe2819c2670f9c3a35f8b5a29b8ac67118be637a903640c8eaa4088b0a2e9874a1d587c29329c31281c166258c56e0f28f51257d9fa7d883ca0d89eb91dcce0e0f28c59187df52712861e0599d8d187c3d20f798263258769003c47a1de80ea15489a222c846a003869a276800271087722a240eb0f88c8a187405b154847a268869a11a89622578dde5658a820308c127099c3e0009c4633a8c960a98d86415400f34e846a2818c96321895a28483da0f98f5267e8a526ff9c3a6f89c1a64290320038e9a03a879670c85ea01692aa5ba4a533d48a520599d81294c2fa289c1667594a137cc9c2e3a699021e58ce9256c3ce0f28959281c9de0f383d24a349df15b8b8a26b83e60598add276c69a030959526fcde21a68f49258cde21a6895d256c9627cc477b154847a26888b20e880e22528b3a2769a1e1dea4aa277878d1decf7613b80e22528fa611a89be35892321de806e25649db11e89da0388b3a154847a26888b20e88b7a277c0e22ce894a01b80d200b8e9a32883d62fe91aa56a8099276c0e22ce894a22c83a23238d7e35b84ea0a089be1de806e5e98cee034890a0278886a128af218e49bf0388b3a2de49a30e893267bb9f166899f2a3268c9e35b8d920509f1a70a87160f283de0598b5525ac00687b9e6269ea20d258de860be9c2d24ac46a578884a21b8e3a576a3fa57448cb64288ca03a488f3d38c19154c54e15445573288d9e33f934d154c47a154822e1558072901a4be61e99162d5455715489fe44ba602155924e223455715489fe44ba6126a5455308b847a11a85520448116991924e06b92e200b827a90a8826457855645845530229a95149c1124b8923108bc46a08b827e0f28b720fc8c863258c9a1e1a8b60e2e4aa56a8af24c5422f11a83f211a8c9a32587863438e9a92aa8b608b8c864168b7a51688020e28bc2a0a873d0e2cbaa1ed838908bc3a224a85261b689fea328c9a11a85521e1a8b6416931608b8962085912e2239231258cb6a27f84865dc81fa44b45273218c96326846a0228baa2eb855256a878657ca4aa4c588e22bc83de0f6852524acc863258c9a11a8a3a09d8a562978f7655c8bc202287ee91e8b7a1e5a4aaa0a881e1aa911a457855715590c5246e17686783727bc423731680f648c823653f807a1fda6368c6470f20094664aa870e73a48f78c7807a9018c59)))) (q (q (q (ReplayFast.packedGroup 6 0xfcc6d616d87de66a43eb26689822638976172a9950f5c3d64e143cb0f280323a883da27480323a8a40601883e710d817a04943e327f84b10f6c4ba980821a0028a4e20c43d73c983720daa1050f2c0323a88ece00c8ea2269800a293a86666a43a309682624bf42a70a9983d0c3e6b60c3872d0e2c1fa27495b5008c20619b84a200885dd0e1c096027841a4298429074c1d2152432f11b800e12042fb2da8dcd0b9cc220b7c95639740b71858ec61808eae3bf40b302d80b29448a8d0acc27609f8ea1049d17e0b9836e0d99f49026d8066158872606400f049809a003808a895412702681aa11a83a20ac812648c808a27181c50aad4660b48107041994603093dd071c47a01d85a1003c09a01d827611a800e07182aa48c42b3501800d0aac1ee4824273274a7261fd41ff306888e0d883727ae41c304581120ac414757f886257d409b11a809a48c812771b800d026c46a0229932047a42a97b8e163268c9e39a814604c80020f483ca901808e01e87962d8809a10482d25d5885a049414702289f2051897a0308511051c08a27c82d23fd80c23bc41336af80eb2e283720d69c95026c0e20e3809a304884260d409b60588366064093588885a582400f003811e03a404f3018146208400f03a800e28e8a2e11a81fe013809a3a080920f383d204c80f63c541330038c9e3268d0a01e8abd024cc9a14f8c9e45391d627b800e28e8a3228a8d0a2af832e01e8d9235b907697582722e280920be861d026c09a0f680e9026c1fe03a800e28e8a2e28a846a238890602681322f28b2e4c58d9904cc8ee27b800e28a88e2241a5d60728a3a11a837a308982690a80f60f494fe01e80720b78b2e2a682a9026c90624088e201381fe003846a3258aaa2eba5369b180e22f2859a0fc911a73a870ea1e9989013c1fe03a89ee0038a6a28e8a2a11a93260e286b6026a3c2238890607081ca9759fe60138c862a98aaa9b181325a8859a06ca3b5013df2a609a42a0f583d2742a232781804e22e409b4c9800e28b809a0029825026d3267ca800e28c846a2a999aa166809a0e1438b03a83da11a8e820038a3228e80ea07f8c9e3428c9a2af89ee23b81c2072838a63384b213a80825f780450e2c00e28a8a3228e80ea07f8c9e11a8e823428c9a2af832e23e81c2323807a04cc20619b81329588ebd0cbd9aa13b97020208be22389a7507fc46a00380ea0cb8aa22ada31e28e83da238890224181c2366866632388b61e3829203881fe04c87ba19ba64623383e20e285ea18180050f8c0e28c7896a20b82562fa43db8a883e68bd432f2ab8bca3a0859a0fc924ea1042ab16684ed09cc00e2cb827202440eb03a9a95043c6b669583726f440eb0038a3a28b8a2a11a89e602283da03a993261e82ce271a2fa0fc82aa3168a1623d808e043a406002807207e84ee15c8a9a1d48b6103ac0ea97b8c8e003808a28e8a2a27fa25601da4be1ee832d0f6c46a40e85990cbd9329cf935103ac46a17e83ce0f683e60fa867a0f880ea6a5800e11a841e328832e39a8ab6105441f2cb8aa2105c3f2316432f0038a6a11a8ca239a83f2022859e0de8c2231684168c7832e61ea1827eca17a27e8625105e04e870a1b677788ca86b432f0de8362812a0564ec9da2814a04237a8ac62d687fe1f2832d08bd31636740eb003846a326a8b62ab822e97b80e90f8c46a1669a96251845e11a859a6a58e6a0038b2e0fa8ca10f7c0d61c5876a0d685550e2c73e17a85f65fa884a5fd41670dc9f527638166712432f2f9a78a2e942df0b7832e0dc9d5e788a00a8a19aae896432f88b962e87f9fe627e9d090b7df5e7d09e9a71289fa7da40437ce80420dca2510a8c27a6e890610a1de6e87f8896107423717a85f647d40eb1bb8bca0a8400f003846a0fc859a08d8c9a03aa5ee1bb40eb11a800e0fc859a11e80ea08d8286326832e0a8e05a0d69f090a1c47a326846a0de8c220f483ca2dc8bc202287ee2f2a1a686c9de67f1a1be6e59f0908dc05a0f483ce0f580ea11a805a09f847a0a18ca208d87963a0808a90180724d89ad108dc8f61fa808a08d428761e808a274823503ac46a3278c96322805a0f383d20f2847a285891a03a8286872a1c27778bca1a68dfe1ff808e618428710c837226f9f0903acc221bba1867eca18a774808a2d6987a147918d016c47a316400f15483a2003903a03a841601682a2026838a0a18c962ce80e20b742870dc835a0a183de32183e22c482e27df43df0d6846a12183de1e8a52a208945a2074487183850e328438b11a827e0f583d20f2838a3258b7256a8486200873ea118bc1121c94a149438b0f283ce0f583720a1846a3288b3a36094660389d564149d5e3d294290a8c2860a8835a05083d60f2838a328904e480438b09f8c962dc838a1e141430a18c5a325850e39387d1016c41600383a21548142016441703a903a1ce40eb40e80ea09882564c443874c98d3a3088c96321a23258b8ac629e850e2c39d0a404804e) (ReplayFast.packedGroup 6 0x117a28e8a18c3285044e7565966e3898e3e50c44a33f29181121d72e20e445f441a14e3098c56854445783d960e840444f7949e460dc9e2910fc08a27f44132a98c350f2cbf21ba9aaa04c439706da5ed0e1c79a299431747685f248a42ff0bf9d1288e876289042ff0bf9d0e1d9a23d0bfc75a62842233858b2657e8cb6a3282fd071e7be08881b699181c5088c1b60cb822108ae31a2b3422301880f6084a7be274827e06d822208a82520c5936a0c0830a0ff87aa41e812648c808a91490c209580990c5e89e06d822208a82129ef831691480e10c5e7be09f81b60c588ee46b8c410c5c0f60878402434430b42c8acd08ac2129ef89d21f984721ae85b6171a96208a43035de936a087422b46784e5088c06203da7be09f883e06d81c7038a45248c41b700c82220ac81c606d80f6018a7be274822a5de936a0878e620c086d603480e20e1a45207e85965f5a3a20fb83d50c0c03208881b6071822a4daa7be5de83ca4f486ca5158b820c241b7071822200c822a03d83ca0ac83020c58e6201c84ea00c8302071822a0f2822203d83160ac8e6201ca43600c8302071822a0f2822203d831619899ae0aca63a00281b666f4317269a2f298e4303071822a0f283161b2842a1048972266a3a2071822200c822a0f283161b2842a104899a0c083d613a8072901a3260fb8e76192a4522d3839510ad67a8c64413088822a00c83160c0843607184129bf842a08881c608a803210d83020c584121b2936a5de83ca0ac85063568bb213a8a1e66f86ae4558aea36b99324af442b071822a0c586ca03d83ca10f44131b2803203d83ca39d864a104842a10fc5060d1442b115862e7868cc20c49ede3099ee1104ce7619286ca00c83ca10f8506359800a4069e1a0e5c94e330431700c822208a81c61b594562e08b8600c936a5de83ca0c2cd5a1374303088803208a8e7239b859610d95320c283029bf430b2e6908d0c0c30a0c083150c2e0ea0c29edd08ac22a133845e07142739b2a5e108ac0321b581c6a2e9455071c22a00c82721b581c608881be00c839610e84110e5c03210e824205e839508ac1c62b5822200c8ea2a2781c607b80760ac842a41e822a04488e2240878e8c9808510acf6e025841a9914243807836283d41c700c8272071822209084290e5d6ba729431f0db836278d42430718486423822200c8ea20c784da1318396090a6010e5d5322e68bb2490431f00c82223a8a31e00c82223a881c6121908e54c82c622c8b9a09c86d617e8e16118a0ea83fa1222ec8dd637b86528e2846a0c78892130a0d20e5844e096887641fa5ba55a444f83aa5b64b784fa1139aee7e74397423824e08fa5b697896764d084fa42d81222f48f2d0b1c3960b1448700c822209c8e6e071842b052a5950fbd5329658ce610a92da09688ad052cea211ea3462ad814909cc0320888ea201d82b211e8aba13383ee4af827264c43ef00c82223a886ca13380760ac821a09b80320888ea2273858a1b2a662133847a2ae8ab63e281c6526854296c8bb2664862a88a826a52c437f09b837d071c22200c8ea20fb84ce07142970d49c95071c0320888ea20fb84c213681c60a5444f72d81de83a44136a4817a72d41c708880323a886d60fb821239d864a27189e61138a2a2a8841219498ce07186368bb8a75104c22200c8ea22a88e76192917629d43ef271821a265822200c8ea201d82b20fb8bc610487f5120de420d49e51107c3f25ab836e0d88c5280743f30fc8c625c843f38808c5683d414b0528396629921a5b642c788a82c6852439788a836e0d4a0bd0c7cf567928dea0b1c36280b42a319585d1088c41e088804a99181ee27b811604482a21fc803206b839639b93fa37e865606f907a0b1965a5e784fe04b8e9e0ca88460c7439707b89ee012811604482a20fc803239e8baaa32979e402846e1b285d20e5883d11be68243d84e219081e9088c2a2088446b10aa6de54f442b093a7b9107c2a201287f200c89e639d89ea28088d20b18223a3282210b1c04a1fc81ee190900a63397e10a8c41e11c8e8a0fc850625f804a00c86d6084827e01c82c6067a8ca2dc86ba03d87e6165858a28681ae06e80ae0a889f239d853a91180de5f3842a3bc926610f442b0388456a0ba6922be991677242a31f987f239ea6fe3248c822eb82a210aa70232e445f1b2847a28b800a10ce60212da3b9107c04a1fca60211c441b0448a19105c9d256340ab02a993d104c086914857d0fce8ca0f243eb3248c828d795850f8c0c268343cb00c83ca0fc83ea0f884be1b543e300c80f60f28cce16d88a644d87be2699a820f8419725d81961728832175a86612c43eb00c83ca0fc83ea4da977a03d8cce274811608784ca0868832a1992610faccce00c804a2a987f20fa8e8a08699ae91e43f30f280323a8822201284ca99143cb0a080320f2804a0fc8fce088979e07b900a2c78cd21b284110fcc3ca2dc804a274803211c84a60f683f1104c65619799a9)) (q (ReplayFast.packedGroup 6 0x8e1839e8c6810a1f7439f34198250e6c58a06da38611e8aa22ad8377367a5962ec8a850dcc58a0b243470db88090cfc3ce0b2433b1eca249080c20204b430b148853213742d70e6a3d20c3414752d833e0c2815a012a7be0b594b6901807a0ce87960e381460b480910cfd4b62dc815a50e433b0cea2110c2d4b62dc815a50e94b62b08cb1056c30a52d84721fc87e64f98bae2ea94b609f86be022828e42c8346300949205696ed0c2d4b611c87e61fc833e1fb93e62eb8baa045896607e837a52d827e03d808a1f094724188572300815a0c283760dca2127ca9d0a87fa2323389fe50dde12672f9eea84d9fa6338a1510dcc3667ce9f521a4873d0a3c28e1ad430b09f830a0ff817d0d1c1fa418433f01294b62ea86dd0cee88284d41ff74e93e607f8c9603587661d59d310c4c9d28ae800a5a2800e3078ca1088c33e042e4a60ce99be0429155062c1b639f40bf02f818a58d9cfd062cf7283f832e00c83965a640bf02f818a83f40bf02f9cfe088832d02fc0be77e815e73f422300c9aaa5a6421306d86e502cc0b213682122efa48e3f3979e1f98b6a35640b3088827e13684d65148f9202c94b62958aa62f0808a1aa86e620442232a984da08882b60848fce16084da3f38aa608882b62998cca0b8d7721fc8bc10adc8865e7827e2dc8a65088ca422a9a47a02c86da056808a136821252d8b2213586e608840b31368aa60848fce5e785822f0831229282b60b88d6235e80b210642e313682123f3979e16082e20c440b32928a4202c83e90c4c4da0848f925e78fce3248aa62f087ee1f9808a3568cca299802e90a95cd0adca4a1b682e20dd82b50b8ca422a9a479084c27e1ae8b722a984122f087e61fc82e232487ee022800a136821251c81b63a08a460dd8d7a0ad906223c872a9d8878e1cf42b729082b610642e30b88a42300985a91e42e300299ee084827e09490610adc2ba0fa4203695835a6e141ff7d4a2120d6a0a5069c9f615b41473f6814621b9611065cbca3a094b5059ce8657e94b5020c6d21a38d4a0d8922101cd87e09693b5019c5021338065005c15201c80160208e81054c19605981523a8840232b41970548ea203d81a606590a632b41a705482b201c80161bd84e9065c1520ac807200586f607e96c20548ea217381fa03d936a5de83d601c80160208d5a267915613b89d2046807a065a96616641978a78d5e33986a29ea41670548ea203d936a5de8016020a8ae41ca2f235684ea1db84ed054c0160cb407397b811e005808a27c8082385807225e8166054823e53e8ba227189e6049856e6eb800e6a8416702280164914153005808227c8e16047808a01c897a216823e91194dd01cce16022811e27c82023bb403b1b184e1005c01603d81b600e977a4da807290189d2087815208499ee08a41530058072901803a274936a5de80f613a8152002822a2938195054c01601c8cf2901407300580f606d803a006807213b84ea06986e100ec01603d81b60b88082003828aa2ba53241ca2f21aba5020ef86c6911803a00480720188712054805298da5960fb8fd2059a29500ec6c6901850627483d9005c0823a882f600c856e60993262cc8dde00e8a36005403b15b80620c440170b88ea20038c8a00c80820bd98264c98b323778016046803a00a81fe8e1826e41ea8a21b185122098e5907fc0ee2d594d60ad40ef92887aa055403b0b88ea20038c8a00c80820bd98264c98b32377801604680465c086c62c79531005c1fe15b8026005803600e80ee6f387ba2d587fe5be839e0ed83aa0dc9f7d0b8c0820d182e20bdcea200c808a0f242e30d18ea200c98262c480824c98b3234f8dde59784b294a82f60dc82e20d69f7d0bdcea2597800e5cc8032609932612e83620bd9e9112ecea2597800e5cc9e760bdcea200c98260bd829a3168e2e1b1a96696544b304c817a15b434706d83460a28ca1127c4ba14143bf44982c90d1c0f6329a6a267b90a5020c3460208cb639b808240e83463a880f632a95a29a890a690c92310d1c3460168e6e0cb405b0168d9d020c05a0208347165832d069c51a16d84b22938345020e3460208ea201681a640e80f60d18a4e13a8596163923212ca64627f41a78d18ea22cb805a35c8d8e1e6852a32b40838d18ea22c88b2e03d874e4da977a0ac805a35c8081016cb222cb95728d184ee0168d6a327977a3a8936a03d874e020c2120858d5a08a8b861fe8a65016c05a24f91c9016c3be8d184ee0168ea24da80f60208212085937e08a40838d1805a3a88b222cb80f61d3936a0ef84ee55c856613884a62998b86356405b2cea34613b80820ef97022c88b2e003805a138849e41ca8ae069821635686321a1449f15b80e20c4c17a04c405b00383be13b957234a97a236888d2236821208584e24df849e2888a66609805a15b861a1ed89f620a81de9258131020c0821c9430f0c3a6b60c4964670943130c48e0d147cb9a8a1451301880ee16a44fb3538c6a311445f) (ReplayFast.packedGroup 6 0xe08dc62d391ba22a80eb00ca59654c846a24ba5a2960403b00c8dca03785c616f86f252da48e00e408300c864204489d207e805203781b60b28652020821298080ee25980e903bc0321948052037887e03b945666f83bd03bc6b6475820204b8c8612897860d680ee04899c903ac9d207e8eb640285e21328015020c38211d828e1af8eb652d405b0829101014c05200c82120208475014ce6e1b980ea0128e6e2ea8c9605082260168d0e00c814a8cda51aa2d95f23218cfe29995060b0a302a0998da243805292aa45e1f08cda037a9769bf911a0b280fe067953211a8de62288fb23ca810609c80de478953217e8e2296d839207883c63c69be26fe86466fc41070f88e22041414b03a804a39b8baa325814200c80de0a0827a09f82a20c3a6fd050e4aa038894a12b878e00ba43903ace6e0148e6e00c805a33f8d0a0378966a5da51a05091d63b5814a03aa6fd052c1fa038987a90a8d26274802e56d40eb316882603aa8a20c8914d050ce6e00c80de25981faa5da51a09f907294c80f68cd8b8263682ca16d84de06c8216356a40623aa4629478156038817d037c47a28b80de895800a51589d20b284ce98040df050847a2ada34606d91c6a3281a60b2839600c86569658fd22a1868e0e780de05241a71b184b617481530e58031050c47a2ad81b6471a8ca8c786e65a282c6133810a050932602f826a27c834a37699560ab9951050e8ca11e8ab60b1968a8d191c65ab8dde34f944609681d66599aaa05440df35186d1035c9f203780d639082ae63b40d746c98e5020c6520b2405b3678c9601640430da80bd00fe8ae609403300fa8ca00f804a00c8042044811606d8f9252d93262ec80f205e82d9010c47200f403300f847200f804a00c804204581121fb820225980820038c9603581ee40280f21e581fe050827a0f79165050c04a9918baa045896609b938e1b1814211b40f390a963600b9079035c032125408300c804200f804a04582025f399f237e8476a408e620208596122842e035408301281161f9896627492620be8d59010c0425b2803e03f85960b2808203c8042259814212484761988e35050c032165a8b60128baa1e195f207a88d20b840ff16582ca00c804a27484ee137821a045a50a498a90234a853211d80fe9478c960ec40f300b8a3a292827a0078a562978dfa4449186321800e32580d2469830e03086c610340830108e224c985f258a40434c9803e012803225989d214d804217c91e61dd8e462eb8baa321800e325859657ca4aa36788d291781ea0b580f22ec811641e404300f932614d80421b18d360208d365fd85362ec86c68e1866206f979611d832a15781427a840834a6804a659838215d800e32580c208f811204591e21769181010d29a4c9803e0128b1e9618d3500fc2220108032069827601d803e1b184b609b8bb216ba5b100fc042069822200f829600c848e8d1807609d80823e9963641e8375020c47a28b8a2a00c91c6123a31e8d180760148082a1082860779392057868e0c4836292f9dbd020c032014808209693910a5c29601081a68d1803212383750a5c2ca0e680410a1c052727836275741a7010803e08880320699825088c04200c9b32a2b800a0038a2e28f82ca49385962d08bb210b962d042c10a02f9e3e0d59e45010c1b60104153054829672d41530d8836e71e410b0c78481010c6e616581b600f80420428ea21348151042c04216581b6a2ba8c204286e2198908d054d68a3a882c64c9a93a133a3468c78dde5ab84525a88d3e1b38f56654404316581b600f8042134a8c25a282c64c98dde0bc9565010c1b60548ea100fc04200f86220888596084828600f862201082221659b320b242870a180320dc803e0df98264c982ca2ec839b19884750dfc03e188804208882860dc80322dd805234d846613684c21698d9d0dcc04200f862216582210a1c04208481b61658371088d9665df8b9a02f404300f8042088828606d86225a293268d185362bf96ad0a1c222010827600f862200c80768d1848e0a184b61b1837d0a1ca861b48afe14d4223a30804306d822234e803e1888042042c00a18b9e1a13e845d010c22204283ce0cf858a4938d065268041088cd3a00f8ea200c8221042c03e042979a00c8d3aa2b82230e09825052c362832410b00f8476688814a06d82f100fc1b6014839a0a1800e00f810a68881b609d822214d856201da346123839e1b1826e2ec439f020a8410e6c03e0a1800e06d839a471977d0e6da2262d91c652043735a2977e4c9428700f81b60dc821213484ce165a31e5a8977e65093260a1437300f81b61b982f3134847a8d18a2e1b7968a0b1932634f96ad00fc1b6042803e0548ea200386c60bc89ad054e8ae003800a18b8cad00fc15200f86e6003a8ad00fcea2003803e0b242235e585f25d04153259810a0548c5a609932614d8d361578e2d054c1521b9800e8c68221042c3720e6810a196858a00f410b196896606d8152))) (q (q (ReplayFast.packedGroup 6 0x58d83e102cc59202c43e305883e20ebc3ae0fae0f605e9ca5060c18205d9cf50f8c3e232683ea060817a58d9ca50fac3e2326a0f605d963673d43e332683e2060816a77c43e33a4a0f50f7e0f683e875683c43db07d81faa2f43d783c90e2848431b1e5831a04843d30a885f209e43cf19b8b4505fc73204841032e6817d03fc942048407301c808f911812101cc74a03881022f1808a01c871e01e8732586407301c808e3a8a59e048a5ee32780fd01cc9c601c4093003a50d01cc0720228f6d01cc11e024403300c80710f2c0321df416700c8165065c03206542df00c82dd0f1c03212143a300c83a1026c03202643c300c91890efc0321cf42e700c82e50edc03221443b300ca16d0ebc0328a943ab00c8e950e7c0323d9439b00c89790e5c0322c9429f00c829d0e4c03255d438f00c8fd50e0c032594437f00c9a8d0ddc0320f0437300c8a810dac03255f436300c84e50d6c0323ee434b00c8bc90d1c0320eb434300c92290cfc032487432f00c92050cac032578432300c92150c7c03211f431700c90dd0c4c0325d8430f00c94e10c2c03260f430300c93a50bfc03253942fb00c974d0bdc03261442f300c98750bbc0325ee42eb00c93a90b8c03261942db00c986d0b5c0323a342cb00c985d0b0c03262342bf00c98810aec03261142af00c95dd0aac0324e842a700c93b50a8c0324ee429700c93ad0a3c0324d6428b00c93bd0a1c0325f0428300c97b509ec0324de427300c97bd09bc032476426b00c8e81099c0323a1425300c96b108dc0324cb422700c94f5088c03253b421700c94f1084c03253a420300c94c107fc0324b241eb00c9899079c03262241e300c987d077c03261a41c300c989106ac03262141a700c97c905cc0325f140b700c9751024c0328d1808e06a8caa2ff8bf630180b609d808a0248732250a4921e380862ae8a6634084a61a09679024c03204881aa8d1a2fa02280e205c80922c1a91261082d245e409300c808a069800602482d20e341730699cb26fe817274d41ab00c80b600381c206a89e61c881fa3ada3a9070c992372881a099a57102dc0b61028c8e28240b78d1808e32a8c068be808a910875e048808a27c872203880b506fc5460b682ed023d4c602340b700c831a19f80b60bf408f023a5ed02dc0b61a69345023cc8232681be969808a335808e03a88be2db8815023c08e1ae41bf0708c82018808a06fa4be8b141c30708a3a10f85125c981bd070d03e022a52603841bf022a495005c032005899a265898e25d808a4cf923104cc03208d831503fc13215b87662c440178c781be1fb80162ac81620058cca02282b23a880f60c0874e03f934e2c88ca906fc0321fb81be8c7832e4da41bf1f887ea26781b700c8251069c0320aa417f17d80bd03ac0ea05bc796048416300c832d054c20619aa30d051c7aa9408121041c0320228105043cbbe17d810d048c12219d8145050cb9602f412300c8122050863d048c152048414305182d2050415b163a5760709239055c2d20634153098814700c8146048825a4e7414700c8146537823e4e741479168145052c5f202f414700c91fa2d185faa43819e2f18569050c262048c03260882564f3410f2e880bd041c9c23ee40ff00c8bca3a0803903acf929a987660b68319012c30a14c852201240df0028ea1035c7460ae8af102cc0323a940ab4af9101029c1fa4ab408300c82a621892b901fc03257e405300c9231012c0b2138403b05180fd00cc1b600c804a97b948e014403397b803200e805203799ee1ae801603d81fa0d0a32616599bd012e5ee00c81fa00e8052037804a67b86ba00580fe03d86c612fa58d012e5ee037804a04380de012803a97b80fe0a2808227484765ea924e01f80a689c408397b80de012805203f86c600e80f68e7803209fa602175938a0f4908e54c8b9a89c816e788404b97b803200e827e014804a2dc89d2190945698086ba127859603a403b0e580aa014948e020804a274803207e80aa014a602278803a0fd40ab037805202080aa1b1804a056808a00c8f9227d864e67b80d609e9172470919a0a6936d035c05202080aa012808a00c89d203786c605681fa3e489f64c9865667b8baa0ba81560e481820af40ab012808a00c89d2572408303780523a886c65798151014c0de04180d60148082609838204180de02080d600ca51a6098052a5d84a25e18e5a0488b5678780aa20940830b280de03582120f3805294c8a2e02089ce0794083035803217181fa09f808223740d704180de0509826283894625082f6035855a39580c62b58131050c14228389c60b282120f385c1050c9c205082ca279858605841430cf8211041c396014803201280de04182ca07ea32643d814216f8081050c5e21388dc698b41073a282c903fc0fe010c1060109f29041c3461f640ff01580ef0d1a14d03ac032274854e0e08dca980819e03b87ee92396a203a40ef0e080ee423842e147953103bc9d200ca602067854e) (ReplayFast.packedGroup 6 0x21c8139048daf66c18c2e6c3408705b812202198a901cc072014421f5968819085c7d637c42033ce80d5075c8e2240816506fc85a21b8309069c35a099417332d8051022cc92022803904aca7632a8051041c12e01440ef04a80ed035c10606fa45a035821605c40d704181a607581a60878052047808a0b4980e39280d5069c21e01482860698e1a08a89f2047808a08080fa0a0422b04181bf09681bd087cc2206282e6087821609b828608081a607b8b9a08a82822c785fa1f1a3260bb422b2e68c221f088662efa271087c23e04142170958105082c0fe280419b1ea8199079c9b693141c70228051043c05204b81c1041c27a071810609e81564e6410709e8c2204193820439395041c27a04181c5077cc0601441d709781bd071c26206f41c305f816506fd28609c40ef03b8165063c0ea05f8121014c18e0958051068c3ce19ba721014c33e01481a2070835e2d1a90e416903e17e819e07981de3c482c1068c18e09686229168189066c17e20641872e3841d05ec9720e8410f1f0810d05dc9d20ce416b13d9b59048c79e04841671e3812104ec792048412f2ce812104acb2a048410b24e812103bc73604840eb2528121038c3f202f40db092823e0e640d727c8ff608f94d9032d6ae02fa0fa0d5a069031c4623f0409ba2788e613f812e46b881a04880c611683520269b59031c98e2629af26bd87564f140bb06d830500ec01a00e407f72387561d99c8901ae09a824875a72440671e58122019806a0f69cad01ac7561d99ca9019c796048a12a72c875a847405b3e4a6a61d583de5549ed1014c18e365823e085404b0909a9100ac2ea09682e1009c0ba17a85f65fd401b52280260f1804a00a801a0e3834a4c9807e38582be37780660148af62ce8b22048839611080ca3ae836a12683720589cba1a28cfe56140530198052012834a00983c634a8e160d88916048805a0318d9e36a893e01a83ca0df871a748406b385834a016a4aa014804a00a807e1ea87b69b3822d019c0260f1834a163834a00983c634a807e3859d3e038405b0d2802616383c5014c0260f1834a163801a0e3804a0bd81aa0d280260f18d2a01f8e1674f81220ef880e3eb8eca0e5801a0e3812a11080ca0614027058801a0e380261108395009c04a009948a06a40270e5932601286b20af8dd23788026014836a13c802a006838e0d2807e0a68e120bd805aa0e8bf62ff93167e8405b006834a01f8e165b581226848372274a8461ea8016105a2baa32a8264db402701280264c9405322c8349012c25a0d8402b4a6832238992a1009cdde52282bd006c07e0d2801a09f80662dc80260598009009c01a0198b7209f8e160d2806a4c5973e0128012009802a1c18be2014404b01f800e016806a385801a0198b7209f834a4c596560b383b6002807e006827e0d280662dc804a2eba7bd01ac07e385800e3008cb1016c01a0198b7209f807e0d2a8c22208aae01295aa30080d60164067006807e0d2800e01080eea3084020fe8069006c07e003801a3a880760d29326385a31e11e8ab60b18066068810a0da88960db401ba32807e0d2800e22c8e9a006850e03a401b01f800e0d2801a2a58b3a31f8bc2048839604580ca03681bd03bc07e385834a0038042329a8c20cd80ed02ec2be17c827101ac07e0d28e160cd80ee01a805a00485022ab8ab6329973e51d9b6610180b903bc2762a88139016c3320cd8e160168a2a11e405b09d822e4c5804a13384b65cf8292016406b0cc833609d8e160d2806a9f9a89e28a8ab603b822e5cf8066082804612d8199059ca9604ecb2201240ef0d28e1600b9316004a89e019843208b404b4c595aa0e14037783816a84d401b28f804a18b8a560068036144a84e108403706f817a3e4401b3a88b6a2db8a2e28f82b63f38d5a295802a00d801a4d5811902ccea22da8b6e28f8a2e0ad8fce267404b01280b2274835a05940b33a88bbe012cea218b8a4e2958a3e561804a3e489fe05e851206f404b3a884220128425010c0420f9402307b80f606d821e0458021010c0424da8ea203d82b206d80629ef821e02c81fa014802353f866e008813a4e285ce06640b33a8a7be27480424da80f606d822a07b8051010d36a3a880f60ac81b627185d605d801200a99324b8808a02c81c64168e5601080ee84240b305d993291481220ac81b63a880f64da89c6175802a00492e210d80ca02c40ef0b7818a03b41773a880f60ac8a1aa4389c6086a6024af8062060843605d844e07583d217d9e150dbc3d60d4836e82543db846876284a43af2a48ee5060c16206043a3262897e26697e10c1c0f60f6822903cc0f20c183a1060c1820fa43a3058987a1c28f6e10d81760fd40f30eb808a0148116044816203c83ea114845a0e883290ebc3e205883ad0fdc17a83d43ef0aa8b960a843e30188fa603880f2014a45261e43070f881621c28162a32a42a038809e0fb83061e28fa601880f291580510fbcfa601880f202c43e3)) (q (ReplayFast.packedGroup 6 0x4480ea05988fe0288a1a4c5852e02a402f071802d00dc00a005800600880666c9800a0ce82d600789d200d8016071803a3f387e603c85f207e835600bc0ee09a401f00280160018022019802e00780d1008c00a071845a008827609f82b20c8803a3e4833221b884a051832d008c45a27480360028016071800600f816e0c6806a0d985f207e835e014802221b88420bd4023001816e70d916a00840530028452071a6fd012c23e088403f045994e0e4845200281120718006045805200f80d69bf403f00d85f203c40370028016071800600d803e11683420af884a21b82ca012816d00fc00a071803e3c782bd012c9d200280161ea81160fa838e00181d6066809614492be06b870100fc00a0058006019803604489d2071886e075803e1ea81c2051819a05f838603a81de02581160659e1e09d965a286836a12a80a900fc03621282620b2403700281c6029813200f89d227b9af683d811200d829a175804aa328f9100dc5ea00d802500fc45a0af803709682a1003c1ee0638219002c4620038872002812601d804a03d800604a83c69a895a2035828284b400f001800a04a800e01e803603da6a256883c6035828200d8006002812a03d83c6003807a07e95a2066a6a21008ac21f887ea0ac80e21189b0a84b9b067e7a1120f9884e83483f214281d25e085f60be4037002800e8c78ea1003c00600280e2118844630a8036032804a3a88186319884e853800e23688fe05f803e05285ea0b2403f00182c213184b6369818900dc00a11880060198062111812a0ac80f69a895a20f184020f6803601181924d5403700180660288286003801a850a14e3148035002c46200183b21fb87e6019800a1ae803e02880ae016816608181c9016c46200187ee019803e027809600286ba0de837221c80c67b5a11a7718df67e5805e0eba73900fc46200187ee01980625dd800a2dc87ee0ec800600f816607295a206682e500fc0060028b721fc83b205f82e6069820a006825d002c46200187ee0ec800a033805a3e4a6a60ee800e05f8205003c0060a1816603a963d002c46200187ee01987e61fc83a20ef83b20f383d62ab81b6026861a08b838a07b8279001c162001800a01fa5ee118801a015a13621d8025001c03e002800e274808a001887208240070f78462001408b003800a0f7803e118808a001cf92771a89e0578005022c00a01f887600980f100fc00a02c800e0f783be022803d02cc9e6099408b23488e616e816a46b822900fc00e0028a9605e83be08389d201f836e05d81f207b803e9178742091403f053809609e8181003c00a11889d201f811202c83c604880ba010400b01f89d2003800a0b180161fd87ae8d180dd002c00e071801a02282de00f83060029689022c00ea32808900fc1c600682de9a89689003c1c600682ce00383368d1803d01fc16201f82b60b181390adc9d2071803aa3281c600e8aa2005801a5a287f60b7a6a214a82b6100842901fc3f601f81620f7813b8d1804101fc07e05880b38d18ea101fc1622a583be0ec834a0e087e61fc87ee21c81fa01f83ca02c919e06d83a6a2788e604e43f711881626be9af60fd8f9201282762a883a20ec83890fdc3f60f7ca960f743f709f84620589af684b8b9a00880a50a1c0fe05942733088285081cc2256241cb30881c9035c206035405309c8051022c08a01443f33088ae1026cc22026412f04b80510fad28a01441a730881a502ec59e02e415b05680d5009c59e0094093024805105ecc2205e41a306880d50f4c59e0f4438b0e280d50f9d4ba035402300880d5037c59e0374017005805100ec03a01443a70e980d5054c152035403f167803d0f7cc2230d404f01380510f6c50603542d30b48051047c11e01443d73088bdd0f3cc223a743cb5e380d50f1c59e429400b16780090f0e9da035420f308820d0efcc2237e43b746880d50eccc225f343ab16783a90e7c59e0e7431f308831d0e8cc2267c439716785fd0e3cc76014438751b80510d6cc220d64383308a3590dfc59e1c14373308a5410dbcc2221e436b52a80510d8cc22837435f0149472035435741880d50d4e3be035434f8be80510d2d2b2035433f3088c150cecbaa014433732780510cccc8201443072fe80510bbcc0201442e73088c090b7ccae01442d72eb80510b3cc9601442c732480510b0c5e203541fb07e80d50adc4a6035418b3088189099cc22099429b19b80d50a4c66a035428701483c20e08e510a0cb9a029427b17c80a5052cb9a05241cb03f80ea00681c901ac182019835201a420719b820660e8ebd09cccb66c9803903bc0ea03b426f23588f20998016059425f5fe824b32c8051050c5ee05042434b7824a0a5422f08b845631b8c4a88640a725b83b1003c00e014406b01a816d01fc0a6035406b01f8069072c0520b597f9063c34e04cc9d28a881ca2c781169c881320609776082818e09682560c8422f115a20230fa209063c31609890f904bc12e063422b) (ReplayFast.packedGroup 6 0x9400b00a801209a805e00c800a078809a872a6820b88296076807e06a4033004805e09a809a87286a602f402b26e804a00a92a63fb904a3f9801209a805e026809e6618d46872402b0988031004c00e00a80120028352965804a26e92a600d8fee41280ae0ab403726e804a4a98fe60179a8500ac02a01a806e015402b00a8042014803633981e2244807100dc04200a803200d82e2248807317c80b900dc9ba15391ca27381ba042804e00d92a60218fe9014cdbe26e805e37c908a4279cd60398052012974a67392a624391ca0b6406f0de80cd00ac54e01c4013003805e07ba326153801207882e217981a9004c06a01781ee00fa32626e854e01e8fe63fa8fee4009006412801200a82da0bc892201b8346945402b153802a0388db236d81520c48e6607a402b33981ea0968029015c26a17c805501ed2a600c4053094807a01480b501ec58e71b800901ccdbe17b80ee024826242290a27358f6201c83964b94073005854e16380a28888072593806e65a40731828e0a01c86c1010c162134809a010400701e8005000c27200040ef0508001001c00604640eb00183ee00040e31f38001037c23200040db4a78001035cb1600040d30018399033c31e00040cb4438001031d63a00040c30d6800102ed1d200040b3447800102be79e00040aba0c8001028c0020018361027d0ca000409b001a37600040976708001024daa6000408b92b8001021c86a00040838b6800101fdb2e00040770cf800101ccc3e000406f2bf800101ac46200040672f48001018cb9e000405f2e58001016c0060c2404f2158001012c85e000403f219800100ecc72000402f00182b9009c0060aa402300193f5007c44a00040170998001004cc7a000400f00180028dd8101000c00e0968006004802e0c28002336800e00682be26e8ba200581e2002801e00880820bd99861e98bba41b82168aa8db205480b5007c57a0074023001801200b8016002830a0af8ba226e8002336801a05f804e009802237c4027001802e004825210e801600281e20c282be2e88002336800e006909642690063c8a2aa02d83b6009a7c9005c01200b82be22c82e20088006004802e0c282be2e880023369a12003891e26e801a37c81e642786fa3e7801622782f5007c006004802e0c28002336801a00782be26e8ba222c82e2684812e02082f61e98022085401f004802e00782e200de682002401f007801200b800a06a82be00d81e259c970900dc00600b8012078830a0a78ba21794003000804a07381ee00d801200b803e0b882be06a805a15e803a078801e5c285fa58d8239016c00e00d801200b832a030803e0b882be006805a078826a5b1405b000805e00e404b0038036004802e012400300b8036004800201681e1000c006017816200b803600480b60ca803e0af800e00680ea04181aa1458252000808202180163ba8091000c3e200d801200b832a00380c2000405f0018036004802e0ca8452058800e03081be15e9cad016c006004802e00d82be00f82e2339800e247830a0068ba206a8db667185e5014e40206a403f06e89ce004802e00d90aa988800900ec0ea04198c500dc25a003401f004800e00b832a15d81e1004c256003c03607ba326007800600b8012249800e26a801a275886200e401f3f99002007402b00182aa0a882ea43682a5007c0060048052003802e098803200a82aa43682a1004c01e90a801e00d8012456401f001800e017803e0aa886206083d20d482ea0168fe63e58b1a2278f36007405f09882a1016c00e00b801a09899ce00a40530a2803f098800f00b9436001801a00b943236d82964fa800e4d999a642b90028de400f00d81ee9f0800600b800e50c803650d8db60738d2a4fa90fa27b801a17e86724d08952500803e05f80ea04b8016242806e2228986087403f0a485fa21685b1003c00e00b942e0a5803607ba96617e94368c994323c39415003c02e50c802e50b829e00d81ee00385fa50d970a8c99415003c02e50b9366346829e0a5801a00389ce505a56600f9069003c00e00d403f73599a650d403b09882a900dc02e090826209381fd00bc00600689f204789c60d3802e0e681563fd402f00189c60d3811e27c801a03689c60d3811e095822624ca45600d89c60d3811e03f893600b4037047807200d82fe0b4953900dc23e00189c60d3811e01c89f200692d64f880fa502402f001830e08489b21bf83260dd8899006c956006400b0028221008cdb606a401f04b8301002c006006800a0c2401703a810d002c0fa0784007058800a0058006008801e15e8065007c01e0028016001811227481c600d802e0b5833a0df81fa00f824a09b826a03b803900fc036002811200b837e07e9d3a0ce82d6007802227481c600683320bb9b1600ec7e60d5402f00d801e0028016001802201981c604a81720188b7e00b826a00e804100dc00a0058006008806600789d2071803605c87f60188ea21eb802e09a803b00181d6))))) (q (ReplayFast.packedGroup 4 0x1a801600281a201d802200180c5000c5ea00040130188011005c002001800a003a90e1c8825606c81ae04f81364448045003c006029400b00080060988f1d001c00e000c026001800206a4007096828a000c0120008016006803e00182ea002829609399ce07f8fe207b9cd6022839e5c38235002c01200580060ba801a000800aa43819e00a823671b801e0e7402b004800aa43819e00580060ba801a000808a007d0ae2c68ee2023400b00489f200580060ba801a0008dc20ea80d225182a203a808e1a780da3368f8642b839e381858e42088c62bd80c9001c1ba273801608681f607b81fe093829600199b5000c012000801600682a203a802a36d800a07f801e0a3906642b90ba22c80e60ba80da023829601299cd00ac0020f081a200c401f0c58159002c01200289f206880d1000c01200a804e00582a208d800203a8db6019801e00e802e4108d1e735828e020820207f403300480160a8829602c830100ac08e00a402f00480968f780a900ac01200582a208d8296019801e03580de41088c273580a9008c0ce85140170098012008805e0068016004803e026a271008c25a0af4013004802e004825600840130038012009c9c60304013016825a) (ReplayFast.packedGroup 1 0xe026801202f8002)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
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
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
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
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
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
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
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
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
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
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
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
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3177:=zu 61 0 [57,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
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
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3527:=zb 21 0 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3609:=zb 30 2 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  intro h8 h16 h22 h70 h76 h78 h84 h90 h94 h104 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32759 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 48 2 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1189,(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),Z1189,Z1189⟩,⟨Z2017,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z2017,Z2017⟩,⟨Z2820,(zp false [3,9,20] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,55] [16] 1 0 (by decide)) u76 76),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.2⟩,⟨Z1368,(zp true [14,35,41] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨bk107.1.2.1.2.2.1,(zp true [37,41,55] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u90 Z2982 90),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [31,37] [32] 0 1 (by decide)),(R (R (zp false [29,39,51] [] 0 0 (by decide)) u94 94) u104 104),bk109.1.1.1.1.2⟩,⟨Z1574,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1574,Z1574⟩,⟨(R (R Z2483 u80 80) u104 104),(zp false [6,63] [46] 0 1 (by decide)),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3232,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z3232,Z3232⟩⟩,⟨⟨Z1001,(R (R (zp true [11,19,35] [] 0 0 (by decide)) u76 76) u84 84),Z1001,Z1001⟩,⟨Z1754,(zp true [22,41,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2647,(zp false [23,51] [46] 0 1 (by decide)),Z2647,Z2647⟩,⟨Z3501,(zp false [17,27,54] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 55 0 (by decide)),(zp false [20,27,33] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u8 Z1207 8),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u76 76) u127 127),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u8 Z2056 8),(zp true [31,37,59] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2848,(zp false [3,17,54] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨Z345,(zp true [14,38] [32] 0 1 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),Z345⟩,⟨Z1410,(zp true [14,41,55] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.2.1.2.2.2.1,(zp true [41,47,59] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3065,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),Z3065,Z3065⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),(R (zp false [30,39,51] [] 0 0 (by decide)) u104 104),(R u16 Z783 16)⟩,⟨Z1591,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1591,Z1591⟩,⟨bk113.1.1.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3275,(zp false [9,20,53] [] 0 0 (by decide)),Z3275,Z3275⟩⟩,⟨⟨(R Z1091 u86 86),(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,28,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2676 u84 84),(zp false [27,53] [46] 0 1 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3559,(zp false [17,33,63] [] 0 0 (by decide)),Z3559,Z3559⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 0 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (zp true [14,19,62] [] 0 0 (by decide)) u84 84) u127 127),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2868,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z373 8) 16)⟩,⟨(R Z1436 u26 26),(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk109.2.1.1.1.2,(zp false [3,6] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3093,(zp false [6,17,51] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(zp false [51,53,57] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1623 u127 127),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,53] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨(R (R Z3313 u126 126) u127 127),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨Z1151,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨Z1878,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1878,Z1878⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3652,(zp false [18,20,57] [] 0 0 (by decide)),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(zp false [20,53,63] [] 0 0 (by decide)),(R u8 Z158 8)⟩,⟨(R u90 Z1341 90),(zp true [14,28,31] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.2.1.1.1.1,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2916,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [26,47] [16] 1 0 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1506,(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),Z1506,Z1506⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,54] [46] 0 1 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z983 u84 84),(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1647,(zp true [22,35,37] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨Z2575,(zp false [20,51] [46] 0 1 (by decide)),Z2575,Z2575⟩,⟨Z3395,(zp false [17,20,63] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨Z1172,(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),Z1172,Z1172⟩,⟨Z1943,(zp true [28,31,59] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R (R Z2785 u86 86) u126 126),(zp false [51,63] [46] 0 1 (by decide)),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,⟨Z3713,(zp false [18,27,57] [] 0 0 (by decide)),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 51 1 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z1193,(R (R (zp true [11,38,62] [] 0 0 (by decide)) u76 76) u127 127),Z1193,Z1193⟩,⟨Z2041,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z2041,Z2041⟩,⟨Z2836,(zp false [3,9,53] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (zp true [11,61] [16] 1 0 (by decide)) u76 76) u126 126),(zp false [23,30,53] [] 0 0 (by decide)),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1378,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1378,Z1378⟩,⟨bk43.2.1.2.1.2.2,(zp true [37,47,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z2993 u126 126),(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [31,41] [32] 0 1 (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u94 94) u104 104),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1579,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1579,Z1579⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3237,(zp false [6,51,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z1005,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84),Z1005,Z1005⟩,⟨Z1772,(R (zp true [22,41,62] [] 0 0 (by decide)) u127 127),Z1772,Z1772⟩,⟨Z2651,(zp false [23,63] [40] 1 0 (by decide)),Z2651,Z2651⟩,⟨Z3521,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 56 1 (by decide)),(zp false [20,27,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u22 (R u8 Z1213 8) 22),(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2060,(zp true [31,38,47] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2852,(zp false [3,18,23] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R Z349 u72 72),(zp true [14,59] [32] 0 1 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),(R Z349 u72 72)⟩,⟨Z1418,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1418,Z1418⟩,⟨bk45.2.1.1.1.1,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3074,(zp false [3,51,63] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z787 16),(zp true [37,47] [32] 0 1 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),(R u16 Z787 16)⟩,⟨Z1600,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1600,Z1600⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,57] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3279,(zp false [9,23,53] [] 0 0 (by decide)),Z3279,Z3279⟩⟩,⟨⟨(R u22 Z1097 22),(R (R (zp true [11,22,62] [] 0 0 (by decide)) u76 76) u127 127),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1840,(zp true [26,31,47] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R Z2680 u84 84),(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3586,(R (zp false [17,39,63] [] 0 0 (by decide)) u104 104),Z3586,Z3586⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 7 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R Z1279 u26 26),(zp true [14,22,38] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2169,(R (zp true [31,55,62] [] 0 0 (by decide)) u127 127),Z2169,Z2169⟩,⟨Z2877,(zp false [3,20,51] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [22,38] [32] 0 1 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.2⟩,⟨Z1446,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u127 127),Z1446,Z1446⟩,⟨bk109.1.2.1.2.1,(zp false [3,20] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3097,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u90 Z929 90),(zp true [47,55] [32] 0 1 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),(R u90 Z929 90)⟩,⟨Z1627,(zp true [22,28,37] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3317,(zp false [17,18,53] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z1158,(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),Z1158,Z1158⟩,⟨(R Z1885 u104 104),(zp true [26,47,59] [] 0 0 (by decide)),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u22 Z2744 22),(R (zp false [30,39] [46] 0 1 (by decide)) u104 104),(R u22 Z2744 22),(R u22 Z2744 22)⟩,⟨Z3671,(zp false [18,23,33] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),(zp false [23,24,53] [] 0 0 (by decide)),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1348 90),(zp true [14,28,55] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk107.1.2.2.2.2.1,(zp true [35,47,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,27,30] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.2.2⟩,⟨(R Z1513 u94 94),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [6,18] [46] 0 1 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3162,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z3162,Z3162⟩⟩,⟨⟨Z988,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z988,Z988⟩,⟨Z1669,(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),Z1669,Z1669⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3413,(zp false [17,23,33] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨Z1177,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1177,Z1177⟩,⟨(R Z1966 u6 6),(zp true [28,35,47] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2796,(zp false [53,63] [40] 1 0 (by decide)),Z2796,Z2796⟩,⟨Z3719,(R (R (zp false [18,29,39] [] 0 0 (by decide)) u94 94) u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 51 5 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1197,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u76 76) u126 126),Z1197,Z1197⟩,⟨(R Z2047 u104 104),(zp true [31,35,47] [] 0 0 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2840,(zp false [3,17,24] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z308 8),(R (zp true [14,19] [16] 1 0 (by decide)) u84 84),(zp false [23,33,53] [] 0 0 (by decide)),(R u8 Z308 8)⟩,⟨Z1391,(zp true [14,37,59] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z732 16),(zp true [31,55] [32] 0 1 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R u16 Z732 16)⟩,⟨Z1583,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u84 84) u127 127),Z1583,Z1583⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,27] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3267,(zp false [6,53,63] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨Z1009,(R (R (R (zp true [11,19,62] [] 0 0 (by decide)) u76 76) u84 84) u127 127),Z1009,Z1009⟩,⟨Z1780,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),Z1780,Z1780⟩,⟨Z2659,(zp false [24,54] [46] 0 1 (by decide)),Z2659,Z2659⟩,⟨Z3531,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 57 4 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2064 8),(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2856,(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u8 Z359 8),(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u8 Z359 8)⟩,⟨Z1422,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1422,Z1422⟩,⟨(R u45 Z2312 45),(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3079,(zp false [3,57,63] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),(R (zp false [39,51,53] [] 0 0 (by decide)) u104 104),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1606,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u84 84) u127 127),Z1606,Z1606⟩,⟨bk113.1.1.1.1.1,(zp false [18,20] [46] 0 1 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3283,(R (R (zp false [9,29,39] [] 0 0 (by decide)) u94 94) u104 104),Z3283,Z3283⟩⟩,⟨⟨(R u22 Z1104 22),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1853,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1853,Z1853⟩,⟨bk49.2.2.1.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3619,(zp false [17,53,54] [] 0 0 (by decide)),Z3619,Z3619⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 61 5 (by decide)),(R (zp false [20,39,54] [] 0 0 (by decide)) u104 104),bk65.2.1.2.1.2.1⟩,⟨(R u90 Z1286 90),(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2178,(zp true [35,37,38] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R Z2887 u104 104),(zp false [3,23,27] [] 0 0 (by decide)),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z483 u26 26),(zp true [22,59] [32] 0 1 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),(R Z483 u26 26)⟩,⟨Z1467,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Z1467,Z1467⟩,⟨Z2329,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z2329,Z2329⟩,⟨Z3101,(zp false [6,20,27] [] 0 0 (by decide)),Z3101,Z3101⟩⟩,⟨⟨Z958,(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),Z958,Z958⟩,⟨(R u16 Z1633 16),(zp true [22,28,55] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3324,(zp false [17,20,27] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z1162,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1162,Z1162⟩,⟨(R Z1889 u104 104),(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u22 Z2754 22),(zp false [30,63] [46] 0 1 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3680,(zp false [18,23,57] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),(R (zp false [23,27,39] [] 0 0 (by decide)) u104 104),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [14,31,37] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2952,(zp false [3,27,54] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z589,(zp true [28,37] [32] 0 1 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z589⟩,⟨(R Z1517 u94 94),(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,27] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3173,(zp false [6,27,54] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z993,(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),Z993,Z993⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [22,37,59] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.2.1.1.2.2.1,(zp false [23,27] [46] 0 1 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3439,(zp false [17,23,54] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z1181,(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),Z1181,Z1181⟩,⟨(R u70 Z1976 70),(zp true [28,38,47] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2809,(zp false [3,6,17] [] 0 0 (by decide)),Z2809,Z2809⟩,⟨Z3758,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 54 1 (by decide)),(zp false [20,23,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1201,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u126 126),Z1201,Z1201⟩,⟨Z2052,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z2052,Z2052⟩,⟨Z2844,(zp false [3,17,33] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z340,(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [23,39,54] [] 0 0 (by decide)) u104 104),Z340⟩,⟨Z1397,(zp true [14,38,59] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.2.1.1.1,(zp true [38,47,59] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [3,33,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),(R Z774 u80 80)⟩,⟨Z1587,(R (R (zp true [19,38,62] [] 0 0 (by decide)) u84 84) u127 127),Z1587,Z1587⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,39] [40] 1 0 (by decide)) u104 104),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3271,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z3271,Z3271⟩⟩,⟨⟨Z1082,(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),Z1082,Z1082⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2666,(zp false [27,30] [46] 0 1 (by decide)),Z2666,Z2666⟩,⟨Z3542,(zp false [17,30,51] [] 0 0 (by decide)),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 59 2 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R (R Z1249 u84 84) u86 86),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R (R Z1249 u84 84) u86 86),(R (R Z1249 u84 84) u86 86)⟩,⟨(R u8 Z2068 8),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2864,(zp false [3,18,57] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨(R u8 Z363 8),(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R (zp false [24,39,63] [] 0 0 (by decide)) u104 104),(R u8 Z363 8)⟩,⟨Z1432,(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),Z1432,Z1432⟩,⟨bk109.2.1.1.1.1,(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3087,(zp false [6,17,27] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [38,55] [32] 0 1 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u104 104),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1615,(zp true [22,26,41] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.2.2.1.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3309,(zp false [9,53,63] [] 0 0 (by decide)),Z3309,Z3309⟩⟩,⟨⟨(R u22 Z1113 22),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u126 126),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1862,(zp true [26,37,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.1.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3635,(zp false [18,20,27] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 2 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1306,(zp true [14,26,41] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2204,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z2204,Z2204⟩,⟨(R Z2891 u104 104),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [26,31] [32] 0 1 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u104 104),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1490,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u84 84) u126 126),Z1490,Z1490⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,39] [46] 0 0 (by decide)) u104 104),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3105,(zp false [6,20,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z979,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),Z979,Z979⟩,⟨(R u16 Z1641 16),(zp true [22,31,47] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.2.1.1.1.1,(zp false [20,33] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3335,(zp false [17,20,51] [] 0 0 (by decide)),Z3335,Z3335⟩⟩,⟨⟨Z1166,(R (zp true [11,31,55] [] 0 0 (by decide)) u76 76),Z1166,Z1166⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2781 u126 126),(R (zp false [39,53] [46] 0 1 (by decide)) u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3707,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (zp true [11,41] [16] 1 0 (by decide)) u76 76),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1360,(zp true [14,31,55] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.2,(zp true [37,38,47] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z2971 u26 26),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [28,59] [32] 0 1 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u22 Z1528 22),(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u127 127),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨Z2435,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),Z2435,Z2435⟩,⟨Z3179,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u94 94) u104 104),Z3179,Z3179⟩⟩,⟨⟨Z997,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u84 84),Z997,Z997⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,38,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2626,(zp false [23,33] [40] 1 0 (by decide)),Z2626,Z2626⟩,⟨Z3495,(zp false [17,27,30] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1185,(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),Z1185,Z1185⟩,⟨(R u70 Z1989 70),(zp true [28,47,59] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2813,(zp false [3,6,33] [] 0 0 (by decide)),Z2813,Z2813⟩,⟨Z3762,(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 48 4 (by decide)),(zp false [18,53,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1190,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1190,Z1190⟩,⟨Z2018,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),Z2018,Z2018⟩,⟨Z2823,(zp false [3,9,23] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk65.2.2.2.1.1⟩,⟨Z1369,(zp true [14,35,47] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨bk107.2.1.1.2.1.2,(zp true [37,41,59] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2986,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2986,Z2986⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [31,38] [16] 1 0 (by decide)),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u94 94) u104 104),bk109.1.1.1.1.1⟩,⟨Z1575,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u84 84) u126 126),Z1575,Z1575⟩,⟨(R Z2484 u80 80),(zp false [9,20] [40] 1 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3234,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z3234,Z3234⟩⟩,⟨⟨Z1002,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),Z1002,Z1002⟩,⟨Z1755,(zp true [22,41,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2648,(zp false [23,53] [40] 1 0 (by decide)),Z2648,Z2648⟩,⟨Z3503,(zp false [17,27,57] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 55 2 (by decide)),(R (zp false [20,27,39] [] 0 0 (by decide)) u104 104),(R u65 Z34 65)⟩,⟨(R u8 Z1209 8),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u76 76) u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2057,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z2057,Z2057⟩,⟨Z2849,(zp false [3,17,57] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨Z346,(zp true [14,41] [32] 0 1 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),Z346⟩,⟨Z1411,(zp true [14,47,55] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3067,(R (zp false [3,39,63] [] 0 0 (by decide)) u104 104),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z784 16),(zp true [37,38] [32] 0 1 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),(R u16 Z784 16)⟩,⟨Z1592,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1592,Z1592⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,54] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3276,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z3276,Z3276⟩⟩,⟨⟨(R Z1093 u86 86),(R (zp true [11,22,55] [] 0 0 (by decide)) u76 76),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨bk107.1.2.1.1.1,(zp true [26,28,55] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R Z2677 u84 84),(zp false [27,54] [40] 1 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3579,(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 1 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R Z1275 u26 26),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2870,(zp false [3,20,30] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (R (zp true [19,61] [16] 1 0 (by decide)) u84 84) u126 126),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u8 (R Z376 u6 6) 8)⟩,⟨(R Z1439 u26 26),(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,17] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3094,(zp false [6,17,53] [] 0 0 (by decide)),Z3094,Z3094⟩⟩,⟨⟨Z883,(zp true [41,47] [32] 0 1 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),Z883⟩,⟨(R Z1624 u127 127),(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨(R (R Z3314 u126 126) u127 127),(zp false [17,18,30] [] 0 0 (by decide)),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z1152,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1152,Z1152⟩,⟨Z1879,(zp true [26,41,55] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3653,(zp false [18,20,63] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R (zp true [11,19] [16] 1 0 (by decide)) u76 76) u84 84),(zp false [20,54,57] [] 0 0 (by decide)),(R u8 Z159 8)⟩,⟨(R u90 Z1342 90),(zp true [14,28,35] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [35,38,62] [] 0 0 (by decide)) u127 127),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [26,47] [32] 0 1 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1507,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1507,Z1507⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,63] [46] 0 1 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [6,23,39] [] 0 0 (by decide)) u104 104),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z984 u84 84),(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1656,(zp true [22,35,41] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3397,(zp false [17,23,27] [] 0 0 (by decide)),Z3397,Z3397⟩⟩,⟨⟨Z1173,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1173,Z1173⟩,⟨Z1949,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z1949,Z1949⟩,⟨(R (R Z2786 u86 86) u126 126),(zp false [53,54] [46] 0 1 (by decide)),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,⟨Z3715,(zp false [18,27,63] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 51 2 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1194,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1194,Z1194⟩,⟨(R Z2043 u104 104),(zp true [31,35,37] [] 0 0 (by decide)),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2837 u127 127),(zp false [3,17,18] [] 0 0 (by decide)),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (zp true [11,61] [32] 0 1 (by decide)) u76 76) u126 126),(zp false [23,30,57] [] 0 0 (by decide)),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1385,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1385,Z1385⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [3,30,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [31,47] [16] 1 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1580,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1580,Z1580⟩,⟨bk49.1.1.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3264,(zp false [6,51,54] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z1006,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u76 76) u84 84),Z1006,Z1006⟩,⟨Z1774,(zp true [22,47,55] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2652,(zp false [23,63] [46] 0 1 (by decide)),Z2652,Z2652⟩,⟨Z3522,(R (R (zp false [17,29,39] [] 0 0 (by decide)) u94 94) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 57 0 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u22 Z1214 22),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2061,(zp true [31,38,55] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2853,(zp false [3,18,27] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R Z350 u72 72),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(zp false [23,57,63] [] 0 0 (by decide)),(R Z350 u72 72)⟩,⟨Z1419,(zp true [14,55,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk45.1.2.2.1.1,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3075,(zp false [3,53,54] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(zp true [37,55] [32] 0 1 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1601,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u84 84) u126 126),Z1601,Z1601⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,63] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3280,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z3280,Z3280⟩⟩,⟨⟨(R u22 Z1099 22),(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1849,(zp true [26,31,55] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2681,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2681,Z2681⟩,⟨Z3589,(zp false [17,51,53] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 61 2 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u90 Z1281 90),(zp true [14,22,47] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2175,(R (zp true [31,59,61] [] 0 0 (by decide)) u126 126),Z2175,Z2175⟩,⟨Z2879,(zp false [3,20,53] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [22,41] [32] 0 1 (by decide)),(R (zp false [27,30,39] [] 0 0 (by decide)) u104 104),bk65.2.2.2.2.1.1⟩,⟨(R u90 Z1452 90),(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk109.1.2.1.1.2,(zp false [3,23] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3098,(zp false [6,18,53] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(zp true [47,59] [32] 0 1 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),(R (R Z932 u84 84) u86 86)⟩,⟨(R u16 Z1628 16),(zp true [22,28,38] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.2.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3318,(zp false [17,18,54] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z1159,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u76 76) u126 126),Z1159,Z1159⟩,⟨(R Z1886 u104 104),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2748,(zp false [30,51] [46] 0 1 (by decide)),Z2748,Z2748⟩,⟨Z3672,(R (zp false [18,23,39] [] 0 0 (by decide)) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1349 90),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2942,(R (zp false [3,27,39] [] 0 0 (by decide)) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u104 104),(R u16 Z576 16)⟩,⟨(R Z1514 u94 94),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [6,20] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3165,(R (zp false [6,27,39] [] 0 0 (by decide)) u104 104),Z3165,Z3165⟩⟩,⟨⟨Z990,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z990,Z990⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp true [22,35,62] [] 0 0 (by decide)) u127 127),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.2.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3417,(R (zp false [17,23,39] [] 0 0 (by decide)) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z1178,(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),Z1178,Z1178⟩,⟨(R Z1967 u6 6),(zp true [28,35,55] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2797,(zp false [53,63] [46] 0 1 (by decide)),Z2797,Z2797⟩,⟨Z3721,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 53 1 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1198,(R (R (zp true [11,41,62] [] 0 0 (by decide)) u76 76) u127 127),Z1198,Z1198⟩,⟨Z2048,(zp true [31,35,55] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2841,(zp false [3,17,27] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z309 8),(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),(zp false [23,33,63] [] 0 0 (by decide)),(R u8 Z309 8)⟩,⟨Z1393,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1393,Z1393⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z764,(zp true [31,59] [32] 0 1 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z764⟩,⟨Z1584,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3268,(zp false [9,17,20] [] 0 0 (by decide)),Z3268,Z3268⟩⟩,⟨⟨Z1042,(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),Z1042,Z1042⟩,⟨Z1781,(zp true [22,55,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2660,(zp false [24,63] [46] 0 1 (by decide)),Z2660,Z2660⟩,⟨Z3533,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3533,Z3533⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 2 (by decide)),(R (R (zp false [20,29,39] [] 0 0 (by decide)) u94 94) u104 104),bk65.1.2.1.2.2.1⟩,⟨(R u8 Z1220 8),(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2065 8),(zp true [31,41,47] [] 0 0 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2857,(zp false [3,18,51] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R u8 Z360 8),(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u8 Z360 8)⟩,⟨Z1423,(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),Z1423,Z1423⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3080,(zp false [6,17,18] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [38,41] [32] 0 1 (by decide)),(R (zp false [39,51,54] [] 0 0 (by decide)) u104 104),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1609,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u126 126) u127 127),Z1609,Z1609⟩,⟨(R u113 Z2521 113),(zp false [18,23] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3284,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z3284,Z3284⟩⟩,⟨⟨(R u22 Z1106 22),(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1856,(zp true [26,35,55] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3620,(zp false [17,53,57] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 62 0 (by decide)),(R (zp false [20,39,63] [] 0 0 (by decide)) u104 104),bk65.2.1.1.2.1.1⟩,⟨(R u90 Z1287 90),(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2201,(zp true [35,37,47] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2888,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2888,Z2888⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),(zp false [27,33,63] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26)⟩,⟨Z1468,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Z1468,Z1468⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,30] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3102,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩,⟨⟨Z959,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z959,Z959⟩,⟨(R u16 Z1637 16),(zp true [22,28,59] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3326,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z1163,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1163,Z1163⟩,⟨bk45.1.1.2.2.1,(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2755,(R (zp false [33,39] [40] 1 0 (by decide)) u104 104),Z2755,Z2755⟩,⟨Z3683,(zp false [18,23,63] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(zp false [23,27,51] [] 0 0 (by decide)),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [14,31,38] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2958,(zp false [3,27,57] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z618,(zp true [28,47] [16] 1 0 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z618⟩,⟨Z1518,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1518,Z1518⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3174,(zp false [6,27,63] [] 0 0 (by decide)),Z3174,Z3174⟩⟩,⟨⟨Z994,(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),Z994,Z994⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3488,(zp false [17,23,57] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z1182,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1182,Z1182⟩,⟨(R u70 Z1979 70),(zp true [28,38,55] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2810,(zp false [3,6,18] [] 0 0 (by decide)),Z2810,Z2810⟩,⟨Z3759,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 54 2 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u22 Z1203 22),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u127 127),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u8 Z2053 8),(zp true [31,37,38] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2845,(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),Z2845,Z2845⟩⟩,⟨⟨Z341,(zp true [14,31] [32] 0 1 (by decide)),(R (zp false [23,39,63] [] 0 0 (by decide)) u104 104),Z341⟩,⟨Z1407,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1407,Z1407⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R Z3047 u127 127),(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [35,37] [32] 0 1 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),(R Z775 u80 80)⟩,⟨Z1588,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1588,Z1588⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3272,(zp false [9,20,23] [] 0 0 (by decide)),Z3272,Z3272⟩⟩,⟨⟨Z1083,(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),Z1083,Z1083⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [22,59,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2668,(zp false [27,51] [40] 1 0 (by decide)),Z2668,Z2668⟩,⟨Z3553,(zp false [17,30,53] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(m.conC 8 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u86 86),(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),(R (R (R Z1250 u72 72) u84 84) u86 86),(R (R (R Z1250 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2069 8),(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2865,(zp false [3,18,63] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1433,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),Z1433,Z1433⟩,⟨bk109.1.2.2.1.2,(R (zp true [55,59,62] [] 0 0 (by decide)) u127 127),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3089,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [38,59] [32] 0 1 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u104 104),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1620 u127 127),(zp true [22,26,47] [] 0 0 (by decide)),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3310,(zp false [17,18,20] [] 0 0 (by decide)),Z3310,Z3310⟩⟩,⟨⟨(R u22 (R Z1119 u6 6) 22),(R (R (zp true [11,26,62] [] 0 0 (by decide)) u76 76) u127 127),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨Z1863,(zp true [26,37,55] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.2.1.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3637,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 62 3 (by decide)),(zp false [20,51,63] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u90 Z1335 90),(zp true [14,26,47] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2205,(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),Z2205,Z2205⟩,⟨(R Z2892 u104 104),(zp false [3,23,53] [] 0 0 (by decide)),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [26,37] [32] 0 1 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨Z1503,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u127 127),Z1503,Z1503⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [6,20,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z980,(R (R (zp true [61,62] [32] 0 1 (by decide)) u126 126) u127 127),Z980,Z980⟩,⟨(R u16 Z1642 16),(zp true [22,31,59] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3337,(zp false [17,20,53] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨Z1167,(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),Z1167,Z1167⟩,⟨bk109.1.1.2.2.2.2,(zp true [28,31,37] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R Z2782 u86 86) u126 126),(R (zp false [39,63] [46] 0 1 (by decide)) u104 104),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,⟨Z3708,(R (zp false [18,27,39] [] 0 0 (by decide)) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u94 94) u104 104),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1361,(zp true [14,31,59] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.2.1.1.2.1.1,(zp true [37,38,55] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z2972 u26 26),(R (R (zp false [3,29,39] [] 0 0 (by decide)) u94 94) u104 104),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u22 Z1534 22),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u16 Z2455 16),(zp false [6,51] [46] 0 1 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3181,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z3181,Z3181⟩⟩,⟨⟨Z998,(R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84),Z998,Z998⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [22,38,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2628,(R (zp false [23,39] [40] 1 0 (by decide)) u104 104),Z2628,Z2628⟩,⟨Z3496,(R (zp false [17,27,39] [] 0 0 (by decide)) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z1186,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u76 76) u126 126),Z1186,Z1186⟩,⟨(R Z1990 u104 104),(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2816,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),Z2816,Z2816⟩,⟨Z3763,(R (zp false [18,39,53] [] 0 0 (by decide)) u104 104),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 48 5 (by decide)),(zp false [18,53,63] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z1191,(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),Z1191,Z1191⟩,⟨Z2020,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),Z2020,Z2020⟩,⟨(R Z2834 u127 127),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,59] [16] 1 0 (by decide)) u76 76),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk65.2.1.2.2.2.2⟩,⟨Z1371,(zp true [14,35,55] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R (zp true [37,41,62] [] 0 0 (by decide)) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2987 90),(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [31,38] [32] 0 1 (by decide)),(R (R (zp false [29,39,54] [] 0 0 (by decide)) u94 94) u104 104),bk109.1.1.1.2.2.2⟩,⟨Z1576,(R (R (zp true [19,35,62] [] 0 0 (by decide)) u84 84) u127 127),Z1576,Z1576⟩,⟨(R (R Z2485 u80 80) u104 104),(zp false [17,18] [46] 0 1 (by decide)),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3235,(R (zp false [6,39,57] [] 0 0 (by decide)) u104 104),Z3235,Z3235⟩⟩,⟨⟨Z1003,(R (R (zp true [11,19,38] [] 0 0 (by decide)) u76 76) u84 84),Z1003,Z1003⟩,⟨Z1756,(zp true [22,41,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2649,(zp false [23,53] [46] 0 1 (by decide)),Z2649,Z2649⟩,⟨Z3506,(zp false [17,27,63] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,(zb 55 3 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),Z35⟩,⟨(R u8 Z1211 8),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u76 76) u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2058 8),(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2850,(zp false [3,17,63] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R Z347 u72 72),(zp true [14,47] [32] 0 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),(R Z347 u72 72)⟩,⟨Z1412,(zp true [14,47,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3070,(zp false [3,51,53] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [37,41] [16] 1 0 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1593,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u126 126),Z1593,Z1593⟩,⟨bk113.1.1.2.1.1,(zp false [17,54] [46] 0 1 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3277,(zp false [9,23,30] [] 0 0 (by decide)),Z3277,Z3277⟩⟩,⟨⟨Z1094,(R (zp true [11,22,59] [] 0 0 (by decide)) u76 76),Z1094,Z1094⟩,⟨Z1837,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1837,Z1837⟩,⟨(R Z2678 u84 84),(zp false [27,54] [46] 0 1 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3582,(R (zp false [17,39,53] [] 0 0 (by decide)) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,(zb 61 0 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),Z88⟩,⟨(R Z1276 u26 26),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [31,55,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2873,(zp false [3,20,33] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [22,35] [32] 0 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1440 90),(R (zp true [19,22,59] [] 0 0 (by decide)) u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk109.1.2.2.1.1,(zp false [3,18] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3095,(zp false [6,17,54] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨(R u22 Z895 22),(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),(zp false [51,54,57] [] 0 0 (by decide)),(R u22 Z895 22)⟩,⟨Z1625,(zp true [22,28,31] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,63] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨(R Z3315 u127 127),(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z1154,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),Z1154,Z1154⟩,⟨Z1883,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),Z1883,Z1883⟩,⟨Z2731,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),Z2731,Z2731⟩,⟨Z3654,(zp false [18,23,27] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),(zp false [20,57,63] [] 0 0 (by decide)),(R u8 Z160 8)⟩,⟨(R u90 Z1343 90),(zp true [14,28,38] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.1.2.1.2.2.1,(zp true [35,41,55] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,24,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [26,55] [16] 1 0 (by decide)),(zp false [27,53,63] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1509,(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),Z1509,Z1509⟩,⟨bk109.2.1.2.2.1,(zp false [6,17] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [6,23,51] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z985 u84 84),(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1658,(zp true [22,35,55] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3399,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3399,Z3399⟩⟩,⟨⟨Z1175,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1175,Z1175⟩,⟨Z1955,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z1955,Z1955⟩,⟨Z2787,(zp false [53,57] [40] 1 0 (by decide)),Z2787,Z2787⟩,⟨Z3716,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 51 3 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1195,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z1195,Z1195⟩,⟨(R Z2044 u104 104),(zp true [31,35,38] [] 0 0 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2838 u127 127),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (zp true [11,62] [16] 1 0 (by decide)) u76 76) u127 127),(R (zp false [23,33,39] [] 0 0 (by decide)) u104 104),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1387,(zp true [14,37,41] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [37,47,62] [] 0 0 (by decide)) u127 127),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,30,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [31,47] [32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1581,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1581,Z1581⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3265,(zp false [6,51,57] [] 0 0 (by decide)),Z3265,Z3265⟩⟩,⟨⟨Z1007,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u84 84),Z1007,Z1007⟩,⟨Z1778,(zp true [22,47,59] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2653,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),Z2653,Z2653⟩,⟨Z3525,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 57 1 (by decide)),(zp false [20,27,63] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u22 (R u8 Z1215 8) 22),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2062 8),(zp true [31,38,59] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2854,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2854,Z2854⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R Z351 u72 72)⟩,⟨Z1420,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1420,Z1420⟩,⟨bk45.1.2.1.2.2.1,(zp true [47,55,59] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3077,(zp false [3,53,57] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(zp true [37,59] [32] 0 1 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1603,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u127 127),Z1603,Z1603⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,63] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3281,(zp false [9,27,53] [] 0 0 (by decide)),Z3281,Z3281⟩⟩,⟨⟨(R u22 Z1100 22),(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1850,(zp true [26,31,59] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [29,39] [40] 1 0 (by decide)) u94 94) u104 104),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3609,(zp false [17,51,54] [] 0 0 (by decide)),Z3609,Z3609⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 61 3 (by decide)),(R (zp false [20,39,51] [] 0 0 (by decide)) u104 104),bk65.2.1.1.2.2.2⟩,⟨(R u90 Z1283 90),(zp true [14,22,55] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2176,(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),Z2176,Z2176⟩,⟨Z2881,(zp false [3,20,57] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨Z455,(zp true [22,47] [16] 1 0 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),Z455⟩,⟨(R (R Z1464 u76 76) u84 84),(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨bk109.2.1.2.1.1,(zp false [3,27] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3099,(zp false [6,18,54] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨Z941,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z941,Z941⟩,⟨Z1629,(zp true [22,28,41] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3320,(zp false [17,18,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z1160,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u76 76) u127 127),Z1160,Z1160⟩,⟨Z1887,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1887,Z1887⟩,⟨(R u22 Z2749 22),(zp false [30,53] [46] 0 1 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3675,(zp false [18,23,51] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),(zp false [23,27,30] [] 0 0 (by decide)),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1353 90),(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2946,(zp false [3,27,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z577 16),(zp true [28,31] [16] 1 0 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R u16 Z577 16)⟩,⟨(R Z1515 u94 94),(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,20] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3169,(zp false [6,27,51] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z991,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z991,Z991⟩,⟨(R Z1673 u94 94),(zp true [22,37,38] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3418,(zp false [17,23,51] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z1179,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u76 76) u126 126),Z1179,Z1179⟩,⟨(R Z1968 u6 6),(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2806,(zp false [54,63] [46] 0 1 (by decide)),Z2806,Z2806⟩,⟨Z3735,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 53 4 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1199,(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),Z1199,Z1199⟩,⟨Z2050,(zp true [31,35,59] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2842,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2842,Z2842⟩⟩,⟨⟨(R u8 Z310 8),(zp true [14,26] [16] 1 0 (by decide)),(R (zp false [23,39,51] [] 0 0 (by decide)) u104 104),(R u8 Z310 8)⟩,⟨Z1394,(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),Z1394,Z1394⟩,⟨bk43.2.1.1.2.2.2,(zp true [38,41,47] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R Z772 u80 80)⟩,⟨Z1585,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1585,Z1585⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3269,(zp false [9,17,23] [] 0 0 (by decide)),Z3269,Z3269⟩⟩,⟨⟨(R u22 Z1044 22),(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1782,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z1782,Z1782⟩,⟨Z2662,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2662,Z2662⟩,⟨Z3536,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 59 0 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨Z1236,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1236,Z1236⟩,⟨Z2066,(zp true [31,41,55] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2858,(zp false [3,18,53] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1430,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1430,Z1430⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3083,(zp false [6,17,20] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [38,47] [16] 1 0 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u104 104),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1610,(zp true [22,26,28] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2522,(zp false [18,27] [46] 0 1 (by decide)),Z2522,Z2522⟩,⟨Z3307,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z3307,Z3307⟩⟩,⟨⟨(R u22 Z1108 22),(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1858,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z1858,Z1858⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3632,(zp false [17,53,63] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 6 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u90 Z1290 90),(zp true [14,26,28] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2202,(zp true [35,37,55] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R Z2889 u104 104),(zp false [3,23,33] [] 0 0 (by decide)),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R (zp false [27,39,51] [] 0 0 (by decide)) u104 104),(R (R Z485 u14 14) u26 26)⟩,⟨Z1471,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),Z1471,Z1471⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,39] [40] 0 0 (by decide)) u104 104),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3103,(R (zp false [6,20,39] [] 0 0 (by decide)) u104 104),Z3103,Z3103⟩⟩,⟨⟨Z960,(zp true [55,59] [16] 1 0 (by decide)),Z960,Z960⟩,⟨Z1638,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z1638,Z1638⟩,⟨bk113.1.2.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3328,(zp false [17,20,30] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z1164,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1164,Z1164⟩,⟨bk109.1.1.2.1.1,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2763,(R (zp false [39,51] [40] 1 0 (by decide)) u104 104),Z2763,Z2763⟩,⟨Z3684,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(zp false [23,27,53] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [14,31,41] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z2968 u26 26),(zp false [3,27,63] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,47] [32] 0 1 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),bk45.1.1.1.2.2.1⟩,⟨(R u22 Z1521 22),(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3176,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨Z995,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u126 126),Z995,Z995⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,37,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3489,(zp false [17,23,63] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨Z1183,(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),Z1183,Z1183⟩,⟨(R u70 Z1987 70),(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2811,(zp false [3,6,27] [] 0 0 (by decide)),Z2811,Z2811⟩,⟨Z3760,(zp false [18,30,51] [] 0 0 (by decide)),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 3 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨(R u22 (R u8 Z1204 8) 22),(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2054,(zp true [31,37,41] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2846,(zp false [3,17,51] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z343,(zp true [14,35] [32] 0 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),Z343⟩,⟨Z1408,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z1408,Z1408⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3052,(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z776,(zp true [35,55] [32] 0 1 (by decide)),(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),Z776⟩,⟨Z1589,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1589,Z1589⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3273,(zp false [9,20,27] [] 0 0 (by decide)),Z3273,Z3273⟩⟩,⟨⟨(R Z1089 u86 86),(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2671,(zp false [27,51] [46] 0 1 (by decide)),Z2671,Z2671⟩,⟨Z3555,(zp false [17,30,63] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 59 3 (by decide)),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R (R Z1251 u72 72) u86 86),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [31,47,55] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2866,(zp false [3,20,23] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z371 8) 16)⟩,⟨(R Z1434 u26 26),(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk109.2.1.1.2.1,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3090,(zp false [6,17,30] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [38,61] [32] 0 0 (by decide)) u126 126),(R (zp false [39,57,63] [] 0 0 (by decide)) u104 104),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1621 u127 127),(zp true [22,26,55] [] 0 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk49.1.2.1.2.1,(zp false [18,51] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨(R (R Z3311 u126 126) u127 127),(zp false [17,18,23] [] 0 0 (by decide)),(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨Z1148,(R (zp true [11,28,31] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨Z1867,(zp true [26,38,47] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3639,(zp false [18,20,51] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,(zb 62 4 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),Z139⟩,⟨(R u90 Z1336 90),(zp true [14,26,55] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2206,(zp true [35,38,47] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk49.2.2.2.1.2.2,(zp false [3,23,57] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [26,38] [32] 0 1 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1504,(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),Z1504,Z1504⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨bk45.2.2.2.1.2.2,(zp false [6,20,57] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨Z981,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),Z981,Z981⟩,⟨(R u16 Z1644 16),(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.2.1.2.1,(R (zp false [20,39] [46] 0 1 (by decide)) u104 104),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3339,(zp false [17,20,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z1168,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u76 76) u126 126),Z1168,Z1168⟩,⟨bk109.1.1.2.2.2.1,(zp true [28,31,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2783 u86 86),(zp false [51,53] [40] 1 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3710,(zp false [18,27,51] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1362,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1362,Z1362⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2975,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [31,35] [16] 1 0 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1572,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1572,Z1572⟩,⟨Z2456,(zp false [6,53] [46] 0 1 (by decide)),Z2456,Z2456⟩,⟨Z3182,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z3182,Z3182⟩⟩,⟨⟨Z999,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),Z999,Z999⟩,⟨Z1731,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1731,Z1731⟩,⟨Z2645,(R (zp false [23,39] [46] 0 1 (by decide)) u104 104),Z2645,Z2645⟩,⟨Z3498,(zp false [17,27,51] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z1187,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u76 76) u127 127),Z1187,Z1187⟩,⟨Z1996,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z1996,Z1996⟩,⟨Z2817,(zp false [3,6,51] [] 0 0 (by decide)),Z2817,Z2817⟩,⟨Z3765,(zp false [18,51,53] [] 0 0 (by decide)),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 51 0 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1192,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u76 76) u126 126),Z1192,Z1192⟩,⟨Z2021,(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),Z2021,Z2021⟩,⟨(R Z2835 u127 127),(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),(zp false [23,30,33] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1377,(zp true [14,35,59] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨Z2242,(zp true [37,47,55] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u90 Z2988 90),(zp false [3,30,33] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [31,41] [16] 1 0 (by decide)),(R (R (zp false [29,39,57] [] 0 0 (by decide)) u94 94) u104 104),bk109.1.1.1.2.2.1⟩,⟨Z1578,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1578,Z1578⟩,⟨(R (R Z2486 u80 80) u104 104),(zp false [17,20] [40] 1 0 (by decide)),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3236,(R (zp false [6,39,63] [] 0 0 (by decide)) u104 104),Z3236,Z3236⟩⟩,⟨⟨Z1004,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),Z1004,Z1004⟩,⟨Z1768,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1768,Z1768⟩,⟨Z2650,(zp false [23,54] [40] 1 0 (by decide)),Z2650,Z2650⟩,⟨Z3519,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 9 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u22 Z1212 22),(R (R (R (zp true [11,61,62] [] 0 0 (by decide)) u76 76) u126 126) u127 127),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u8 Z2059 8),(zp true [31,38,41] [] 0 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2851,(zp false [3,18,20] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R Z348 u72 72),(zp true [14,55] [32] 0 1 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),(R Z348 u72 72)⟩,⟨Z1413,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1413,Z1413⟩,⟨bk45.1.2.2.2.1,(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3073,(zp false [3,51,54] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [37,41] [32] 0 1 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1599,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u127 127),Z1599,Z1599⟩,⟨bk113.1.2.1.1.1,(zp false [17,57] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3278,(R (zp false [9,23,39] [] 0 0 (by decide)) u104 104),Z3278,Z3278⟩⟩,⟨⟨(R u22 Z1096 22),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u76 76) u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1838,(zp true [26,31,38] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨(R Z2679 u84 84),(zp false [27,63] [46] 0 1 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3585,(R (zp false [17,39,54] [] 0 0 (by decide)) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 61 1 (by decide)),(R (zp false [20,33,39] [] 0 0 (by decide)) u104 104),bk1.2.1.2.1.1⟩,⟨(R Z1278 u26 26),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2155,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),Z2155,Z2155⟩,⟨Z2875,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),Z2875,Z2875⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [22,37] [32] 0 1 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1443 90),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3096,(zp false [6,17,63] [] 0 0 (by decide)),Z3096,Z3096⟩⟩,⟨⟨(R Z907 u26 26),(zp true [47,55] [16] 1 0 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),(R Z907 u26 26)⟩,⟨Z1626,(zp true [22,28,35] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨(R Z3316 u126 126),(zp false [17,18,51] [] 0 0 (by decide)),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z1155,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z1155,Z1155⟩,⟨(R Z1884 u104 104),(zp true [26,47,55] [] 0 0 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2734,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z2734,Z2734⟩,⟨Z3656,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z161,(R (zp true [11,22] [16] 1 0 (by decide)) u76 76),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z161⟩,⟨(R u90 Z1347 90),(zp true [14,28,47] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2225 43),(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [26,55] [32] 0 1 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1510,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u127 127),Z1510,Z1510⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [6,17] [46] 0 1 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3153 u126 126) u127 127),(zp false [6,24,54] [] 0 0 (by decide)),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1660,(zp true [22,35,59] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3412,(zp false [17,23,30] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z1176,(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),Z1176,Z1176⟩,⟨(R Z1965 u6 6),(zp true [28,35,38] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2795,(zp false [53,57] [46] 0 1 (by decide)),Z2795,Z2795⟩,⟨Z3718,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 51 4 (by decide)),(R (zp false [20,23,39] [] 0 0 (by decide)) u104 104),bk65.1.1.1.1.1⟩,⟨Z1196,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z1196,Z1196⟩,⟨(R Z2046 u104 104),(zp true [31,35,41] [] 0 0 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R Z2839 u127 127),(zp false [3,17,23] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z300,(R (R (zp true [11,62] [32] 0 1 (by decide)) u76 76) u127 127),(zp false [23,33,51] [] 0 0 (by decide)),Z300⟩,⟨Z1388,(zp true [14,37,55] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk43.2.1.2.1.1,(zp true [37,55,59] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,30,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z724,(zp true [31,55] [16] 1 0 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z724⟩,⟨Z1582,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u84 84) u126 126),Z1582,Z1582⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,27] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3266,(zp false [6,53,57] [] 0 0 (by decide)),Z3266,Z3266⟩⟩,⟨⟨Z1008,(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84) u126 126),Z1008,Z1008⟩,⟨Z1779,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1779,Z1779⟩,⟨Z2654,(zp false [24,53] [40] 1 0 (by decide)),Z2654,Z2654⟩,⟨Z3527,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 57 3 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨(R u22 Z1216 22),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2063,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z2063,Z2063⟩,⟨Z2855,(zp false [3,18,30] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),(zp false [24,27,53] [] 0 0 (by decide)),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1421,(R (zp true [14,55,62] [] 0 0 (by decide)) u127 127),Z1421,Z1421⟩,⟨bk45.1.2.1.2.1,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3078,(zp false [3,53,63] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(zp false [33,57,63] [] 0 0 (by decide)),(R u16 Z796 16)⟩,⟨Z1604,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u126 126),Z1604,Z1604⟩,⟨bk113.1.2.1.1.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3282,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z3282,Z3282⟩⟩,⟨⟨(R u22 Z1102 22),(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1851,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1851,Z1851⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [29,39] [46] 0 1 (by decide)) u94 94) u104 104),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3613,(zp false [17,51,63] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 61 4 (by decide)),(R (zp false [20,39,53] [] 0 0 (by decide)) u104 104),bk65.2.1.2.1.1⟩,⟨(R u90 Z1284 90),(zp true [14,22,59] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2177,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z2177,Z2177⟩,⟨Z2884,(zp false [3,20,63] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨Z459,(zp true [22,47] [32] 0 1 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),Z459⟩,⟨Z1466,(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),Z1466,Z1466⟩,⟨(R u109 Z2328 109),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3100,(zp false [6,20,23] [] 0 0 (by decide)),Z3100,Z3100⟩⟩,⟨⟨Z957,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z957,Z957⟩,⟨(R u16 Z1631 16),(zp true [22,28,47] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,27] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3322,(zp false [17,20,23] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z1161,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1161,Z1161⟩,⟨(R Z1888 u104 104),(zp true [26,55,59] [] 0 0 (by decide)),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u22 Z2750 22),(zp false [30,54] [46] 0 1 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3677,(zp false [18,23,53] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),(zp false [23,27,33] [] 0 0 (by decide)),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [14,31,35] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk107.2.1.1.1.1,(zp true [35,55,59] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2947,(zp false [3,27,53] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R u16 Z582 16),(zp true [28,31] [32] 0 1 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u16 Z582 16)⟩,⟨(R Z1516 u94 94),(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [6,27] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3171,(zp false [6,27,53] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z992,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),Z992,Z992⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [22,37,47] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk113.2.1.2.1.1,(zp false [20,63] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3437,(zp false [17,23,53] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z1180,(R (R (zp true [11,35,62] [] 0 0 (by decide)) u76 76) u127 127),Z1180,Z1180⟩,⟨(R Z1969 u6 6),(zp true [28,37,41] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2807,(zp false [57,63] [46] 0 1 (by decide)),Z2807,Z2807⟩,⟨Z3756,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 54 0 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1200,(R (zp true [11,47,59] [] 0 0 (by decide)) u76 76),Z1200,Z1200⟩,⟨Z2051,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z2051,Z2051⟩,⟨Z2843,(zp false [3,17,30] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z320,(zp true [14,26] [32] 0 1 (by decide)),(R (zp false [23,39,53] [] 0 0 (by decide)) u104 104),Z320⟩,⟨Z1395,(zp true [14,38,47] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk43.2.1.1.2.2.1,(zp true [38,47,55] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [3,33,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),(R Z773 u80 80)⟩,⟨Z1586,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),Z1586,Z1586⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3270,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z3270,Z3270⟩⟩,⟨⟨Z1068,(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),Z1068,Z1068⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [22,55,62] [] 0 0 (by decide)) u127 127),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2665,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z2665,Z2665⟩,⟨Z3540,(R (zp false [17,30,39] [] 0 0 (by decide)) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 59 1 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2067 8),(zp true [31,41,59] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2859,(zp false [3,18,54] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(zp false [24,30,53] [] 0 0 (by decide)),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1431,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1431,Z1431⟩,⟨bk109.1.2.2.2.1,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3085,(zp false [6,17,23] [] 0 0 (by decide)),Z3085,Z3085⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [38,47] [32] 0 1 (by decide)),(R (zp false [39,53,54] [] 0 0 (by decide)) u104 104),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1612,(zp true [22,26,31] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3308,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z3308,Z3308⟩⟩,⟨⟨(R u22 Z1110 22),(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1859,(zp true [26,37,41] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3633,(zp false [18,20,23] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 62 1 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1293,(zp true [14,26,31] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2203,(zp true [35,37,59] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R Z2890 u104 104),(R (zp false [3,23,39] [] 0 0 (by decide)) u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),(R (zp false [27,39,53] [] 0 0 (by decide)) u104 104),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1477,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1477,Z1477⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3104,(zp false [6,20,51] [] 0 0 (by decide)),Z3104,Z3104⟩⟩,⟨⟨Z962,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z962,Z962⟩,⟨(R u16 Z1639 16),(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,30] [46] 0 1 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3333,(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z1165,(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),Z1165,Z1165⟩,⟨bk109.1.1.2.2.1,(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2772,(R (zp false [39,53] [40] 1 0 (by decide)) u104 104),Z2772,Z2772⟩,⟨Z3688,(zp false [18,24,53] [] 0 0 (by decide)),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [14,31,47] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z2970 u26 26),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [28,55] [16] 1 0 (by decide)),(R (R (zp false [29,33,39] [] 0 0 (by decide)) u94 94) u104 104),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1523,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u84 84) u126 126),Z1523,Z1523⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,30] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3177,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z3177,Z3177⟩⟩,⟨⟨Z996,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u76 76) u127 127),Z996,Z996⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,38,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3493,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩,⟨⟨Z1184,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1184,Z1184⟩,⟨(R u70 Z1988 70),(zp true [28,47,55] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2812,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2812,Z2812⟩,⟨Z3761,(zp false [18,30,53] [] 0 0 (by decide)),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 54 5 (by decide)),(zp false [20,27,30] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R u22 Z1205 22),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u76 76) u126 126),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2055,(zp true [31,37,47] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2847,(zp false [3,17,53] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z344,(zp true [14,37] [32] 0 1 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),Z344⟩,⟨Z1409,(zp true [14,41,47] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.2.1.2.2.1.1,(zp true [41,47,55] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3063,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),Z3063,Z3063⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),(zp false [30,33,51] [] 0 0 (by decide)),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1590,(R (R (zp true [19,41,62] [] 0 0 (by decide)) u84 84) u127 127),Z1590,Z1590⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3274,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z3274,Z3274⟩⟩,⟨⟨(R Z1090 u86 86),(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,28,31] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2675,(zp false [27,53] [40] 1 0 (by decide)),Z2675,Z2675⟩,⟨Z3557,(R (zp false [17,33,39] [] 0 0 (by decide)) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 59 4 (by decide)),(R (zp false [20,30,39] [] 0 0 (by decide)) u104 104),bk65.1.2.2.1.2.2⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u84 84) u126 126),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [31,47,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2867,(zp false [3,20,27] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u8 Z372 8),(R (zp true [19,59] [16] 1 0 (by decide)) u84 84),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u94 94) u104 104),(R u8 Z372 8)⟩,⟨(R Z1435 u26 26),(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3091,(R (zp false [6,17,39] [] 0 0 (by decide)) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(zp false [51,53,54] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1622 u127 127),(zp true [22,26,59] [] 0 0 (by decide)),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk49.1.2.2.2.1,(zp false [18,53] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨(R (R Z3312 u126 126) u127 127),(zp false [17,18,27] [] 0 0 (by decide)),(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨Z1149,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z1149,Z1149⟩,⟨Z1873,(zp true [26,38,55] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3641,(zp false [18,20,53] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,(zb 62 5 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z141⟩,⟨(R u90 Z1337 90),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk43.1.2.2.2.1.2,(zp true [35,38,55] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk49.2.2.2.1.1,(zp false [3,23,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,41] [32] 0 1 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1505,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1505,Z1505⟩,⟨bk109.2.2.1.1.1,(zp false [3,53] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [6,20,63] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z982,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z982,Z982⟩,⟨(R u16 Z1645 16),(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2574,(zp false [20,51] [40] 1 0 (by decide)),Z2574,Z2574⟩,⟨Z3392,(zp false [17,20,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨Z1169,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u76 76) u127 127),Z1169,Z1169⟩,⟨Z1939,(zp true [28,31,47] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R (R Z2784 u86 86) u126 126),(zp false [51,54] [46] 0 1 (by decide)),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,⟨Z3712,(zp false [18,27,53] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.1,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.1⟩,⟨Z1365,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.2,(zp true [37,41,47] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u90 Z2976 90),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [31,35] [32] 0 1 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk109.1.1.1.2.1⟩,⟨Z1573,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1573,Z1573⟩,⟨(R Z2482 u104 104),(zp false [6,54] [46] 0 1 (by decide)),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3220,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z3220,Z3220⟩⟩,⟨⟨Z1000,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u76 76) u84 84),Z1000,Z1000⟩,⟨Z1742,(R (zp true [22,38,62] [] 0 0 (by decide)) u127 127),Z1742,Z1742⟩,⟨Z2646,(zp false [23,51] [40] 1 0 (by decide)),Z2646,Z2646⟩,⟨Z3500,(zp false [17,27,53] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z1188,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1188,Z1188⟩,⟨Z2006,(zp true [28,55,59] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2819,(zp false [3,9,17] [] 0 0 (by decide)),Z2819,Z2819⟩,⟨Z3767,(zp false [18,51,54] [] 0 0 (by decide)),Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
