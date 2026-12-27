import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s38214 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 7674674293757002055728) (lf 57349)) (node (lf 106113677861009) (lf 9371657641756916432920) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289221) (lf 1004392886252634124) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 6125057699778824273932) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 110510650499207) (lf 3490127) (lf 110510650499207) (lf 110510650499207)) (node (lf 401451) (lf 123157516910646) (lf 401451) (lf 401451)) (node (lf 112713566560397) (lf 1004399484933111844) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 1062937482520002574) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 13087473688) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213615283) (lf 8855446048566051340318) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912724066449) (lf 1062965522885083192) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372026984762366017742) (lf 828759099197292592) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893319) (lf 12483428368) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 9371954895824997842998) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 1153011673687425032) (lf 6510288969) (lf 6510288969)) (node (lf 17114783987) (lf 8707691955289546227748) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1335443) (lf 3490079) (lf 8707908134668730171440) (lf 1335443)) (node (lf 1400995) (lf 954868684320047128) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 116009215311886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 6494019602851450667020) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 892965) (lf 16107700336) (lf 892965) (lf 892965)) (node (lf 8707854109071898083468) (lf 1004407181648838694) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 8707800029585975410702) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559503) (lf 1597626) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973625493) (lf 1080963973643681832) (lf 101716973625493) (lf 101716973625493)) (node (lf 679955) (lf 1062977069569114216) (lf 679955) (lf 679955)) (node (lf 13577312604388730732592) (lf 1098979474886524984) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88520954929301) (lf 918813493921382416) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953575583) (lf 1008916280579457096) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 7231916385199915925512) (lf 680011) (lf 680011)) (node (lf 1007731) (lf 1153052357497307172) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 8560226100085774745656) (lf 13221568645)) (node (lf 12282290311) (lf 112160789856286) (lf 12282290311) (lf 12282290311)) (node (lf 114912455614601) (lf 1004399483859370004) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 8560081960708442816524) (lf 7315726437) (lf 7315726437))) (node (node (lf 112159649513604) (lf 3342703) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819193999) (lf 123159530176596) (lf 12819193999) (lf 12819193999)) (node (lf 62127843434573) (lf 1044957720505810986) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 1153018271562596372) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7674638256168252833928) (lf 107214597963816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091763) (lf 1080973869248479272) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406036) (lf 6789032397843495747592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314385) (lf 140753058922600) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7969822190145161576584) (lf 1080966174814896144) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 141300197744825) (lf 8855446071655795523656) (lf 141300197744825) (lf 141300197744825)) (node (lf 1728715) (lf 8781587002582412951560) (lf 1728715) (lf 1728715)) (node (lf 141304358953199) (lf 8707908129171172032550) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 8781695128555888640080) (lf 11208351879)) (node (lf 57727649128485) (lf 12215287862) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 116011631378500) (lf 15772262603) (lf 15772262603)) (node (lf 16443547813) (lf 1153029266142167052) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124972175) (lf 3391869) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703057) (lf 8264961087021922041886) (lf 7583703057) (lf 7583703057)) (node (lf 62127843385361) (lf 1044951123838697520) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995278) (lf 140748495519780) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 117110136283283) (lf 123158390112352) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655833) (lf 1008919578309034062) (lf 3825655833) (lf 3825655833)) (node (lf 1777815) (lf 828750301493657608) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 6789167521225479897124) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777367054) (lf 9371954874934276915216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 950356287525617672) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 6272559594774731063308) (lf 14832804045) (lf 14832804045)) (node (lf 141303352131776) (lf 8707718980185845383210) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 9002839867066505691184) (lf 77978150488493595035746308)) (node (lf 864779649745617040) (lf 105563317141528) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412670170696942895236) (lf 950356287794053132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345441441) (lf 7010501415318493364236) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 110511187370117) (lf 3375445) (lf 110511187370117) (lf 110511187370117)) (node (lf 2885984269) (lf 13423296584) (lf 2885984269) (lf 2885984269)) (node (lf 130306960662733) (lf 1004417077119418404) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584161833) (lf 6493992582353198022670) (lf 7584161833) (lf 7584161833))) (node (node (lf 10035389090457605750796) (lf 918841536568459288) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133603213598867) (lf 12483723304) (lf 133603213598867) (lf 133603213598867)) (node (lf 132506252353737) (lf 1004417078864248894) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946225) (lf 1044931881311469616) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546503) (lf 113259361976336) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998013082) (lf 131954281758832) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973286937) (lf 7674593206973476683784) (lf 5973286937) (lf 5973286937)) (node (lf 16577781943) (lf 8560172045895129923620) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3309861) (lf 8781713125362212110384) (lf 872488965)) (node (lf 125906229436549) (lf 9371846792941266337816) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 950352989393338382) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 7231889365801174908940) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3490145) (lf 11476885643) (lf 11476885643)) (node (lf 12819243179) (lf 123158724870216) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465414) (lf 140752454991910) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 765699907515662356) (lf 15906726091) (lf 15906726091))) (node (node (lf 97317584773261) (lf 1597632) (lf 97317584773261) (lf 97317584773261)) (node (lf 828761849185206420) (lf 123157785346088) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728659) (lf 1099008065611399276) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 140750240350270) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954912905) (lf 1080943082922639376) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309471) (lf 1080976073640771660) (lf 105015911309471) (lf 105015911309471)) (node (lf 614427) (lf 8781442887394336833544) (lf 614427) (lf 614427)) (node (lf 17114816699) (lf 6789194543922755797030) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 8707908139066776682552) (lf 11074183301)) (node (lf 26940786663461) (lf 139648580960286) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 140752454844436) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693605) (lf 1153018271025725452) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789811215) (lf 3482023) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583335) (lf 139653010145376) (lf 16040583335) (lf 16040583335)) (node (lf 44535523123217) (lf 1071979318270083114) (lf 44535523123217) (lf 44535523123217)) (node (lf 1080994218402152652) (lf 1153052356423565332) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013723795) (lf 113260637044776) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1008919572671741992) (lf 101717107859607) (lf 101717107859607)) (node (lf 974937) (lf 1152998479547695112) (lf 974937) (lf 974937)) (node (lf 9445818464107210014928) (lf 140753461575790) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2080595979) (lf 1080969473349779472) (lf 2080595979) (lf 2080595979)) (node (lf 106115288670369) (lf 8265096221399022469198) (lf 106115288670369) (lf 106115288670369)) (node (lf 1663131) (lf 1153049057083326472) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 6567833617236861780010) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 9003074071839315427408) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 13691682892) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772246155) (lf 127558315409512) (lf 15772246155) (lf 15772246155)) (node (lf 7047274567) (lf 1153035863212032012) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480967) (lf 3359103) (lf 10671480967) (lf 10671480967)) (node (lf 16174817457) (lf 927843788423544862) (lf 16174817457) (lf 16174817457)) (node (lf 114912858317001) (lf 1071979318672736304) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735783) (lf 1044926383753330726) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283269) (lf 954873085252239432) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719513) (lf 1008908583326974006) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827015) (lf 1071944681372106760) (lf 1827015) (lf 1827015)) (node (lf 134706483601589) (lf 8781415881189735350308) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 105014032031887) (lf 100065759117336) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412161093) (lf 1004407179635572744) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 738678309214519308) (lf 1040479) (lf 1040479)) (node (lf 3293443) (lf 1153029268155433002) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 8560172052492199690288) (lf 1335429)) (node (lf 8265006124671624741008) (lf 1143997876691861528) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5302181895) (lf 1004407179904008204) (lf 5302181895) (lf 5302181895)) (node (lf 9445746397716005191840) (lf 8781388846397831544844) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 900799099506311300) (lf 3359063) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315218445) (lf 15033909344) (lf 7315218445) (lf 7315218445)) (node (lf 121509793800333) (lf 1071979317867429924) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404873) (lf 8707628892800135020558) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 88520417992845) (lf 1474723) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929061900174174208146) (lf 131953475846184) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8855446076609906966728) (lf 140752455188542) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722695761) (lf 140749300826160) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 139647641436176) (lf 1253401) (lf 1253401)) (node (lf 69823216672799) (lf 1080977172749746254) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368537) (lf 6494019600652427411464) (lf 14564368537) (lf 14564368537)) (node (lf 1693418338862825560) (lf 8707800041680603316260) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 1153055656837546032) (lf 2483134469)) (node (lf 1026919682161262724) (lf 8855392002071987912728) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874249) (lf 1004407180038225934) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 8781415867995595816972) (lf 1990891) (lf 1990891))) (node (node (lf 5167521805) (lf 3228003) (lf 5167521805) (lf 5167521805)) (node (lf 11879637135) (lf 116561923440716) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297862) (lf 950360687853895722) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 1071944682177413140) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817673) (lf 14228414548) (lf 114909770817673) (lf 114909770817673)) (node (lf 1098979476296204436) (lf 116561118134312) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974726248130400632852) (lf 140753864646772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363505) (lf 140750643003460) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715631349897) (lf 837769595913158672) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200551866527) (lf 1144030866470584404) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810643) (lf 8560117987306438590472) (lf 1810643) (lf 1810643)) (node (lf 958573) (lf 8707655927592038826022) (lf 958573) (lf 958573)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1153051259730493502) (lf 1006706695)) (node (lf 31339370061863) (lf 1572904) (lf 31339370061863) (lf 31339370061863)) (node (lf 7969930299079227113608) (lf 116009886548010) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709733) (lf 8707691942095406694412) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961593097067841052682) (lf 3408249) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1071961176731369638) (lf 900806791724859422) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750395977) (lf 828759094029910064) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 828752502127525924) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074131) (lf 116561320247380) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925158) (lf 1008906384169500726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974919) (lf 7674485120582419595272) (lf 974919) (lf 974919)) (node (lf 9445818464106941382832) (lf 6789149506826970382372) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12550627475) (lf 8855337954478412857360) (lf 12550627475) (lf 12550627475)) (node (lf 869299194036617376) (lf 1004379691844468744) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510321749) (lf 6051171644292049518604) (lf 6510321749) (lf 6510321749)) (node (lf 141304358904033) (lf 8560081977201117233194) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 8781713156148537688168) (lf 40133852274697)) (node (lf 89464347826477860678582308) (lf 16107602032) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 44535388872717) (lf 134154579869812) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 9003074034455920082956) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 1378131176212152338) (lf 900825489194156062) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 123709085573321) (lf 140752455073840) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114734831) (lf 792727003643379754) (lf 17114734831) (lf 17114734831))) (node (node (lf 954862087049461892) (lf 7379382255796850196496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897432) (lf 927847088569040950) (lf 105565532897432) (lf 105565532897432)) (node (lf 1630359) (lf 6272631650169745866760) (lf 1630359) (lf 1630359)) (node (lf 134706416484532) (lf 7231916400593078714404) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 8191210140627843072142) (lf 112160387203096) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115941660810297348) (lf 1044957718224109576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2089183) (lf 828750301762093068) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 8707908131370195288106) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 8707800048277673082928) (lf 1597575)) (node (lf 352291) (lf 105565599760408) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 1062965519932293132) (lf 13490512007) (lf 13490512007)) (node (lf 876647) (lf 6789149493632830849036) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 401421) (lf 13691781196) (lf 401421) (lf 401421)) (node (lf 8117504253868195217548) (lf 1004396186532397094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110461640) (lf 9002803819577788989454) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 97316511015049) (lf 12214362166) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702591025331) (lf 900819985864507432) (lf 134702591025331) (lf 134702591025331)) (node (lf 8855446076609906933904) (lf 1062965524495695952) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510992464) (lf 140749435043890) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573011789929414664) (lf 819734300642836496) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117051) (lf 1144046259230720112) (lf 140200686117051) (lf 140200686117051)) (node (lf 1008925627771322520) (lf 8560054936911655288840) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1693418338057388088) (lf 1153049058962374692) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 8707718987882426777656) (lf 4630814725)) (node (lf 10847144912192706764834) (lf 100066161770526) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754527527676485877768) (lf 140752454795278) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 6789194529629104635916) (lf 1990819) (lf 1990819))) (node (node (lf 79174300680324) (lf 3211625) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040468623) (lf 116562057658446) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092016033906830) (lf 950367284923760682) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194637) (lf 6494019607249497178132) (lf 7584194637) (lf 7584194637))) (node (node (lf 7674566190327676371080) (lf 16107724912) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638441930791) (lf 918844280247222312) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206549) (lf 6051162634893771505672) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057856689) (lf 1098992669026058320) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6789122479188201341064) (lf 9371765723749927010320) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325151) (lf 7822347338732888768584) (lf 17114325151) (lf 17114325151)) (node (lf 1827027) (lf 7674728314962298044424) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902398014) (lf 8707691956389057855526) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 1153049061109858372) (lf 10134560903)) (node (lf 57728185999399) (lf 14227767336) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 101165807853624) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 8707718963693170966540) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365063) (lf 3506553) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176328683662) (lf 819754098831573022) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750395921) (lf 1004410480854859824) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856897103) (lf 1044925284241702948) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1243039678052057092) (lf 123158390063200) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653868811560468630) (lf 116561118920788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 738678308946083848) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 8707610890496253411364) (lf 16846332147) (lf 16846332147))) (node (node (lf 34636696870935) (lf 8855355968876922372112) (lf 34636696870935) (lf 34636696870935)) (node (lf 9445602264933327044768) (lf 1004392885984198664) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 761941) (lf 8707502790911056789516) (lf 761941) (lf 761941)) (node (lf 141304291786976) (lf 1153018273038991402) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 79791760533807327459983364) (lf 3359055) (lf 1153055660595642472) (lf 79791760533807327459983364)) (node (lf 15772115115) (lf 109963377180726) (lf 15772115115) (lf 15772115115)) (node (lf 100344827939109294114947084) (lf 1004393987374891044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 738678309348737038) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 107212047712272) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816619602099) (lf 7822347315643144585246) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085573265) (lf 950367285863284792) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943823) (lf 1062942981286101034) (lf 16040943823) (lf 16040943823))) (node (node (lf 3691192343) (lf 86871082516496) (lf 3691192343) (lf 3691192343)) (node (lf 138001528610995) (lf 1144019870683217974) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288981) (lf 7674584199774221926408) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 8781442902787499622436) (lf 2023543) (lf 2023543))) (node (node (lf 123705863954585) (lf 131951596797976) (lf 123705863954585) (lf 123705863954585)) (node (lf 112713432342661) (lf 950340894631034892) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 1062937482385784844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 9003074050948594499626) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3375377) (lf 8560118009296671146032) (lf 90119)) (node (lf 123705863905425) (lf 98966247374872) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311429) (lf 950350790235832332) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345474209) (lf 6272631652368769122316) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 110511187370119) (lf 3539279) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288686605) (lf 131953610063926) (lf 3288686605) (lf 3288686605)) (node (lf 130305886871693) (lf 1004403882979688484) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584161895) (lf 1098966279539032078) (lf 7584161895) (lf 7584161895))) (node (node (lf 44533509398541) (lf 107212584583192) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602810945683) (lf 9371954882630858309662) (lf 133602810945683) (lf 133602810945683)) (node (lf 132506252353741) (lf 1071979319209607224) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 855780696961564720) (lf 1974385) (lf 1974385))) (node (node (lf 12282175639) (lf 12886081552) (lf 12282175639) (lf 12282175639)) (node (lf 855786745484361882) (lf 113262584086606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794713) (lf 6272640657369000624136) (lf 794713) (lf 794713)) (node (lf 16577880247) (lf 1153022670682914852) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3522847) (lf 8781695110963702595632) (lf 1597587)) (node (lf 1466531) (lf 7600959361861928157208) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 122606285078542) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 6567806579146423091212) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 7315169293) (lf 17047224446) (lf 7315169293) (lf 7315169293)) (node (lf 1695823) (lf 1044957720237375526) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 1153051256509267982) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520417976457) (lf 1572899) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702591025317) (lf 1144014369366392872) (lf 134702591025317) (lf 134702591025317)) (node (lf 1745107) (lf 1071984262045827155) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 140749837697080) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520954929289) (lf 927820693310341136) (lf 88520954929289) (lf 88520954929289)) (node (lf 17114341567) (lf 1080973874617516104) (lf 17114341567) (lf 17114341567)) (node (lf 1007699) (lf 7674638242969750470664) (lf 1007699) (lf 1007699)) (node (lf 1007723) (lf 1153055656032239652) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 8707800052675719594040) (lf 10000375941)) (node (lf 15503646887) (lf 116558836432926) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035269) (lf 1044951121959649300) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 8707655913298387664908) (lf 7047258181) (lf 7047258181))) (node (node (lf 112159850864772) (lf 3375473) (lf 112159850864772) (lf 112159850864772)) (node (lf 16040583339) (lf 131955623329876) (lf 16040583339) (lf 16040583339)) (node (lf 44535523155985) (lf 1062965521945559082) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057823949) (lf 8707908119275567382548) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422724115) (lf 12886237224) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 1144024264971190312) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 7674476113383164837896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419314353) (lf 1071986464424575084) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7969822190145161560200) (lf 1144016569598197776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115691323553) (lf 8265069198701746569292) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056403) (lf 9002947931467330224136) (lf 2056403) (lf 2056403)) (node (lf 141304358887615) (lf 1153049059096592422) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 9003056057440805912656) (lf 13355835527)) (node (lf 31338833158153) (lf 1523892) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 116012436684880) (lf 13758980235) (lf 13758980235)) (node (lf 15369543845) (lf 8560226075896518934540) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 62125695639569) (lf 8855256897381701435422) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192721) (lf 1044957720908464176) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735787) (lf 792724804620124198) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190661) (lf 131954483134576) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825541145) (lf 1144037462735044704) (lf 3825541145) (lf 3825541145)) (node (lf 1728711) (lf 936836692550746120) (lf 1728711) (lf 1728711)) (node (lf 958579) (lf 7674611236765148987428) (lf 958579) (lf 958579))) (node (node (lf 88521357615247) (lf 86871619387416) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630403) (lf 1004399483054063624) (lf 1630403) (lf 1630403)) (node (lf 123160135106764) (lf 6493920523659648335884) (lf 123160135106764) (lf 123160135106764)) (node (lf 3162371) (lf 7674728333653995716650) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 1153022671488221232) (lf 1106053)) (node (lf 1008894837821472912) (lf 900803493189976088) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172895966150788) (lf 1004399483322499084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345375905) (lf 7674584201973245181964) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 110511187435657) (lf 3391829) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315218469) (lf 13691732044) (lf 7315218469) (lf 7315218469)) (node (lf 121510062301325) (lf 1044957720103157796) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129453998121) (lf 8707601871202370748430) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10035389090457605750792) (lf 954870333587488792) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 6863008549520194945170) (lf 109963242962984) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085524113) (lf 1044957721847988286) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913489) (lf 1062946279820984368) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282224791) (lf 116557896908816) (lf 12282224791) (lf 12282224791)) (node (lf 1126002723126591642) (lf 139650863153278) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 729113) (lf 8560036922513145774088) (lf 729113) (lf 729113)) (node (lf 1144050111280365750) (lf 8707745998485074772004) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 9003074054247129382960) (lf 1409359877)) (node (lf 98967120789636) (lf 8855355973274968883224) (lf 98967120789636) (lf 98967120789636)) (node (lf 57729796874309) (lf 1004396184921784334) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 7674611223571009454092) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3514795) (lf 13624500363) (lf 13624500363)) (node (lf 11879669903) (lf 131954818023496) (lf 11879669903) (lf 11879669903)) (node (lf 100948774286038799349235726) (lf 950356289807319082) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 792721505279934484) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817677) (lf 13423370312) (lf 114909770817677) (lf 114909770817677)) (node (lf 1098979476296319140) (lf 109964048269352) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1744981) (lf 140753327775852) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 936856485370658884) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715631349909) (lf 1143993478645350416) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200551866551) (lf 1008919579114340430) (lf 140200551866551) (lf 140200551866551)) (node (lf 1007643) (lf 1153018270757289992) (lf 1007643) (lf 1007643)) (node (lf 16846315707) (lf 7231916401692590342182) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 1153049060304551992) (lf 13221666949)) (node (lf 31338833174565) (lf 1474600) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013001) (lf 116009483894820) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564549) (lf 7231952416195958210572) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789794827) (lf 3506545) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040386703) (lf 139654083887216) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192783) (lf 1098994318964588586) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302051020) (lf 747687708834709540) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 12013756563) (lf 116561319460904) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 1080977167783411752) (lf 135802102669479) (lf 135802102669479)) (node (lf 729111) (lf 720654014831771656) (lf 729111) (lf 729111)) (node (lf 9445818464107210014896) (lf 140753864228980) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671579283) (lf 7527172381168909221904) (lf 10671579283) (lf 10671579283)) (node (lf 141300197695665) (lf 8855446074954330406990) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056347) (lf 1153051256106614792) (lf 2056347) (lf 2056347)) (node (lf 9445881521099197104318) (lf 6789194546121779052586) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1122313) (lf 3424585) (lf 1153051260938453072) (lf 1122313)) (node (lf 57728186064937) (lf 13825900622) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634004080183119200394) (lf 129756533358700) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047274535) (lf 8707908114877520871436) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706439) (lf 3383707) (lf 13892706439) (lf 13892706439)) (node (lf 16174686353) (lf 1008908581716361246) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573325) (lf 1098994319367241776) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 1062940782262845478) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 810731505810817156) (lf 954875284275494988) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703129) (lf 1080966177365033014) (lf 106115288703129) (lf 106115288703129)) (node (lf 2023647) (lf 1098966279136378888) (lf 2023647) (lf 2023647)) (node (lf 134705544077493) (lf 1153014974101405732) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8191075032088930599054) (lf 12483493912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55530505183301) (lf 950373879711924232) (lf 55530505183301) (lf 55530505183301)) (node (lf 778271) (lf 747685508469276684) (lf 778271) (lf 778271)) (node (lf 3326211) (lf 8560226092389193351210) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 8707746005082144538672) (lf 1597573)) (node (lf 1008911880453030032) (lf 819754098428919832) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98531217785703672605851654) (lf 950367282910494732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397716005126304) (lf 9002749775282748817420) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 900803497552822404) (lf 3408215) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 401445) (lf 16107651184) (lf 401445) (lf 401445)) (node (lf 130305886822541) (lf 140751649669156) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388489) (lf 6789194530728616263694) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 97316511015053) (lf 1597620) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929061901273685835922) (lf 139650057355304) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8265082710607389065360) (lf 950373883738456132) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129722695729) (lf 855781796473192498) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31337759301641) (lf 837756401773428752) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115691405495) (lf 1144027567533047886) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272265) (lf 6789167505832317108232) (lf 15101272265) (lf 15101272265)) (node (lf 1693418338862825528) (lf 8781587017975575740452) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 8707691962986127622194) (lf 4630618117)) (node (lf 1026919682161262724) (lf 9371900836136794882072) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527527676485877828) (lf 1004417075643023374) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 9002776796880513089548) (lf 1925315) (lf 1925315))) (node (node (lf 9887797105876965343236) (lf 3309923) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040468647) (lf 123158993305676) (lf 16040468647) (lf 16040468647)) (node (lf 8191291231262545068174) (lf 1004403883382341674) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023324234301610) (lf 140748226986004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559497) (lf 14228676692) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499191) (lf 123158187999272) (lf 1499191) (lf 1499191)) (node (lf 134705007239381) (lf 140753864745076) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507191877809) (lf 1044949473497514064) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307817394313) (lf 864791193677381648) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819292319) (lf 7600977402648716738632) (lf 12819292319) (lf 12819292319)) (node (lf 1810635) (lf 8707691939896383438856) (lf 1810635) (lf 1810635)) (node (lf 1711434936395595868) (lf 8781442903887011250214) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 9002947964452679057476) (lf 2617319431)) (node (lf 26940786663433) (lf 13422362664) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 122606956314666) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 8781478918390379118604) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593097067841052678) (lf 3424633) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1071953479747289230) (lf 927828389891735582) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843418185) (lf 1004403883784994864) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574827) (lf 855774099891798052) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46730922074117) (lf 107215270101046) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651925142) (lf 1144014372990861366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 581655) (lf 1152999579059339272) (lf 581655) (lf 581655)) (node (lf 9445818463007429755056) (lf 7231871364596804927524) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550627467) (lf 9371846788543219826704) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119024) (lf 639585919447449608) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321741) (lf 6493893502061884063756) (lf 6510321741) (lf 6510321741)) (node (lf 141304358904001) (lf 8707655929791062081578) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 40134926016521) (lf 3440973) (lf 9003074085033454960744) (lf 40134926016521)) (node (lf 1400875) (lf 17047126142) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 17181179987) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 1153051256375050252) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 1378164161762451490) (lf 954868684722700318) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 132505178595529) (lf 1062965522482430002) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 882798996190953514) (lf 16175194319) (lf 16175194319))) (node (node (lf 954862087250813060) (lf 7600743184681767469072) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105565532881048) (lf 954868686333313078) (lf 105565532881048) (lf 105565532881048)) (node (lf 2023575) (lf 6493992579054663139336) (lf 2023575) (lf 2023575)) (node (lf 1103514964915290292) (lf 7674638258362913259556) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 8191210140077751713934) (lf 113259898847256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 1062965519663857672) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 882793497290637324) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 9003056036550084984874) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 8781587024572645507120) (lf 1204363)) (node (lf 417827) (lf 900822190256619544) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 1098994316951322636) (lf 15503843527) (lf 15503843527)) (node (lf 942183) (lf 8560036924712169029644) (lf 942183) (lf 942183))) (node (node (lf 2885804043) (lf 3391835) (lf 2885804043) (lf 2885804043)) (node (lf 892977) (lf 13825998926) (lf 892977) (lf 892977)) (node (lf 8707800064226900869260) (lf 950356289538883622) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108541542600) (lf 1153018271159943182) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697059465) (lf 13087719478) (lf 114908697059465) (lf 114908697059465)) (node (lf 99517816152213) (lf 927841584031383592) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609772716176) (lf 1062972121565462608) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992432) (lf 936849888300892216) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10330573028832560988180) (lf 102264245387280) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575607) (lf 918844288031883336) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 8707628889501600137224) (lf 761931) (lf 761931)) (node (lf 1693417238545760312) (lf 8781713118765142343716) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 7674728341350577111096) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 12483543070) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485861384) (lf 116009215361044) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1597603) (lf 7010555458514021908492) (lf 1597603) (lf 1597603))) (node (node (lf 918813498284261508) (lf 3309929) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819194023) (lf 123159127523406) (lf 12819194023) (lf 12819194023)) (node (lf 1712209) (lf 950373881993625642) (lf 1712209) (lf 1712209)) (node (lf 925805) (lf 1153014973027663892) (lf 925805) (lf 925805))) (node (node (lf 7674638247921714299016) (lf 17046986878) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638307680295) (lf 927851479636181032) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 6124949611188743929864) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347153) (lf 140751448309840) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7969714099905612644488) (lf 105565599694864) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9371810785588751548574) (lf 8265069196502723313736) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1827019) (lf 1153029265873731592) (lf 1827019) (lf 1827019)) (node (lf 141304358985975) (lf 1153022670817132582) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 1153051260133146692) (lf 11208302727)) (node (lf 57727112241161) (lf 15033172008) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 116010826072120) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 1153025967607234572) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956871) (lf 3187075) (lf 9731956871) (lf 9731956871)) (node (lf 1450033) (lf 927840489888661534) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 936845485086998576) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574799) (lf 1062939682751217700) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1243039678253408260) (lf 131954483085424) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1515577) (lf 927851486481334344) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 747685508200841224) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 8781397866791225835556) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960965571011592206) (lf 8265069165716397735952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027619828400288) (lf 1004393985495842824) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 761933) (lf 1152999579327774732) (lf 761933) (lf 761933)) (node (lf 141304291786944) (lf 8560118005998136262698) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 1153052362329145452) (lf 79791760605864921497911300)) (node (lf 15771984011) (lf 112162400469046) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323595) (lf 950352990869733412) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 792721504877281294) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 900827137522073616) (lf 44531361898505) (lf 44531361898505)) (node (lf 100617462112403) (lf 8265069173412979130398) (lf 100617462112403) (lf 100617462112403)) (node (lf 132505178595473) (lf 936849883133509688) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452495) (lf 1098971778305130538) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691241495) (lf 9664004112) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 8265069186607118663734) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 8560027915313891016712) (lf 5973385289) (lf 5973385289)) (node (lf 1040503) (lf 9002803831672416895012) (lf 1040503) (lf 1040503))) (node (node (lf 106113677910161) (lf 139648178307096) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377215173) (lf 116009215295500) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348696) (lf 1071944681640542220) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 1153051258388316202) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3440913) (lf 8707691961886615994416) (lf 155655)) (node (lf 123708011454617) (lf 819738698689347608) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 950352989259120652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345441489) (lf 6493992581253686394892) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 84122371432581) (lf 3244369) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315267627) (lf 139650191573046) (lf 7315267627) (lf 7315267627)) (node (lf 130306155323589) (lf 1004407181514620964) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161893) (lf 140748226936846) (lf 7584161893) (lf 7584161893))) (node (node (lf 44533509398537) (lf 107215269855256) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619585683) (lf 9372026940224896368670) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556881) (lf 140751649833016) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946281) (lf 882802294725836848) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546515) (lf 109960827043856) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078634) (lf 116561118969940) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288921) (lf 6494001586253917896712) (lf 6510288921) (lf 6510288921)) (node (lf 17114783975) (lf 8707718976887310499876) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 9003056039848619868208) (lf 7158066364012550996100)) (node (lf 1351717) (lf 7822320290746845429784) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 1004392886386851854) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876163) (lf 6789167508031340363788) (lf 1876163) (lf 1876163))) (node (node (lf 10403045515) (lf 3440993) (lf 10403045515) (lf 10403045515)) (node (lf 892941) (lf 112163608428616) (lf 892941) (lf 892941)) (node (lf 61028331806735) (lf 1062965521677123622) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 1153055654555844622) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316510998665) (lf 1573027) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025301) (lf 12886425640) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728707) (lf 140753059340392) (lf 1728707) (lf 1728707)) (node (lf 141303419363565) (lf 936853186835775550) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101715631349911) (lf 954842291477217296) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200686117023) (lf 927853686309896268) (lf 140200686117023) (lf 140200686117023)) (node (lf 679963) (lf 8560081958509419560968) (lf 679963) (lf 679963)) (node (lf 17114816755) (lf 6494019617145101828134) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 9002947957855609290808) (lf 11074117765)) (node (lf 15503515783) (lf 123155906297886) (lf 15503515783) (lf 15503515783)) (node (lf 114912455598217) (lf 1062965520469164052) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 8781442889593360089100) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 16040419471) (lf 139652204838996) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 1062972119015325738) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994218402152652) (lf 1153049057888632852) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10403094675) (lf 109962102112296) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 1008918473160097832) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 8559919828922833928200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 1099008062188847212) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269787) (lf 900825488254631952) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 8855365009061525962828) (lf 141300197744817) (lf 141300197744817)) (node (lf 1728667) (lf 1153035862943596552) (lf 1728667) (lf 1728667)) (node (lf 140204578889967) (lf 1153051258119880742) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 1153049061915164752) (lf 11208417415)) (node (lf 57728185999397) (lf 1573044) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278987) (lf 122609506451536) (lf 15772278987) (lf 15772278987)) (node (lf 9003074085041038983332) (lf 8707800028486463782924) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671480971) (lf 3441021) (lf 10671480971) (lf 10671480971)) (node (lf 1369155862660448272) (lf 9371765731446508404766) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 101553901350691461298487368) (lf 1062965522348212272) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192090831) (lf 828753601639153702) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108257235077) (lf 139651064529022) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288719541) (lf 105565600006198) (lf 106115288719541) (lf 106115288719541)) (node (lf 2023635) (lf 1044923083607834632) (lf 2023635) (lf 2023635)) (node (lf 958565) (lf 8560054952304818077732) (lf 958565) (lf 958565))) (node (node (lf 88521357582479) (lf 10200875032) (lf 88521357582479) (lf 88521357582479)) (node (lf 1663171) (lf 950360685572194312) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 8707529812508821061644) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 8560172049193664806954) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 8707718983484380266544) (lf 1138821)) (node (lf 1008911880453079192) (lf 954846689523728408) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630279) (lf 950357387305697292) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191888) (lf 8560027917512914272268) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 684626317392527492) (lf 3473749) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 352269) (lf 13825949774) (lf 352269) (lf 352269)) (node (lf 130306155323533) (lf 1062965521542905892) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047028777) (lf 1153011674090078222) (lf 7047028777) (lf 7047028777))) (node (node (lf 10035389090457605734408) (lf 13087522846) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929061901273753084066) (lf 116560312827944) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 132505178546321) (lf 1062972120357503038) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913457) (lf 1071953479075741744) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282159239) (lf 123154966773776) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 1080976073238118476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 8707610875103090622472) (lf 15101272277) (lf 15101272277)) (node (lf 7986815033) (lf 1153029267752779812) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 1153051258790969392) (lf 2483101701)) (node (lf 125356406513826) (lf 7822347312344609701912) (lf 125356406513826) (lf 125356406513826)) (node (lf 44535120437257) (lf 1004399483456716814) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 8560054939110678544396) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040468651) (lf 139651399532616) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465358) (lf 1004399485335765034) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1044923084413141012) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 13691805772) (lf 114910844559501) (lf 114910844559501)) (node (lf 1098979476296319124) (lf 112163071557672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327135043605) (lf 140753327874156) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 1062957274937262148) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119307817394325) (lf 1008905282241953808) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819325087) (lf 1080977173152399438) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608356753915930) (lf 7674647250169005228040) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846250171) (lf 7674638259462424887334) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 1153051259327840312) (lf 13221798021)) (node (lf 22542605918217) (lf 12214255656) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 122606553661476) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564517) (lf 7674674273965792755724) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794823) (lf 3252619) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040583311) (lf 98966650028062) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412305) (lf 140751649718314) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307833233612) (lf 765702107344224292) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7748434236364146507923) (lf 123156241842216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 1144027563506122792) (lf 105015642841255) (lf 105015642841255)) (node (lf 680007) (lf 6051171642093026263048) (lf 680007) (lf 680007)) (node (lf 8892402629997261095088) (lf 6272640672762163413028) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671579275) (lf 7600959357463881646096) (lf 10671579275) (lf 10671579275)) (node (lf 141300197695649) (lf 9371954909019137376334) (lf 141300197695649) (lf 141300197695649)) (node (lf 9224371956932425629850) (lf 1153055654153191432) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881518900173848766) (lf 7231916403891613597738) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 22541666164743) (lf 3457353) (lf 1153052360450097232) (lf 22541666164743)) (node (lf 57727649128457) (lf 14228553812) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 129757338665068) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 1153049057351761932) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892837519) (lf 3408255) (lf 13892837519) (lf 13892837519)) (node (lf 132504104607889) (lf 1080966175754420254) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595533) (lf 1099000916437008432) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194343) (lf 1098969579281874982) (lf 16175194343) (lf 16175194343))) (node (node (lf 954846693886673028) (lf 83572547584016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532897460) (lf 900825490804768822) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826967) (lf 140748226887688) (lf 1826967) (lf 1826967)) (node (lf 134706416615636) (lf 6789194542823244169252) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8191210140627843104918) (lf 12886147096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336097181701) (lf 1004417075240370184) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843423) (lf 765699906978791436) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 8707800044979138199594) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3473689) (lf 1153029268558086192) (lf 1138823)) (node (lf 303139) (lf 1008905282778824728) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 950373879980359692) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397715736690848) (lf 1153011673955860492) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 900803498022609030) (lf 3424599) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288637453) (lf 17047175294) (lf 3288637453) (lf 3288637453)) (node (lf 130306960629901) (lf 140752454975524) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080992019110461640) (lf 7674638246268285353998) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 114908697059469) (lf 12214255651) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740197) (lf 102266795638824) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855378520966094717072) (lf 1062965523690389572) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722499121) (lf 936846589766008882) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31337759285257) (lf 9371657637358869921808) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575611) (lf 1080987068354396256) (lf 12953575611) (lf 12953575611)) (node (lf 15101272217) (lf 7231889363602151653384) (lf 15101272217) (lf 15101272217)) (node (lf 1693418338862694456) (lf 1153035864822644772) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 1153049059901898802) (lf 2483200005)) (node (lf 1368103) (lf 10603528222) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 1062972117136277518) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 1153014972490792972) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787531) (lf 3342691) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819243151) (lf 131955086458956) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297806) (lf 950363986388828202) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 6493992585651732906004) (lf 1941613) (lf 1941613))) (node (node (lf 114910844690577) (lf 15033983072) (lf 114910844690577) (lf 114910844690577)) (node (lf 34638441930803) (lf 131954281152552) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771093) (lf 5239505895649074839560) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347177) (lf 1062963872007028816) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119309428072601) (lf 8264961079325340647440) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114325175) (lf 8265060189303468556360) (lf 17114325175) (lf 17114325175)) (node (lf 2056413) (lf 1153022668803866632) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 1153018272770555942) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 1153035866970128452) (lf 2617368583)) (node (lf 57727649128487) (lf 13690830888) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 116010289201200) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 9002839847275296391180) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365067) (lf 3449251) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176731369614) (lf 1080950779504033822) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535388905489) (lf 1004407182319927344) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856929871) (lf 882795697656070180) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1243006692703223812) (lf 13087801530) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076626847213796245654) (lf 112163072409676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974871) (lf 7674512142180183867400) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 7674593222366639472676) (lf 7852679219) (lf 7852679219))) (node (node (lf 837756402512576650) (lf 7600977371862391160848) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1153027620231119008) (lf 116009215262728) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 794717) (lf 6789041407241773760524) (lf 794717) (lf 794717)) (node (lf 141304358772929) (lf 8781442906086034505770) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 40134926082057) (lf 3490125) (lf 1153051262549065832) (lf 40134926082057)) (node (lf 1342130965958639626) (lf 12483739702) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928551661581) (lf 17181597856) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 1153052355886694412) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 13087408144) (lf 26939175854093) (lf 26939175854093)) (node (lf 11289920813158002606098) (lf 7822320294045380313118) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858284177) (lf 140752455090226) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773485263) (lf 936842191719497770) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1237015) (lf 8264825971336519286800) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1008911881861857334) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002143725928598) (lf 6789140484234552836104) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1103514964915290292) (lf 8560081973902582349860) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88521357598865) (lf 116558433779736) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111747322053) (lf 140752454746120) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 936836692819181580) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 1153049059365027882) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335435) (lf 3440927) (lf 9002947953457562779696) (lf 1335435)) (node (lf 1351843) (lf 900825488791502872) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 140751649472524) (lf 13893165191) (lf 13893165191)) (node (lf 106994141370981130044981282) (lf 8707610877302113878028) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3440987) (lf 9597722763) (lf 9597722763)) (node (lf 7315267597) (lf 14228652116) (lf 7315267597) (lf 7315267597)) (node (lf 8707854109071898132620) (lf 1004399485067329574) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957033582792) (lf 8707691943194918322190) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 97317584773263) (lf 1523747) (lf 97317584773263) (lf 97317584773263)) (node (lf 134702322573477) (lf 954863182198259752) (lf 134702322573477) (lf 134702322573477)) (node (lf 696403) (lf 1071979320820219984) (lf 696403) (lf 696403)) (node (lf 13577312605488510795824) (lf 1044936279357980728) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330573028832560988168) (lf 105562780270608) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691372703) (lf 927851487286640712) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007709) (lf 1153014972222357512) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 9003074047650059616292) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 8707746009480191049784) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 12886196254) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 950352989795991572) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 7231916387398939181068) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918813498284261508) (lf 3342697) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11476983951) (lf 131955220676686) (lf 11476983951) (lf 11476983951)) (node (lf 44535523156041) (lf 1004417077522071594) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194637) (lf 8560081965106489327636) (lf 7584194637) (lf 7584194637))) (node (node (lf 7674638256168252850316) (lf 17047249022) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104703966975552176150) (lf 954873077803057192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 6272523563778688778248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347121) (lf 1062977066146562152) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7969822190145161576596) (lf 927843787484020752) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691389105) (lf 8855365006862502707272) (lf 106115691389105) (lf 106115691389105)) (node (lf 2056415) (lf 8560226073697495678984) (lf 2056415) (lf 2056415)) (node (lf 141304358985967) (lf 8560226090190170095654) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 1153052359644790852) (lf 13355786375)) (node (lf 31339370061861) (lf 16107044904) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302231115) (lf 122607895838776) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 7674728317161321299980) (lf 15906676901) (lf 15906676901))) (node (node (lf 113809185431687) (lf 3219847) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288670225) (lf 1008905283181477918) (lf 3288670225) (lf 3288670225)) (node (lf 62128917192777) (lf 950373882396278832) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 1071946882005975076) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 99516071190675) (lf 139651064479870) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772715033) (lf 1008916279774150728) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777863) (lf 765699906710355976) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 1153012775078117412) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399830) (lf 8855364976076177129488) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 950352988990685192) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 720657313635139596) (lf 15101305045) (lf 15101305045)) (node (lf 141304291655872) (lf 8707691958588081111082) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 79791760605869319544422404) (lf 3440975) (lf 1153055660864077932) (lf 79791760605869319544422404)) (node (lf 1053944578863022218) (lf 113261912113206) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724082829) (lf 1004396186398179364) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 882793497424855054) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398543) (lf 918841536031588368) (lf 44533509398543) (lf 44533509398543)) (node (lf 133602945179827) (lf 8855392005370522796062) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085556937) (lf 1044951124375568440) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 140748898172970) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893331) (lf 12080775184) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610987) (lf 9371873831031705026614) (lf 138001528610987) (lf 138001528610987)) (node (lf 729173) (lf 8707601867903835865096) (lf 729173) (lf 729173)) (node (lf 974903) (lf 1153018272636338212) (lf 974903) (lf 974903))) (node (node (lf 123705863954577) (lf 810734804546076696) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111478853765) (lf 122606285062156) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348688) (lf 1098966279404814348) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 1153055656434892842) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548883) (lf 3457297) (lf 8781478938181588418608) (lf 548883)) (node (lf 123708011454609) (lf 102264782258200) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 1004396184787566604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709622460577) (lf 6789140486433576091660) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 110510650499205) (lf 3293521) (lf 110510650499205) (lf 110510650499205)) (node (lf 352293) (lf 1573050) (lf 352293) (lf 352293)) (node (lf 114912724033677) (lf 1004410480049553444) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161865) (lf 6272631653468280750094) (lf 7584161865) (lf 7584161865))) (node (node (lf 10035244958226898321416) (lf 900827138058944536) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133603213631667) (lf 100067638165544) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178579089) (lf 140752455139384) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946257) (lf 936845490254381104) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159251) (lf 112159850332176) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 123158188736608) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 729161) (lf 6789149491433807593480) (lf 729161) (lf 729161)) (node (lf 17114783927) (lf 7674728330355460833316) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1089541) (lf 3195173) (lf 1153049059767681072) (lf 1089541)) (node (lf 10773348921001831055364) (lf 8265042148516679974936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259987013) (lf 1004393985898496014) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 7010528436916257636364) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (node (lf 11879669927) (lf 116561655005256) (lf 11879669927) (lf 11879669927)) (node (lf 61028197556295) (lf 1071979318001647654) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 738678309751390228) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697043081) (lf 1572931) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322458773) (lf 116560715481128) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 140753059438696) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 1062953976402378814) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715094462601) (lf 1008885487810969616) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325111) (lf 1008918479602712652) (lf 12819325111) (lf 12819325111)) (node (lf 1007691) (lf 8707655911099364409352) (lf 1007691) (lf 1007691)) (node (lf 17114816747) (lf 1153014974235623462) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 1153035866164822072) (lf 13221601413)) (node (lf 1035927981061849222) (lf 131951999451166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 140751649538068) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 9002803818478277361676) (lf 7315693637) (lf 7315693637))) (node (node (lf 17043571204103) (lf 3457393) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819161231) (lf 131956428636256) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434569) (lf 1071972721200316458) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957302051044) (lf 1153051256911921172) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12013707411) (lf 109964249595944) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 1080976068271767592) (lf 135802505339063) (lf 135802505339063)) (node (lf 729159) (lf 8707493781512778776584) (lf 729159) (lf 729159)) (node (lf 141303419117745) (lf 140753327358060) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2080595987) (lf 927847086018904080) (lf 2080595987) (lf 2080595987)) (node (lf 141300197744801) (lf 8855446073854818779212) (lf 141300197744801) (lf 141300197744801)) (node (lf 2056395) (lf 8707908112678497615880) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 1153055656166457382) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 8781713142954398154832) (lf 13356032135)) (node (lf 57727112224777) (lf 13423247432) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 127557510103144) (lf 13893197963) (lf 13893197963)) (node (lf 7449944167) (lf 9002947933666353479692) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892706443) (lf 3506557) (lf 13892706443) (lf 13892706443)) (node (lf 12953460881) (lf 105565599809566) (lf 12953460881) (lf 12953460881)) (node (lf 101553901283135817486237712) (lf 1062972119417978928) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194347) (lf 936839992696242214) (lf 16175194347) (lf 16175194347))) (node (node (lf 117110136316053) (lf 918844288233209928) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107974297) (lf 927843790034157622) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728663) (lf 1062937482117349384) (lf 1728663) (lf 1728663)) (node (lf 958549) (lf 8707628904894762926116) (lf 958549) (lf 958549))) (node (node (lf 105014166282383) (lf 12080840728) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 1004403881100640264) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 1153002877862707212) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 8707746001783609655338) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 7674728336952530599984) (lf 1204357)) (node (lf 1008911880453079184) (lf 1008889885857480728) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302198343) (lf 950360685840629772) (lf 5302198343) (lf 5302198343)) (node (lf 8302034753247350751392) (lf 8707601870102859120652) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379382255801213173892) (lf 3490133) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 892971) (lf 14228602964) (lf 892971) (lf 892971)) (node (lf 130306960629957) (lf 1062972118612672548) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807456308923179341512744) (lf 6494019603950962294798) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 79724190736521) (lf 1597480) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 123157382692904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353681) (lf 1071979319612260414) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856716849) (lf 1098975076840013872) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6715326495144419672198) (lf 131951059927056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 1008919578711687246) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 1153012773199069192) (lf 14564368585) (lf 14564368585)) (node (lf 7852597305) (lf 8560226089090658467876) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 1153052358302613552) (lf 4630585349)) (node (lf 125355399856260) (lf 8265096191712208519192) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259970569) (lf 1004403881503293454) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 8707628891700623392780) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 12819243175) (lf 113263388508236) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929432590) (lf 950357389318963242) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 1062937482922655764) (lf 16846250155) (lf 16846250155))) (node (node (lf 97317584773257) (lf 13826023502) (lf 97317584773257) (lf 97317584773257)) (node (lf 1098977826827436180) (lf 113262583201832) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632900) (lf 140753462091886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363537) (lf 1098986071956291652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715094446217) (lf 1144013271063314448) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325179) (lf 1008922877649223764) (lf 17114325179) (lf 17114325179)) (node (lf 1827037) (lf 7674674271766769500168) (lf 1827037) (lf 1827037)) (node (lf 1144052310303654074) (lf 8560081975002093977638) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 1153052358839484472) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 1523752) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 122606687879206) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 8560117989505461846028) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593089371192508422) (lf 3375481) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 855780697633505422) (lf 105563719794718) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843434513) (lf 140752455024682) (lf 62127843434513) (lf 62127843434513)) (node (lf 131957302001868) (lf 792723705108496420) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1220629) (lf 12483723427) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1144046255204073512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778311) (lf 6493893499862860808200) (lf 778311) (lf 778311)) (node (lf 9445818464107209818288) (lf 6494001601647080685604) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550660251) (lf 8265042144118633463824) (lf 12550660251) (lf 12550660251)) (node (lf 141300197630113) (lf 950336496316022792) (lf 141300197630113) (lf 141300197630113)) (node (lf 1810525) (lf 720654015100207116) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 7674638261661448142890) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 22541666230281) (lf 3375437) (lf 1153055658985029712) (lf 22541666230281)) (node (lf 57728185999369) (lf 15033860192) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 130856850292846) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 8781713105571002810380) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600770206283894702214) (lf 3441023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131954281685136) (lf 1144016570537721886) (lf 131954281685136) (lf 131954281685136)) (node (lf 114912858316945) (lf 140751649767472) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735759) (lf 140748629737510) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954862087250813074) (lf 864774701002719248) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717040857240) (lf 918839889314283574) (lf 101717040857240) (lf 101717040857240)) (node (lf 2023623) (lf 6125057697579801018376) (lf 2023623) (lf 2023623)) (node (lf 134706416615604) (lf 7010555471708161441828) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 8191210140627843104910) (lf 109961363914776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681079912863791333380) (lf 1044951121154342920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 792721504743063564) (lf 1827023) (lf 1827023)) (node (lf 3514795) (lf 1153035865225297962) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 8560226095687728234544) (lf 1204359)) (node (lf 319523) (lf 864791194214252568) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 1004417075508805644) (lf 15503794375) (lf 15503794375)) (node (lf 843877) (lf 6494001588452941152268) (lf 843877) (lf 843877))) (node (node (lf 900803498022609028) (lf 3490135) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7315267621) (lf 13423345736) (lf 7315267621) (lf 7315267621)) (node (lf 8707854109071898132676) (lf 950352991003951142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957033582820) (lf 8707655914397899292686) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 88520417992841) (lf 12215148598) (lf 88520417992841) (lf 88520417992841)) (node (lf 101716973740181) (lf 105565330522152) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609906966672) (lf 140751649931332) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129454063665) (lf 1062947379332612146) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330428896601853558792) (lf 98965710503952) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691405471) (lf 1144037463137697888) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564270233) (lf 7674611221371986198536) (lf 14564270233) (lf 14564270233)) (node (lf 13872483031964266987576) (lf 8707908128071660404772) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 1153051258925187122) (lf 4630683653)) (node (lf 10846928731713944436742) (lf 12080889886) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135754527523827993837576) (lf 1071979316391034894) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990851) (lf 6567833600744187363340) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787525) (lf 3178857) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583345) (lf 139651667968076) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125265038) (lf 1004407181917274154) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722662989) (lf 1153011674492731412) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 6493974569610265067656) (lf 16107462768) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339772796967) (lf 139650862661672) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 720652915320127496) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 1071971071261786192) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119309428007049) (lf 8855256889685120040976) (lf 119309428007049) (lf 119309428007049)) (node (lf 140200551833759) (lf 8855355999663247949896) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810587) (lf 7674701293364533772296) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902529118) (lf 8560118003799113007142) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 8707908145663846449220) (lf 9597689991)) (node (lf 31338833174537) (lf 13825065000) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 122607358967856) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 1153022669072302092) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956875) (lf 3473785) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176731336846) (lf 1144001175226744862) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192781) (lf 950367285326413872) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 936838893184614436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182981044251920580612) (lf 116561320296532) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 113262584037454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 1153002877594271752) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 8265060158517142978576) (lf 1302559) (lf 1302559)) (node (lf 1153027620231053472) (lf 122606285029384) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6241820749) (lf 7674485122781442850828) (lf 6241820749) (lf 6241820749)) (node (lf 141303419248833) (lf 9002803834970951778346) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 79790579942186610048679940) (lf 3539277) (lf 1153052362060709992) (lf 79790579942186610048679940)) (node (lf 12550758539) (lf 12886392886) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 17181696160) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 1153055654421626892) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 89619861667856) (lf 44531361898509) (lf 44531361898509)) (node (lf 1378164161560985618) (lf 8855337962174994251806) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 132506252353743) (lf 1004407182856798264) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718443) (lf 1044928582776586282) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080579607) (lf 9371630615761105649680) (lf 2080579607) (lf 2080579607)) (node (lf 105015911276699) (lf 1080969475899916342) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 7231862342004387381256) (lf 1777753) (lf 1777753)) (node (lf 134705476960436) (lf 8707655926492527198244) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 106113677910169) (lf 123155503644696) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840344261) (lf 1004380791624548364) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 1044923083876270092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 8781713122063677227050) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597579) (lf 3473695) (lf 1153035865627951152) (lf 1597579)) (node (lf 1368227) (lf 918839887301017624) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 140752454778892) (lf 15503777927) (lf 15503777927)) (node (lf 1892581) (lf 1153012773467504652) (lf 1892581) (lf 1892581))) (node (node (lf 10403029131) (lf 3318163) (lf 10403029131) (lf 10403029131)) (node (lf 303117) (lf 15033958496) (lf 303117) (lf 303117)) (node (lf 8707854107422429315212) (lf 1004403883113906214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957033566408) (lf 1153022669206519822) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 114909770817679) (lf 1523875) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702322573461) (lf 1008906378532012072) (lf 134702322573461) (lf 134702322573461)) (node (lf 942163) (lf 140752455336016) (lf 942163) (lf 942163)) (node (lf 13577312605488242360368) (lf 1062950677867495480) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10330573028832560971784) (lf 900799095143464976) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200686117047) (lf 954873085050912840) (lf 140200686117047) (lf 140200686117047)) (node (lf 761883) (lf 6789194527430081380360) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 1153051257985663012) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074084997) (lf 3260715) (lf 1153029269094957112) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 109961766567966) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 950356288330924052) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 7674638245168773726220) (lf 1876069) (lf 1876069))) (node (node (lf 112159850864778) (lf 3285391) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040419495) (lf 139651802185806) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412365) (lf 1044951123436044330) (lf 53331750412365) (lf 53331750412365)) (node (lf 893005) (lf 8707655917696434176020) (lf 893005) (lf 893005))) (node (node (lf 7674638256168252850312) (lf 107215269904414) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93696104730989123407757334) (lf 1008916274136809512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 6493884492663606050824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057660081) (lf 1099005863165591656) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822186296669536392) (lf 1008908580776837136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691389089) (lf 9371873840927309676616) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826971) (lf 8707800026287440527368) (lf 1826971) (lf 1826971)) (node (lf 141304358985919) (lf 8707800042780114944038) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 8707908152260916215888) (lf 10134610055)) (node (lf 26940786647049) (lf 17046683688) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 122608298491966) (lf 13893214411) (lf 13893214411)) (node (lf 16443547845) (lf 8707745985290935238668) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671497359) (lf 3375485) (lf 10671497359) (lf 10671497359)) (node (lf 7583703081) (lf 7600878300367170224158) (lf 7583703081) (lf 7583703081)) (node (lf 53331750363153) (lf 1004417077924724784) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438291535) (lf 1098968479770247204) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235091) (lf 116561320345684) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655849) (lf 1080973873812209736) (lf 3825655849) (lf 3825655849)) (node (lf 2023641) (lf 792721504474628104) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 6494019616045590200356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399822) (lf 8855446040869469945872) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 1004396184519131144) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 6051198665889813790732) (lf 15101305037) (lf 15101305037)) (node (lf 1157564758318907584) (lf 1153022671085568042) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 84122371432583) (lf 3457359) (lf 1153055660998295662) (lf 84122371432583)) (node (lf 3288686629) (lf 116560447045686) (lf 3288686629) (lf 3288686629)) (node (lf 130305886871749) (lf 950356289404665892) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 936836692953399310) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175837705) (lf 1080971122617221136) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816485367955) (lf 9371900839435329765406) (lf 102816485367955) (lf 102816485367955)) (node (lf 132505178579145) (lf 1044957721445335096) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 801737501433020464) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671562903) (lf 100065222246416) (lf 10671562903) (lf 10671562903)) (node (lf 102816351084699) (lf 8855446061760190873654) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 8781388844198808289288) (lf 5973385241) (lf 5973385241)) (node (lf 8523800631) (lf 8560118002699601379364) (lf 8523800631) (lf 8523800631))) (node (node (lf 123708011454623) (lf 837756402310299672) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 950349690724188172) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457315920) (lf 140748226920460) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293455) (lf 8707664940288851722288) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p38214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2c6df440ba2aa102c5f684591b7936e608980b888b308e46db80c31b5a1f946bc8215050e365c15582a71aa2362402a833b049e11648a7822697db1f946bc8739053e350c874913905dd2fae11f800304e908e68a687e51af20aa489640c3818644ba09cc0a90b99030e89b91531a861f946bc8beb17da0a841438dbf1b2e0dfc1c0914521d2454c6a181391b5e1f946bc8215014202f401380471b72193c15382391b1220b41259150817f02fc00680c2a273358c1e78dc4a2631ce489850fb8e7a1f82457c223115d438e32f876e95ef15742af8af6915f051c18f88ae9aab17742a042398fca35e415382a91b1236dc1258238827344bc89c90e30686362489b830705f20ccc89787e51af208545f58bed0272355401a913f1b2e0dfc1c0914b22a60a846a18dbf228a1aac15682ab1b8243ec6a8866d0d920154328823f1b7a20b4127915191b62094113514b8fca35e432686451b7a45446e141398fca35e409c914aa27f1f941438d788273438c8aa913705f244bc15590fb05de43a489f8138a2ab1f946bc82a11b7d186630c823ea2a3194c3b751498b9a421424080c0a1c745446df914922ae438a8a8c7e51af244dc8aa915106fe452a8abc22306321d6c1875155a26e1f946bc8381229545465f58bed22a245148a98d4290c3227c43051538fca0a7c6bc5151a29a1aac89787e51af2085415382ad055636246e08d510cda015487d86c90c7e196c3288db91b7a00e412782270476453e8878824a29b1f946bc914b850e365a87cc65121f1452600d800f029644dc3f28d7917d62fb414f82870542350c6cb8dbf0702451e0609145890612542e651438cb21dba8a0c41708ad44fe0d58372a27b051c89dc04302d544e61e58dc4a26f088c3f28d79053e0a1c1508d431b2e36fc89ac0a10d5609f2899c41900490fc61ee852d07e144c63289116881719643f28d79004e00e401a80311b7235546a183e10a76102a897c7e51af244b61498da2a257194434b51298e461a62893c067048d449635286c6a247074c0e88024a2430e541c1511f8d4637023f1c7e3001144760e88386a23719743634239842e0ce411c82370cda01546e082c51aa144361f0840b8926102a885c3dd0c9614b41f94845891e11fc2e647e58fca368c10e8845221608ba422c7e5221a368a40cc8db10891fc60ce87f1103144662e3849c96bf2d7c3468b10a22f19d434b406380c615d288ac3e10815444e0338574a2231c0c34b483b9076236c42c510f91b620b245ac21d009a198c11848318cde1a5a3f3c7e710611fb630e87ed1169443632e829b1b7d442e02282991a85442636291078d4e1aa42e64233843a19843ad8233001e0c3a882c75b0edd43fe0a182f08fcb43fc6cb87e51b8619848828d43054a36fc6e286ab0e7a1b1a882c7e51b86440e33090fd843a43f287fc7e51b86198410e90fea203087411750ff851a350c87ec045045d43ee39e8dc4a1e30f840268663080d43b61f0804d0cc610223f2c7e51b5e43c487650f3842e08e2878c21d0cae08bc02290f321e2350a879c657043a08bc0228d4321e643d41468d96a1f31b2487bc6290d2d43d635586c6a1e7350c39c90f1854a36fa877c82f108f237442350ed8f1e36f2875c0490457087411550e98252358a250c56106ad126e25085b30935439e231849ca1cb165c22b47fb8ff62176466885ca1c71ec46e148af8eb60c423f2c21d21c236e48728027009235543f2822d062a0c8c6d68dc30436050c3aa852d02b2438c40647e5809235540228d43004e003c1ee821d0c4618fc32b865d0cc208a46de8dbf1b8611d429683f310b21f9441688af21ce0a446cb50e7855a0aac1538dc11aa23624350866700aa085c30e823f0eaa0ccc1878daca1cb0874115822f064619746e187b11b7d438e3f2884505ed438610e804d0cc608ba86fc6b1015609f286ec7e711621872367c5dd0b1a183a365c6cb0c421b3a40dc8eb1035436e32a8694a1b31d6c86ac31d0ee527364e690d921aa134c25e89dc939b436c86a89d10982273286dd0db176e130c5de50db89b6133c5d94a1786be0d8c50b50d989c213542648bc4a1a3434483c50d789a61a1c82f50d593aa276426389caa1a7014c335823aa1a341f4382907ea19f02ac2e650cd8eb6194c3b64af78bda182430387c70b8e12c234fc69f15a21a2457b50cb91ae4326464886ca18f17b42c9850b0c1d1a7e346868715a91a7634f861f0d39431612a82491af5430e2f684eb08be12ca860c5ef214d111e05080b8887b111c21e8574a17f336466b8574a17b42f438b8715209142f68018711200942ee1c590b98f5a1eac31e50b7a12e07cc85ac1cd00491166335823c88a711642ae8452a167165c0df50b18b2e0702857c8a3215b238c44550ab839a02b2440c8e311451fbe3f78880a15317bc20a845f09d212ca853c415096d429620a85ed09e212ca851c7a90f9542862f684fd0bbe183284fc45f092d42761628388a13736146cf82591b4942663dc8385904222ac47941c38d6217320dcc1c30ac206e21c1c3850b960e0a84bc185039607ca84ac6530d29424e0e781eca1230f7426e84d707dd423e2c583610f2942362f285790ba217ea845c17b03b942262f284e30b0a17fa843c5850bed421604f80a30b99420e31a8621009208ca840c147061d) (ReplayFast.packedGroup 6 0x1a3406c51958bde10542ba512d837a07040af91cc9b6f01ac1f3845099d70ea40c5835291cf14b467548a98bda177c27e860e90d748544354875915621d242bc85711cd21b62f6919490d321a443848178cae1a62409c5f10f5236da29ec5e5225a22a445288ab11aa2364409921e81b3148c03a858b06c6491c2aa8551033a205440b88c9115621b446c84370f360f9c3b0853c81ab035406c8024a49f0be48eb521f8b160d8c03a868d243d49360bf91ac8bf717942fd524b8a1a022c0dd857108ad49261af877d0f29491e291858b06c61a3492287990aa6235c46c88c9115621b440b8437032e0f9c0a7853ea48b162c1b180750d1a490e0ce84590f31490622f923f8bbe13ac24b523d83f244da91dd0e106512fb62f681f917d9476e1b3816723b507762f5817703b9464610e9190a473053c8b5523789de125a91ac8d510d548ce8c08196a43f487c0ce522582fe07d404581baa14f1bcc85348e98f32233c47585e911d21ee2466c5f10de24892424c8cd109148c66c48798a45f33747d6883d0ae948b60fa817f0be60bac06f813f03d601fc04281cb216920160398804a45717c437787c70ade038c8cd522986be489e3be8798907f17cc1db883ea44b0ee43e550a78be6429a911c0b70049429e07690a6a44314f48b483fb0d91487e2aa8798a43b06c46d24805a3fa042c43588d51009486e2078438a4331c8490bc8d3242b235446252138406431a908c21d065508be195822f06591fa6004889f0fd1477e1d591dea30b17ac8c2520f8ca218f2906c1770335482e037819ca11717ac1c8908aa3a717c48e9520984de3602903c51d029e14c2117c049045d48162cb808b028204fc04e80c1008e010c901c4510ae206ea447c0e32149215e455888e9017215c405487991d621e2900c66f0e01067e01d80b8832f067c2a58196a3ff453446151698a4645a25f5c52317d547f6346858700e6103c2648438a3f709b43cc48c79192231a8efc2f923bd47e615e8356a3ef00fc198509b9f5e09bc84d51f589e643028efc3671aa11506291854091c3477c47050998bd242628f0c58b23c147ce8e78794a3e30be41c191ef857e0d3a8f6d1eb065a1da43b5863ca3d705a40b08024a3d317cc0c581cf03e5479e2b8856f06a547960a7832ca3c7117c2e651b38bca17543cf91b29117176444551e1833611643ca484b872617b43ea884aa3bf238c46851dd87060d46153834f869e15cc1a8488b8f3e1dec28e857d0ece222a8ccd1990f21426684c81dca3b7060c8ecc5910379475e2da85b7070d475628e87670a6144de2f99136a3a70eac42551538b6e16bc8a951d1811642c28d8c5ed0fae46c2445c5311116223c47188ab11a223b447387910f6e1c143d951cfa15a23428e6c08500fe00928e5c2ed07b547262cb81bca38f00ec05e484f91d6213a8e2c6f7237d470e8a688cea383103c448c8eb1122155a8dfc7810f0a18f28dec5ab227d46ee2f685090b2618328dcc8f110ff232443f51b780e206721c2c5eb07220e128dac39907ad46ce3dc91510bf546c62878612a13b42748b751af8de21f828d6c5f30762424a2a0c1670a8146ae2c391a98d0e1e628d2d0b9234917de2c084dd0bed469e29385cca34b0e9c1c38389060e44e28d1c6750d31468626f919f80e2001a8ced0850049466e27d84b6a333154421c51978f3e44fa8cac5df0a0618328c9c2e707a5464632b822ca31717cc8c543858f3e0e14845518f8b02137c2fc518d8ad615cc8c5c3972125462607190a8a30f037c1094d558a4635528c2d12d02ee22b40ee882390ae208a8c1c5df0a0a183a428c8d510a14606452917f91aa204a1c2c385227d45f62f983ad212545ee2f983ad17d945e62f883a503da172c3e451778f4e1e9431e5175808605ac00d80c0a2e7149c3d2875ea2e3194434c516f8be21ea41d887cea2db148c2f08540a2d7148c2a0516987ea14f28b3c6510d8d4596291853ca2c722ac45440978be20ee437887cc812b02540058096a25319bc3289128a2c31bdc37e863ca2bf0afc1c1515d85f20e0a8adc2f9070d456637186e90c7945562f9839d22a7062c0f651519142453647588e8a2970be41a9513f8bd21dfc1c887b8a27309e431e51378752062c849512f84860d62896c5850bf5449e20a8456a23f238c470486991c621a2874c8812119370628e85790a6236fe857908c9b6f0ebc3e44881910223826d6c1830379208645588209b1322a445588d89aa3060c3c3835297db05fc849446983a611a42e646cf8bda1b3a5f5c5e107ea14fa416c07b105a236c3f948b18cfa19ec2ba484b8f5220fe3c387c8907b087c33e9126906718c431a814b0621001e3f28d79000e44b230cc0430181116646c840b9156205a145c6530d2d08e632a843d0d35001e0618dad0816370c3aa87e51af2193410a8bed1b2e08e46c482b3056211646e08d51013609d441e88cd109222c417b80070516187211ccbed1b2e030c6d6840b1b861d543f28d79047236dc10a833b05e6212c45f8833107e18646a882b91b821a8c3368bea8c33026c02a861904e92fb60618dad0816370c3aa87e51af208e46db821505560a9c1568d511b12370419d80550cda0bcc877823e88171f946bc840b0c7e19243228dbf1b7a1ce487a914c88b30a9c159911f1b2d0a2e3338dbd2262)) (q (ReplayFast.packedGroup 6 0x196c203534b884215d29a4c0c9254521d643a88f2a39f14bc8e78790a673226491a85570f3210e40ba835b2671219e43388d8a6174c2c0ed5347883a03ac861443b8a5a10ea9a2c653212a4d0e315876ea6831d643b7533f819239fa99ec09d01714cee3d487cea67301ac0e053378306070299ac41509614cce2d38478a663157c2b981baa65f15cc0de532d8b921272995c0472653197c2045327881e492a944d2890a614c96204865b09394c8e0f980e581ca03a401253218f1e3c7a98fc68d24514c76276845f251d427e276909ea33301cc3469198a6371bcc44e53198aba15c40df52838efe4a0a98bc45f09714c563319114a6273ccc773824f1dad4c4619490cd06614c3e2b981c0a61b21fc453530b8aa612aa984c4bf24954c1e36d84ad044e154c982c5a903b54c0e1f3876122c94c062b784b8a5ff0edc0f652fda3e614c297dc6ff0fbd4be6023840690af215c3d952f78de612c297ac4a9237212ba979d17f25694bc62b981eca5df11e42d387b2a5db062c3c383b706a54ac62c487610a8a0f9c21d92b108694bae2e3849ea5d3010404752e78f0e0edc3e752e58f3e4b5e3bd92d6a5c7005c0b552e187724b7e3d487c8a5bb1e7c94952078ec2481a96dc79f095d4b662aa8794a5af1b6c25752d5808200ec24d51f7807a47da969c04301714b46230863ca59f1e0c17e875ea59b09dc1c451bd90364534845d1bd211523762c688dca597119437284b0a5931e7c963c77b095d4b161c085cca58744fc8e1908e90cb147422b8453081a0f9c43290ad0a5d11669528459244d4b060e781f2a57f006c0b552bd881a224295dc03b09314ae63299095256f18ac3b652b5903a21f446052b3a54a1164847529387224a4c89f52b18aa61e3c0ce52af802a023a956c77b0f6d48e63b09238a44f0d8491352ab882a12ca954c3e925154a9e2318498a54b05e41b0819ca3671dec8d952a3881e12aa950c04108094a7e3439198a53b15840f9529b8cb21b1a94cc4610b994a5e2b884b2a52b027406048d5831a2352949c8f310420782948c0e309694a3e37984b4a51b1e7c3d9528b8ba21d9c84690afa15e14ba944d0ad114617ea3f7c4a90e321fbc4654869886621a423b5287830a0092942c77b25071e7c3db52818b9212e293fc65f080d49f68e7852e8eef117c25847718eee188c3b8527b8b5212aa93cc5d10ece17e48578530a4ef06140a652758a8a43c419847e98fd21872061c0c30fca0caa939c7870f9110a62148890a4e31954203526f81420302933d2670f21496e343843aa4af226492b925b07ce1d842a247e38fc62032936c6ad04f949ae3b3908ea4d3362417b52678aa210ca92dc6870f35495e91a88990d0e10cc2a88798a4971174254522f85f20d3a910c04b080d466e22f84b2a31f11ec2e6512d8db612a287fc415089d434e1ae9256a18b024c85bc03d008214fa6e0c18d11d701742ba48e38ec2053c2a148dd8bba183246dc0490a8523560c3802491a711dc254887910dd232666f922e9183179c92d48bf8b2244b245ec523244120162648804916717cc85b48ab8b2e492a44fc5d11b8122762f7919a913717948c747b984a6431210dc21b21fd17fe12d90d283bf17ac0ef4237842e08da17bc5e50bfd0bd610d82f485e7086c17942f184360bda13ac21b05e108ee10b823a847f085c11f4219843209d21f7c3dd07dd0fce1ee83f28957179c25545318a3a14c2297c51d0a5d17f62f285fc8f6f17a43dc41db8bd6076a0f0c5eb03c112be2f487b6895b179c25744a98bce12a2113c5e70959085610a822690cf22ac43348099156202242dc8dd10b5209e46e8826900f23244034839919220e22abc8d50aad226646a88d29127238c449487191c621c244ac8eb1129215642a88c0912f215445e486390aa218a209c89f0825221e44f88868fff227c3ff47f7913e1fda407c8bf101d1f8e46d87e28c3b22cc30e45ad913a16b244ac8990b59224e44d85ac8aaf22542ab4867912e155a432c8930aad104e43384128fd7219420940098fd60022932c66b047b085c11e45f78bca17da2fcc5e50bf1498e00d8310a2d3163c2f09168a4c305fc0f6508f8efa423a8c1c5ed230548962cb9224a14f13cc85351b1840e46c2885c0372215436633090d884670c7411950a38be2428a118c21d046110261f084088ebf149c3af414d8a520532116c21d0459091e10f82468c2717b430946118bda1842307c5ed0c1d18362f6860c8a8b148c2a2453f8a4614fa2a1c5230a8511ae1f2846a880b0f84202440787c2101a259c5ef096518562f6861488430f8c210427d844209f225ac5ef096912c62f784b0896f17bc25b44b98bde12e23e7c5f10f9d1f1e2f887c68f9717c43e54d798fca35e2188c22306210c4e1118312861f088c187430b84460c2a186c22306194206111908083e317cc0f841eb8be607aa849c5f3212507b62f981ec83df17cc0f747c98be21f223e6c5f10f9922a62c988a8a3d30ea48f451738f0245ca89ac2212269437e11090dea143164c85050978be6425a92fc0e3218549760c583b303e717cc0f9525b83b616a42555259882a13d422b525782f2421e2c285e5033a460484352558b0a1fc4846525388be12723f8c7f1115949468e18794a48f00ec0465153876e454a90fc50108a14856315869681b3) (q (ReplayFast.packedGroup 6 0x4f8aa56c0ed23d152ae173820107a152a63ad830e917700ec08788ba977b2ef45db84c517892ece26b8bb2a94f13042638bb49767132c26e8bb2977b12fc2688bbca94b1a9436246eb8dd6106c25854a38bc2117c27686c329430ffc24b549f889219540208408a61b160426285f8814b051405280248f2f160417b45478efa1a343cb44a989961b6c2a384af0a9215442fc930d0951151e47888f310fe458c25485470bf152762c8808502ca06ea820d04320021c4c820549b8d5619743645499808a0302a4bc9390d0e24aa8e1c77b23855256189832ea927524c7bf8f5704ae35eaa49d4930496098c6c554939b6209347db542f8b0650bc17b5491918e229aa17d42f114d523e008801d017152362b7855f08aa113c0988516a9172aac3448a52a91329743438a52a89b2c443438b0a9b0b3614130825504da35ba6c2d44d04ce093c6c25485a90a5222a26d44d1ae552267be829f1c91521e7bd829f1c8d521614982991c29520ea41828105263d92a41cf75050e3f42a40d4811c820a4c7065481853e0a647ba547f807a024aa3ed47b1ed60a7c71a547b851a0a1c70a5479851a0a1c70554779c560a7c7b154758662051c1895473a8e60a3414f8f66a8e738bc1438e0ea8e3044c09684b2a8df003400d816ca8db002c00b816ca8d73fd41438f98a8d31c8c8954fe1803e004c0604e279c4e3f841468e589c4f0a3c1528e26a8cf123428b546583aa1732a31c1a901193dbe7b7829305363e127b7cf6f05424032a30c65d2201517e40588aca8bb07dc0f6545b86be512aa2cc4eb0c19515e330822ca8ab37b41438de8a8a726040588a8aa8a30114115544fa10a4b4a6c4cd890f31513612d8f4ea897160c34492310bf5512600d8170a88f4214a0780b8a88b19741165443808605c2a20c5dd0b1a1842a1fc04b004950f62c185faa877166c2fc54398f961f343c29176a86f15848b254358ba617e2a19c3a501a950c62e984d70bf14eae02388bb813a02ea334c58509be01c417b91812549104e1ef8669082622ec34753a980921512934c049009a14fa8dec17b0efa160c1c893ab0fc746f42fd41c7805607740f085a50392071c028855702b20f7c3f15239913245fc91c51a98b06137493491a897d7163c8b48beb0ec2053c9d4542f918e1c729dbd3b7114550b62d084a8a297162c8a552398b1648e4847542b8b4e12a291cd239033521d622e86db08f221d425754298b1a1774a10875b2102508a9d4c77d2751509e3ad9142a83f4594a0f916aa84b073c10554238ede197c29f5421a2d645940a3941f809605aaa0ec5b50b6e0e22a0dc79f23871e548e184aea833119c0125417896e12d42b885c903e550562c78beaa827163c22b54118c521a52a07c043008e14fa06ad3f301aa42d69f981f103de062485a540da37e1f32a05c0d701b60092a04c045276547163e491c50f954cce3d980b12665501e2c285faa80b407c07f8e68a8070854347889710554bc60fd92f0a803171c24b53ff872e073c1c353fd839e07ba9fdc5610ae211529fcc50108a54fde20e80dd09654fd616281f2a7e7072c0c281eca51317449445277839649da9f8c39703dd4fbe347807b27db1fdc45d53eb88ba089a9f4c76123c14f9e2e387caa7cb0744187528783124a1a896c4d308ba103c89653e381be07ba9e8c5df27a14f861ca83d6a2f31f548bc53df8efa1dec54252f18742037c0f85179a5e218442af856122f14f764338798a7b7164c2858456a5e316dc2da83a525e20e943e453d9874207c28e0c5e7238147ce3b391f2a74f177c9d353d78b26142c30a53d58d0e3d029e9c8990f314f462828612a79f164c2848614a79b03b40f751f3a3e614ba9e5c3a30f994f261d183d6a78f1e9c3e753c58ac218429e1d3c305260a1c14f8e20a7874f0c702828d1ebd4f0e14082991c054f06723828d1fad4efe02493bd8cc208c2517c583145d45468a885f8945f15f42c58a2ea777175c29853b98ce619c42ba47738cc21dca9dbc87108f14ed614382931fb14ece32e8230a7631dec3be89b8a4a334b43d88d328f6f1e7c92887b6a75f1e546c4cd890bf115562c5889922fe1e642aa819aa75b13dc30953ab8b3e167484c52fd8afa1d9c2ec92fca75305e48f053a78a06184a9d2c5930c214e8e6e78d4b01fe39ea927c393249d05ce1b1806f032d05be0b9800f02dd4e863b38794a73f141c09d488b8bd2222a8eec39306ca47729cec04501714e6e0538024a73303b425c5397873a0d948f482f9069e0af41c153958d56446a9c9c73f0c194e4627b86f30ea14e3e3c3937ca71b1bc43e5538b8b6618329c4c75b0ee5482e1b1920aa37b46f4450538789da12d29c2c05b248d4e0e1f285cca70309dc012537f8cc21db29bec6f10f994dee3e9839926f31bc48515377a4d64dd66c4908ca6e70ba49b8c39507a54dbe2e885f8a6db1bbc258536b8ece4aca9b4c57303e5452e038868708b1214e2b0855f0726452a428c85310a22084845c8ef21154d9e0228230a6cb1dec3ca53639b12423a9b0c3a30f91477617c91dd07a5187630e886107dd4d7e17c935d8f520e1a9adc79f0ef61ecc3c88705095d4d661b186890f354c160649305044d4d5e13c8388a6ab075c10553538192076a9a8c25f20154d3e03790d28df740542968ec08deb1bec37a863ca69b) (ReplayFast.packedGroup 6 0x26dc2df85bd071e0e2415382ab22b60b9c2f889b5079e543c4de89b8936b16fc2de838f07120a9c155915b05ce26d44f0c9bf133127064db85bf0b7a0e3c1c482a722b617bc2f889e116f926f61e589c0936f16fc2de838f07120a9c15582ad22b60ba417385ef15be0e444de8999079e31bc4db8b1b18ba313c12b824b04b22f5c626953718d126dea8786db136d26662f78c391952341c57094c113312b8612b824b04b2349a56fc5ef0be627fe4ff89e115bd27fe2f989e129fa2b8a4f0c9bd137e27061e78c5d0672313a4dfcd07067232a24dec3cb136b0f2463b480985d20b9c1c785ef0b7e16f42f685f31012456c1c482ad05560a9c4de89b516022bec57086db194e0ce468183cb1a5d26d62f785ed07222dfc5bd89b50db6032461b49bd8bde17c42f685f3160627845e68b810192309c19c8c2f0792308a404c5f10bda2e5c2f685f315d60ba4173838f0bde17b41c889bf172a2e3c5b486db0192532415982b1186d04361c785ef0b7e16f42f885ed04e60e2460082e705d204344de8b97137e2e3c1c880c916d220245fb49bd8b7e16f41c782730712300417382e90be227fc1e7828f051a26f45cc8aed138526f62df85bd071e09cc1c48c0105ce0ba408689ff079e0a3414785ef15d22fdc57789bd1382132c60f4aef8bde03245c88aed89c6307a574c39105d20e3c15c82b129922d9ca768b6a93ff0a1c147828d132731345fe954318d9202615894c8821b0b6c2f785f10bda15b42f9855b15de2bb45748aeb13260a3c14684cb0db61c744659163101242244ff836b183e0f3c0e0806b0219307e2f785ed1a3e34b4a338c1e980316fc2de838f04e60e242b5856d29d22c94a77835706b20c54aab82d904e60a1c147828d191e300467a94b917b1555e2f885ed050e0a3c647872929a553be2df85bd071e09cc1c482b305622fdc61ac5ef0be217b42f98b8b15ce2e1c5c180c913760baca778b8897ef0a1c147828d184a30d4aa18bf6aa6754cc608555586360e1aaa9c2a70cfd54ce1528d0c998b16fc2de822304420e2a651c2870542331263cc6b30c7917fe62b82931899085e10b85fe97eb16fc2de831517e354cc1c34bdb97b21d0c6548c95049a2fd25eccbdb18f2322c12d8bd897b7328c5ed824f17e1328e126826719454e160929384aaa3016c046551989261b32226c44d18ad5416a829518aa9f16fc2de838705760e2aaa6c29319bd33c667882931929552e09380b8aa9332a4678824904a60954693cc9517ea54dc6935547844209f43198024aa8b00440604cff98a60a1c6264c9f999e0a1c64a4c839906327c645824b1945327e12c826518f1320e64f8cff049e320aaa0d5411a1a44d465b8287190a550e0229460aa830a3c1508cb7190a028413e953f808a188488050ef8cae43f2699c123041d33d689894d52a52044c16c4c49989233d46998ca9187234bc0a1875500aa19b417a90ef047d0bc63aa82f0aa7b54f46058293180154f614f8299190154ee2f685f3036204bc10854e58b7e16f4a61812f298e0c6ca7255398ca61a6aa9bc6572a69531e2f6856d0be6156ca635535807e4402a72d4e52a670aa41c554e58ad617c42b685f329c954c641487f700ed54be31486c8aa5b526ca95d0e1093154a639c82eeaa4f12944e35505aa0a2fc412f8c8aaa0b0984a8255258cea334aa91c679048d1136626824904c2313ca858c68823717bc2f6844d02361462254c45d0f3e12a2669c73522552f9e5f38cd31902098c5f14cd384d209745ec4be799a6320c12f8be6aa43290455b91bd14f5547e4bc897f132246f44c6551baa36334c64e825919c554760d5820caa37546c64f825519fd546e128826b194509163168245004954666408be304ce338aa8bc675048d54562b4855b0cea1cdc228869aaa27091c16955118be628f2a87c0c9184553a62f885f316cb2d94a748b8aaa1b54346698c8104963272a86d50d18f2097464f550d84a20924641550b8cea542602d8246aa0f048c108524382ee490aa82c26d17b1540e1e183c518ed53262b5856d29915406a808c9d17c609346405501aa0209241298bd8aa032f6c12f8c78a9ff34441e78c5ea9fb1b6c69783cf18dd456e2df85bd22b553ee01e8090a9f353e4a7d8c7904c2328aa7dc2550492322aa7ccc8119c6093c64e54f799be1cec67854f5a37a28d2a79c0f300a201daa78c0f10415453e8a794d8a9df1b6c2658c6f026a3472a76c6db1a5d53ae2f885ed0fb946ce2c191b2a9d30e4457354e780a6533aa72c3bb055e0d52a71c053047953862f885ed0fbd52e62f785f3013a52e2a6fc5ed0be6317c5f48cf703620842a5cc10f2971537638686670d1d536e07880baa9b30154a674b678bde17c45c9839116cd535e02a823aa9ab19bc2f785f10d4a1c8c38054d38fbe3252a68c3670381533e336823aa99b1c0ca5254cb813a03baa64c36506ad2d2e26684e31695531e0df820ca98b160c17b536f8af24dba96ec17b25b9530e2f685f3041d53060648b1aa97f2ccc59784bf165952f611d94bb8d1e225c41b54b980ae03baa5ad4b519fe334c1308c82a96f165430854b5a96a338c1328c80a96b09741358c8a8ff709841338d9e81670cac29d8328806700cc1f787fb016552ce32e86cca7c70e849f154b18b2a080c8c154af8b2a08140de53e383f6)))) (q (q (ReplayFast.packedGroup 6 0x27062048496937f0cc432c893f86521d6c3b6444d821a046ca9e8999136e26544da893f07a60f4489a915b089a27044f089bf0d9632044cc953d0bde17b4236848d092626cc66c864f00720854414886121220fbc2638b4893c3043408d844d133254f44db9135132a456c49f83d107a6270435580a10ad217c42f685f30ab61cd439d94f719c627fc249844f13c233624ffc6cd0cb2186419849c1852654f44cc89b7132a26d435585ef0be227fc4df89c1192253543808c8b0c3e1c5c364848d136527fe4cc89b70d5654f439a873b136627fc32d951893ff322c2b485f10bda17cc2ad844f190e27862158b4315a22cfc8de8b1893832664a9e85ef0bda26fc38789b30256519a4dfc5f10be62c8456a8391169d26de4db8281052631f24dbcc81050e32b24cac395226924fe49f810d19e124fe08d810d079a17fa226c11b021a24fca86950106ca26541e6844c932b0434aa4893f82360434a9e8999127e0d945f394b5073652e4a6a915b226a0b5249fc10d133254f44ca89b72a0a19d4123893f137b002c00a80bc936f046c086803b00b6542c046836b2969265608689992a7a046c2b4855b132a26dc01d812700b6542c12394b50c3e18a41b580932a32113a4dbc10d2a0a19d41238061027e1cdc895499993320a4c1508ce69333320414d8c8e932b0434a9e811b0b7616bc091812b2a0a2f9c33a83cd048e002c00a80c1127e125c32a86970e9e0afc6518c94927f19d4328912b0926545208dc10d023654f44f089bf198a24fc4ca89b70bfe048ca8095052a9e19d4140829305360c041238c7d191e006413c920e932b278458b85ed166617cc56785f1237a2cda49fc10d023617bc2f88c81050e0a846568ce7127e0aec16082c3193a30b4674866d00aa26545f19501005a2cdc597823b0db612944178b351366209c39b82150c8a338a4cac10d023654f46408287195a24fc1618ce9058230b42f785f3132a2b3c59780c9094a267409389b2932b043408d953d19020a1c656893f057654344cc85fe927f043408d953d19020a1c65680a10542339c4f089bf198a16fc2de8387136a0bfc49f89c113fe26f48e68be7062e26524ffc5f10be627fc59b49c1821a046c4f089bf0b7a16fc1c3953d19020a1c65680a1298627024ffcacf07222c5a4cacc410ad215ac2b685af0ab60c648b58ced132a14b485f89c3808e196c88649c1821a046c4e0953d0ada156c4e18317033e06ea4e1c19f13852786086811b2a7a27fc6408287054232b44f08ce693ff043408d953d05260a0414d8c7d191e278689a83a722b5270e2b6855b298607024e0c5ed0be608442ff49bf8be217cc1dd94e9136926f62f685f3041a17fa49fc5f10be6259449f839112a526de08d810d298617fa4dacc85052633524d9d54d1911264e37686e70c7920262528b708237202419189932202197408d49b1853631b24ccc5ed0be606c4a8349938ab643842d78809064214fc08685ed0be6011401f8993041a0d9c4ca85ed0be608341b3835b0be226c44cc8aa2936317b454f49998afa1dec2b485f30ab6423445288990f321a0422a8999237a2c5c3468b6c93332b3c3468af0932b17c42f685f317622ebc57991bd16e52026086880922020114024803f298e264e62b829917f9202632e8661023753ac928410d8be217b42f9810d055e0ad415b811b13260bac173880917ea0c54190832307760ccc3ef8c489013264c173811b021a0aa4a72880893270434a81810d0552530c404cc53051a264a08dc10d0552046c1e18cfe8237046c08682a929c2327a08dc10d0552046c651873d193d046e08682a9056e046c15a82af0bde31f4612828f051a323c404873f0e7232242528b2f17b2320ca9d8992901317c42f694d2823733241438c90821b20244cc810d0bde26541558c311362046c4d982eb0e7e271c68480fb29bd046e4d8810d133226541558c31055a343c2528d090e7e046c17749b1821a202467b8d0d2a660a84aa08bf5190920264cc810d0be626cc175899513620aac1538c311942202456780c9133926ce4cc810d0be217b43ef8d109363266408685ef132a2cbc15388091941266608694fe932b16fc2de8cb7071255041468c109327314c14782871325202612c824b04ae342c642953717d1046e4048c5e821b046c08685f1154520262dd85af025204d460b82a5053e346ca968c88821b046c086838f0b7e16f440482b305620a9c1c48c3518552026404811b2a21202608d838f0ad617b42b685af0ab620248ad835706b22e1c1ad8b2506ce0c5418b8319143245ac3bd8177170a174492a944b00d62f6c5c4480987220e3c2f785bf0b7a17b4a748b7116ea0e2415682ab10122ddc17589b3019213346198747187120262f6839116ea17bc5b886db099631bc61b8d1d019204d44d9411b821a0e3c17389b5023626dca64880907222d9c4d889bd07920f3c574899890130e3c4db94c905d217bc2f98995055a27fa08dc9b51012043408d89b7854e265662983cf199d046e17482e7071e17c4a648995136e270c26689bd0792046c1e789e082370ba42f882ab197a32cc64c83391646095c12c8bdf023633024ded50f0556314a4dbc5ef0be22e4a4cac38f299217c42f98ad7160a265457289bd137e0dac50086890b0601bc22c49b58be217cc4db8a491382) (q (ReplayFast.packedGroup 6 0x42b4205852f1b6e0672219c899246a1e6c9818432a9fb1afc23b54f78f0e0ed43e754ef8fa24df2a76c6f30e994eb626d80b10d7a11e257bc7d10dde13dc9d68af70c1953ae1f38761164953a6a2086cf0a1e1f6a8d7c7c9235e1f3a20fc41f0cfd33de40d914d19ed4f4e38c87ef118a15449e952438dde490aa72c6390edd4d0e30f9342a9c3189431b876ea9bf22c412354d58c3e54baa69c62d0c6e1e2c65e46958c4a18b434a54d183060d5aa64c357069e1e0c1885315809a4c52a63c68905be409a87bc62121ed530e19094c1809208c2a5cc6bd0e4133a60378ce8a95f01249d95475a8ea0caaa53c3a30fb1529631086230f5d52667c182871fbd4d1693893451649522e81582931f39522622290b7080d51e635e82e10162390aa3bc2931f3d51a6355827c972f40141498f8096d32e5c1c88b68a0831f541cc90410c2145ce3ea917288b301bc3448458a8cf0f6c1e8839f0fb151363818689289949c62219270a8c709041ac545d81ea076aa2dc147062e0c3aa2cc147070d506e3658f46a8331ec483a53c78abe15841a951e186c247829e2c7590f5d4efe310938f8c621dba93cd27922854d7e02b808ca54b1e7c95253598d723d12999c7d524e70e7c93952ffa5fe3c7a997c6210c621db297fceaf032a359a959c34f06ae061c18852ad84820d5a88ac65f008e4452955d279247d4aa63c387cca54b2db494252938ab61732945c5f121be02842e687a704f93a4e3ad8e92a4fb196432d8544a4f3188c31886c4a4eb0ba41ed4b018fa62c0292ac4bf2869494605080bca48713ec25a523f8cb21db2845c81d2115489e7ec82931ed5486634685d707d231b2907c0a705ad482e0758024a30b0e648514c4d89e631328bcc7d323a52e065c0937c970f0e7c5c344a18abe12828b9c39907a9456e6608ff0a24f1d9c68d510d873e1f4c9c750cf9fde0a3c83550cb8ece1afc94650bd85d20f5a857c39925bd424635f80b108f131f62798c7ca1130e8c1e950618fa60e641e950418abe4b7a803c05b0121400635f8b7a9fe713441f490af0bf13a4e330876e9d230e0c1a182d09c8f1bfc3e785c71a5f12d425c84150a3534b632c8d27a94a4f1c3624d1f8be21ea486783889a3b45ac2c792749a37447c43885db0d7e4cca688c21d0651343e26889d0917b163c45e4d0da41a4604a034d0ba16e06ea637c76718dd34262c984f1224d341e90c87989a0740b467fcf0b0c16406267accf51e3d33de95685ab03b933d6826860b208533b61d3922e99d3162c9214ce78f22238647087b299b302840124cd59eee0a1c7e94ccf9ff20a1c7ce4b798efa1dec5bc4cc98ece2d62662ce8b050e3a42660cfdd0f1e3fe265ec3e30a4a15d265bd48b0d1a5222636c57d18d932ce65990270e6e40b2659c7410e764082654c2b3055e1f3a06dc0db0482321a653c2a9054e0d5a651c2ff192132868129073050a3fca64fd015201e38f480884730e6a404a64ece470a5a378a64cd0011d2612948034c958c4218a434d4c9182fa0532647cf710542404a645c5590ace06f2644c55f265d321e20c8068990b115c22886552229320e02b803b012132061d78813235e4cea4edc4db09ae13044ed4931926224cc01247939236245c01246b7830653421f5c4d30d6e0fac23b45498f2615243cd4c7d8de64cd2637c5d70afa1a1c1f48c6da4fa1e6a298c57d0a6131a619883290eb60c4a62fc181010606ea62ec3ad27f9314e0f781f10b6e4f12627c0e309ea4aaa626c6f3218131262ed83e923e531060f881ef0ac216dc3074c3983160ecc0f84c378aba183a61ac0e318671bfc25b4c31a2d62b443b083e70f36432c2194a0b8d121a1c505454786be151a617c77d28b530b685e904098571deca0d4c278b16482a612c58b2565308e2c092a8983f162c9ac44598b16116260bc17b2525304635586c8848b087c1224bbd97662ef2600c4cb294d2ff6329883097ef00f4a3147fb84ca1fea5fac6ab29652fa62bc928a97cf0eac9af4be38b16489a3f5c58b25490f7e1ef87ea9433197c50c4bdf8cde51a25edc5df28b12f660bf945c97af0284a4c4bcd807e08aa429c36510a52ec60c592fe970b05fc5c24ad18b1a2b425d7c1ff22f12e6619393be972b0c048b94b9386d2060ca574b91896e12d420e9418971f17dc26e88a7118e1c825c3c7d307a52e160fb918a97031e143c0917722b21f2a21fc05d087e1082469c45d11a524fe49f833096ff073c0f54b7d80ea215a581c3e107c618b4312858f16052dee7f6828120312dd617383d096e71d9c4a84b7186d60f425b6c8ed223e1eca43ac4c110e92dae1f083e5247d2d9e1c783d0969f0e6c16b4b258b1a17748b24b2387ca0f8c27c8b2181c612ca582c3e107c618b431285930a162c0e34b844e96030e8c1ec4aed8a022bb257dc3e10c6e18942c8853f22ca059c3b745318ece14c2384d05f202e1c248304ae1872a07523dccd8515c21ee47ab825f1b152bce9fd90b095e351e4a3b4aef844a0a84a39437b86f6173256fc78715bd2bb61f083e315d3022c572c59708a12b8e1f283e326d92b866c28da51eea09347d74adf830615d256bc18b06ad21ae050827c90af131c90d886b0e4114c62ec88570a612b5627990fe95a3177429f4a198a761022500c2e10d761c724ffc58324f127862ce85ab2309) (ReplayFast.packedGroup 6 0x2b440b28167268a49e479e45ad8b5a2a7a455d1cf119e208e1f38891081a11422d6c5ad0fde208c54c8a9d2b5629dc3b3808b11071df4901835f14a1208e3f785ad153229940c1836723a256aa3f7c06d13d91fa61d790a280c30184123479b8efa0d7c91846d984ee0b6236ac65b0cb245922d6c06d153e27b42c185d52aae229444c85ad154229948ed8a51185e29da2d6c58314ca147e8ed816714a229dc914931f0d0222ac54b4433808605b20edc8831046076a1f6c3ab2aed0fae35a8496819b196c36340cb8f3e1dec673406d80da288c065918327a222a4282855d0b1a1f6c066876715422a5c3439583098e30d454d40cda306163454e40cb80da288c55080cb153a1d9c54c80cd0a16032c54e876700da2a1c5118aa114ca0fac1ad836114ee0be406693d7218e1f6c2da85b707561e1c1c691ef2675033606684d3152d0fae03680cb153a29945118aa1150e2c5c62c879b1546431c3be85b717ce29da065c06d150e288c55086cf29d212ec28584f90f522a640bb85eb0d722a5c54d868708ba103c3f786d129ee29dc1b08b210b4a168c06540cda4ce2a5a065c5dd0b1a162c0bb85eb0bb61ae44938923152e2a6c343843308ba103c9e98873256a16b41f586d90daa11dc06580cd0a3e14841f687e898b331bc54b406d80da2a7a590c58b06c21df49ee4a2380da2a7c5908a23115205dc551877b152e49145284b2180da2a7c2878b2115461f4430993cf1e762a642da8a97097a48ac54d4b2180da2a7c2879159162f01b454f877b0d9e2a643cdc58b02ee17ac2ed8a9d0ece31243cd8a96838f13bc8cd406d8bea162c0c8955700da22844528899150e071c55087e118e62c5c55191d314ee49ac8478be3153a1d843439169152d2c5e8a6858b02ee17ac972877b15362244277845f081a2c820e3d159150e162caab88a522fe2264450881b0bea248c0c8806d02ee17ac0cd819d029e2c5c53b926b211e1df48de8a9d0ec2071c55185e122d60e3c3d4855f235d2c5e2c59557114a17d40c8806d0a0e2a1c44c88a1229a561c8e98aa30f3e1dec25787990da21a04175875087bf0d8458b406d8baa27b4a0388a522fe22640bb806d0b0617ac54395a5152e0f7c53b877d06c249ac3f58be318b23c8c54e806b0d02155c3f0858f081a143422b43df87be1f848ac8f2287bf2a6428683df22b30d8c52843df9e463c6c3ee84bf0f520eac3c38a9b0dde1f3a036d5a706b617542c18a9913da05dca0388a5113245fc0ce806b00da2a743b38be926ee15243ca83e714ee2a1c340877b08a65454551406d8b060d6c4f681770baa501c452917f033a01ac44c88a310e222848a68d0d029e17ac2c7806d14ee423c5f187610d02150c92c83e7153612fc22e94fc80db2a1c2c1835b22fe067403585d514a201b41ef87e11542474ca258f198ef62a8a1efca65150e0be41998929124a108c28683df0f0e474c3d483ab26765624395915907f6114a1efc8990b061f745518c731e763c643bd879f095e155c25f814304ea1e64333884707bd56ae54e8c23152d56a63f08a970d3a3d04343868d1669569e54b95a58baa294429e89ecab4718a436352038b2e17542c192fd23e64ebc0a783e70976480aad0c8ef2b3f22643c8559d8c6a1b1aacdc50107ea1262967c769259d56663a187e0a8cf0d94a334d0d8baa34329d0c57d2741565e3b3953aab2b161c624531f8b0e4c7aac9c5070281328e0e88ca2a64b4c9424c55918a0a1b3a966d2cd0049563e283849aab1b1e1c1da91aeab171dac1ff8544ab131da43af55878fba518e3d494628aab053c2aa55858bbe140c3074dad86ce36b2ac1cf3925723ccaac0c3ab05f24cec8af8358aaff053c97e479b8b261e6aabecaa7097a2ae2a75c47729d61ecaabdc3fd216e503c934804e95ef2bdc37784f70b6616d4258856f0f8d4c9e25e9326aaf34584a7b557785f22f9c1c18221224555d640c821aaabb2284aae9098aae7160caab53f987ea022c9fc557187ea163c899808108a155beab78bb70d1a2d1aab7c6890d0e2ce2921c45f248530de2ef84eb186e1ddaab6c4eb0c1d55ae28586ceaad31654307556791521a72ab2c3ff1649558e3d88f3caac318f4360955f88c209e4359555d8b3e17eaaacc7710b8e16d49a083ff2ab1556e2e385b522d20fd49a095598cb2125aaabc5d50bf5553e2ea93af8b064ebaa8ad1d32a2a1f82a31c6f129ed288e3e893a692e71e1ca31497192e2133c2708a2292e325c42638972a5b3152c96c50e38a7e438c8b5544d82ee076a5afd44d16bd55367888d6d04be3b82219c6870b0e22642198551235555262b98c80aa83143c3e88614aa77134c93355338e4a4ceaa97c6ef2a2154661f49518aa5b2ddc1af8b34a4332e8c90c8b34a4cf175c1f4868724cd54662be85d70a5d3a6e7248dab01e63a6aa8ac7dd0e5e54463c383ab2675499e2c39266a75b23c443f9348a39f15f48e7486789b602c443393acaa1b053c19855078b2613c430652678a5e223485690c911a2499a235c6b108d5540e85c85ccaa031d9c952534989aa11749a454ff8fa24de61d793789aab16346aa52ef8b2610542788450a2670f8c89949a58ece269243bc871223e4bba433c109101621da3cdc51d0b161e6c3ca840d10cd4c0e40181089b6f196c328844e8f37162c3ca88d111b2))) (q (ReplayFast.packedGroup 6 0xfe424b84990e6a00ec22944a78a9a129c44955bb8f0e1f3aadcc6510d3556de3eb93d0ab6b0da48e842278fa656d20edc4cd0b36228411381daa6ff05fc0fc81f0a67310bc1f7530fa6fe0cb297ac7d507a9168697a85a126712e2e8bb957897132e2c36d8b888b3721e440d930e83b717f417b859b03b5151e2c38546a1330e8c84c54fd83a253f2a51c5792945320e0878c8298bf165c62f4bfd8e562ff299cc587267148e61b09238a88f148ca2351998b0e46625f5c36117d54dae2be936a819b033424c55b58746426437882e926fa1e9c3a786c3237d042e170810aab674c043e653058ea212143a541db8a96076a113c59f0bf9076e06481db044d230637f95ae83bf032426681df0bfa0e3c45087cf103621e436893049137137c3cb41df899a17f40ef88a08b031d0439a849a8957133406485811136103c45084ab10f22302ad8c18f269556be1d7933aab5b56b41e483cd1ef956b67c183cf1ed93a561f283e1093d375e6eb80ff1d2956ae2948527061d56a63b0889e815b09dc05655a585d656929c6d0a90572207a0f0c06f03c142663e9938c93c316140bb83910efe1f8c4f0859f2131569e2c28d0cab4b502c09d527b8da2207a869c07521a507861ae819c83bf21e440d80c903c2077c2a9927aab0f19543a6555d85263e5267bc9e102ee160c3bd8cf72ab9560e64a874c8cef19dc3c55577aa2e0b5aa96c6932a59496e1f4925aaab7011492855418b2e4fec0df553b8ac20d62a96c6910c794e0e2929382a6ff4dfc1945515938a540e2668b9c938f137c26289c6a9fb0c1464854e98dde1f82a72c24119d934461118d10a973038c277c4ef10bf117c25a480f901e217aa51c5d10a5d4e1e27f874ca617117c9c352ab8a4617bc22f84ed0dd64aaa8f1c5ef23c5169e43c881b0b56169c985543b880214fa9fcd04d051e3f7a9f4c45f18f94f762f7845f09da1bac84f86c30d82469a983c0c9260d4f6e04a869d0f71495ea0a88af22d12ea6a0a9169029e4fa22aac5830d0e2ea426e88a50aaa495a905c48d090612c2073c0e724154f4e82682a11f054c3612182d6a60b4c3498253758d1e0fbc9b6c85b11714c162669304a61f0324987534585c252e298dc36328950fae1f383eaa53f01c494f530fa60a4c362a984aca5fb1aec972c2e10e414b363b38790903f117c27493348957207c40d887f114250ec25552cb8bde1bac8d352aba946540a93fc4ed08be1bac2f784152596469c36183f7213d469e31e90b9234d49ae3c3839f0f99499e064930aa4b3117c276936ca48713ec9b6522b882a147a914c69108a548663448c72a4070c140a64dbd9b7a3e3c1268fbca3df0ed46548356971f1a1c5c7519d8ace06048ce51df883615d28ead3b90d2d32162b88c85009611428e9c55f261d46be89192cca3371a2491451598db62a6a897c3a7225d44b61b0923921153c8e84280c09e33134c89686db08ba103c43e92f50b46155a673d16b0a8a163c8784ca388021512639c2df297131be77e828f1e8d316677082491ddd312602481709433012c50c4c3585463c2a618c3e914f52ea626e82f6974b15742594b9ba37a27a25bcc5290b992dde29f927f22d52dbe39d813e91d31dec4744b559ada3b841268eee962f05746514a238b2e0594abd4a1f857253da4b9d4910e3d22ae3b08d549107094ca734865831a25ca06dc081031a036a3f7c6ff15711ade1118221070516b63448a4e8a3f038c98d44378b6a1f22212c14f037101b603687ef29622a7c21b851f152e29943b385d90bd61adc53b817b0efa16b42be851d0f22473c46788d91122458c21285f88d6f15f43b385ad150e477c551877b26ea1e422d6c68d14a1147e03687ef29622a7c21b808b0b2e147c53b86b714c9147e3b38882886f1fbc54e806d086e52c428f95a8886f140421b451f80da141c21b85ad29622a7c54b8a650baa160c28f88cf11b245348b18b55261a2a6c0719242886f50540b2816722d24fe421b865329c916b68ed8a64886f16442f08523282a0fd4045955b02be11442b49133210a118cacd406d953216b43f78a1f086e288c3b3857d10ca01b4a9d8b770efa54b462448658ece176c53b808b0a1615f428e85950bd605ec3be8865162e1a04455406d9446287c0368ba30d722e8c3b3869d16561a2479f92ab1e79223606b813e886f287c2d687ef0b2a176c0c18b6f0846161c51187672a760fa459a92190a5e1a341ad888d03824324035843696df16b43f78a1f144615f43b385950306176c54b808b23a206ec1ad814f23aa42b4468854915421a245284a2380da2a7250fc5ad0fde16542ed806d0a1e550450f8a9d0ece15f45118a9707d214bc444914d16ab29dc8cb8aa2944716542ed808b14452c5e04587950f220d6c34091d10ae24f6a511c57d0ece2de42f58a77154605ec8cb886511de1a04acf4a1f8b5a1fbc2ca95410bb601b40c18a1f162e288c54b4b17811647440dd835b029e2a7478c92fc886f161c8e78551086d288e54e8a5115460fa4346877b239d287e0368767153901b62d6806d1446287c5aa86cf0a162e6c27c8ba5081e161c2878ba90d0e12ec2ee858d23b6059c5968b6f06be30c2511c5ad0d9e142c5118587152d288e03685ad13da1b3c25d850b0a1e13e42ed8aa1152e2a6c35c868708ba103c43483e7164a) (q (ReplayFast.packedGroup 6 0x16140f0c17903c14aae2f092aaabf31434afc53e185d24f82b44c62b0d3559c60ff9136a4e3515c973822aa2930c541ac4855890e49c2400c04722911ffe04d84a50ffe0862370c5750696537a0abc6670d1e59c445b40cf8e0e19b425280cf0dc22154400407980a200bc323842d2c2603ec03c41438a5a191c0a186bf02ad5a1e2c89164a393049402d9385048e02440c191c8ad0b096c7725683824a02faa5dc25b297559fe01d81252679442e147910aa97719ac217802f0c8e575c10b86bd29750fc601b83f085eb050c17a510bacfe3b3435a910b2cd15a062f092e6a217440c3d88efa82b7442c01b852d02b559fe35a9674acfb01640d3808ca97b093c3358055297936e623683ee85e3050c17847f9813a36e23fac07d0fea1fe442d889707de1af43475669acd237b41478df8acf73b341478edaacf314b479856778a5a3cb2b3ac2a1050e3be2ae0d5c1117159ce146829f1d991dd63188774ace3443c10b566f93e202c44b6566d901e59a4365873d051a3bf2b35c28d1ded4c867a293211e7959a6152828d1df1203e05f880f05320a046f6480f817e3bc41468dee852318c4366415b901e056a141c283053a0a4477842839df20a0c78542859bde37e41428decaccf080c0364439887246dab32c0e51165598e8708542acc3059c6aa523982f248e2b2fc59309e24e2c99a53a98b1e0252973c04d27512ec65d885cb25cd30e606f8c38acbb084c107817f25814876801921d1e11596e1b4878706ad596620784c90959424622e9090acaf15f43dbc7670ef61eda9b1d363287959560fd964aa5131d9c944565381be0354a0790b7026d56ce0fd83d0a7cf073c2e652c586fe4b12958d3e72b65065e0b4957a83274ac40a7819703321e3c0c9565182fe593e1d692c0ac97037c62e557185ce0f5a511d64b0b9216dc28094152b36288c0a28893016a55c48f5564d8ade1142b25c5c90b6e14041fc80b7093159263308383063a4412b0fc17f2c3d591e32b91d4ac8b088c10f834ea673190c99c5643839e1ea41d883889fc73f8c7aa825b1b793f8e11282671b79365e7f1842f1b2d59062f083f5092d58fe1dc80ed0f9e171c2e584b90ae207cab1ec0e505824fca919d2330bf5589617c8393245e58941c1563ba1be1aac09c827caaff1df4abf43118a4e0c42a7dc05b29f527264e48b3505c226724e4c2dd05be2722b1ccdef01e6357a03cc8630ff201e256fc5f115bd568e30f95a2ac6f4cbc94d56358ece262ab19c21f04420b4a8cec17d233933a6344836319d158c624286caa833506483c562f801e0c4ab16c397073a0c4ab15c07f0116069c9a5459b899e166ab14c1f524994fc60fc9610a49706d40d28574a43707fc9f8478d8b0e132491a917f24361e348db455190f245349258551095d0d461e58350aadb177cab6562785560f42b12c2a707a1588e3eb93cea17b0e8485e53a78fae4e9ab10c18b073607dc5ec83d103e20294158855f06ad4a6694c863cac3f07e42ca937f014a07b2b0ec2cb23d142c61d683868107060404190b0833705e41b0819aa6d34da43e7561b875a07cab0cc6c30c792dde85b8b76a30f062c30ec1ed230e07ca1eec3dd0c39585e1ca827cac2b49f42a2916b0926163c97c4c798a4a149c2e085c318f1102632a8408ac2711bc21683eeac23165430a560f86fe4512273c707094a139a8a7c5610692019641e824700ca15d210ad14f0429583605c809f03d5582e5d084c91755582600a800d0121581e07b8deea8e70054006808c9c0751cc152828f1c05581601d844690830d2c11c47ff819e1ffc4205603801a4402b00c64504290bd619b82f4a757092c10a48bba75622ec22855ff831656ecafec5cb03e557ee1dc86ff01da505aafcc2ed04024812afbc6550d3557d628595f38b2618328dbc589236d57c62cb9133004a020c22853cd87424f320e5c1cb03d54c0e064859b260557be10294b69447022c2cb85e107ea50542808a2308a2057c89980b5254d57b60dc94890d9d57ae39c869c82af055c40783f282ab050c0aa55e9849a097c7da55e7803e004c05e55e5863e42024e8c7170862274262fc7a90fb12c46005801702e2317a586cb111626222c58655c5828a0752a71c5d10ba62ac26c4c5831b114ede2ed845d097e1ae49db85fca8bf136405895bd28be042276fcedf2b894fd61d881cf25be428c2b993f485eb443c40c94e30c360bd25a9c77b0efa2d4a052c1c1037a015c01e80a4abc7195c11855e18a52148c0b855dfabbe409c385901eabbf1c3c3869064abbb0ac41ec55db8f9e1f62644cc8906a54f660bf81f727b1342e2c881651a1557660bf92f0abaf190c10b95c387de216c41755c18c9e209c10a4553a3d635522a5d5c32b8110e62a585530871575603984d50fc9483e907827ca13b073c3d4909c832716242a98193087115062c88540aaf7163cabd55d38d5e09f2455c14f115557461ce95cf86ca0f52a11c5910bc2508c8b655cd8d561a9c1c455cb86464ef2ae4c05b0125571e7b68f7f04aa3d42ae2cecf1da209ac76c55c385260a8414f8e42ab83570414d82a51c0957067bb82991c1d3b7e76f826104ba3c7276fcf0904ca3c02753cedf1d4e14b476a55bf91624d2a19fc77f067d499e43c881b24cd43fe27490feab7b174c26c85fc912705140b5454d89fe) (ReplayFast.packedGroup 6 0x24f449586db0959252e49c89010026008c00f80190f26162c0098023003e00641b0893d12621b6c3b38c2a928f0f8459291572e29242e48688fd12521f5c9f04905a0fe3b2482e48ff95a20c9459247b7921a1edc1d887a9235a4b049c186032e12428a3dbc90d111617cca6985770b1a23f48c59093120a254c4af8965071e1eda47ec1ff125112b620792c911e221fc25693272cb2131c47e96d111fd222e48685f302fe222c48588f90b2a48f4a6948f991f224d2485c90d11162e1447c83b117da2582445c90d11f225644458954920721f4477942a911705fc2f98595197a07e431b862d175e242c4ae878b2cf616dc5c989572bde053c44587d712b523e6486892911f22e1449048f9924223e49cb895091f347844a581fb1206251c00c862d048e23e2481c94b1206254400983cd004605b43129101127d25464818b7312025c444a8490392064e5c4894903929607ec8f08903079e251e2fa892f0c5a1894174869b292e1464b7390649207252c0fd8397039e0f84009801f0172240c96085612e2a251c2a594e10b6a475caaa831d0a8553868b283270a7d251e1f083e50c66189436386cd0bc212648b2853f0e760c941e949038026252c0fd8397039e007c05c890307c2251ca0e838312824f0a4a3c3e1002618dc01194e1061e05ac1c685b50a89250618d831d0a89240e4a581fb23c20af447cc0130032023c31686250d3644043dc8941128e240c33488f89b7b05ac2a2494b872e0f8489b918b27fa15844a5971522ae150c8b291d7283a0c5cb13494b872e4ff4b2a913723c20064009808f0bea24bc31686252e260ba4158869b1296525c28c96e7220236f2b89c0130032023c3168625048e1a6c4a591010f71252e4a5894126ee240a8f0c921039e4f8c8f0971316e6163cb8a5713920247843b089210b0624bc1f080130046007c00c93972e26163c8b491650b9e5c5c2fc88a5113245fc4718792ae2f133425f88fcae2747844979713099a58d2b89c9211202004c011801f003224c447a93970ba2246c9a7890ea3c32484b89858f2e2a4784480515787c2008c8ab853f063e0c94b138382a2af50748eb82ab22ae0f428f0c58f072e073c2c183e10026008c00f8019272e5c648f097170a7d47860a7831f070e1ea448d91e112795c662c7858307c2004c011801f00324594b8bc5cf0bf6229444c908f0f255c561f08013004605aca708542ae27248448089332e23423448988a5272e2264847891aae1f0d9c6764ec98a5a3b22b86c76712d1238e84788e303355c2e2b9861cae130b14b21570785f20d949875705855a0f4ab81c5df23625b42b80c59307c2004c1f180192c4614242288207040a0232b7fc30f23ad3a867508ea30c163a02b7ed10b1e1539d673a83cf1c895bee13582651ae55976b2e8c5c8953174c25456f991862802b7bc6db0efe12bab7ac73d1e755bce3eb850f2c215bc660f890e97632ec416581f0adc32404009801921421a544959497098e419428296e111e95bbe1b283d2adbf0d8c487533f86d20e6ca55490b921645561d28bd8a0a7130c99f490ba2aa5b7a484c3e120a5241e1f08909120e242c829c4bd0ece0fa482956ed8abe53be1d194eeadd71f5ca5b4b8786ca2e1a7eacfd505263da2b74cfcf05263d8ab73c4cd099623fab6bc3e100260f8c00c85930a125b5ab72c8a51132466c48756e383ea05fc8e84b2182f22c82b70c08f00e23722b6fc17f29a55b760fe93d0ada30f8400983e5003e5b42b6dc3b901be0b52b6cc5e115f52b7e29283e30b222b7ab6bc08d08a15b560fe9590ada72b445cc8b24abff0edcaff56d18bbe140c05c8498abfb0edc41f818b2bf95b3e038806f128d3fce16581f29c0715e47f94aef95de380ab66c247059d5b2e12382d8a39708048e556c987422f62b63c92d296223d2b62c7b108ed5b0e2c8853ea70717cc0e79382a513160c94456c1840a004c0118b932c4a05c2b3dc5dd15f54f5e2c893d6aceb59d4b3d4c3983f630e2b5fc08702815af62ef860c8d4304ac05f40cf8d42033ab5dd10722cd4b360b394148af715ec34392ccad7303d469b47b786c21edab5bc36b23b3059c8ec51e182f21dfc8f0422fa42208bab5ac1fb0be6037cb2593e325e20b9cb5a85c5039a15842b980650c5219e413e82d4ad6b07ec06f964b27c60b9c16782d7039a49b2b58c6892d615ace12e8fb4ad63132c6c456af83fa592ab56c45708a60fe4899542b881e131c36d942b258d10e6076931c881701c434384e12356235c46c90c9081610e2b55c24b20055aa61b18db4ad4f172424b55498762073caa4861c885305e43be8be308521faa57bc7d115ed5a963c1830706a54f5e0b38542a4770da42c882f9249e059c91d853ea3df0da499b515f8f0e47ba896c3992a220be41b2915f245d21460bb912c867f05ec428833e990b55ac45485950a164f5c902808b0796070464281b8ad4705fc06f81eaad4303b462e562586ca5892b4fc39b06ca0be41c1835107a116962d28556ad3b22444449518a5e70324264840f02ee4bcc8db569b8bbe57bab4cd269277956fe88995be8387070c1c655e58eb65792b4bcee904ca3b2a89cd13905a950fe04591d1010606e40be943ea67300bc99c56958dc61acab49c39f06ad5a467db82611f515a3e76582611dd15a3612f8ecaad17))))) (q (q (q (ReplayFast.packedGroup 6 0x2ed2423c8471cc24154239905a908f211c83584711ce5211e23784751cd10df6417884705e50dee1be837a819f015406744e797da10b442e888509cd033e04c80ce9c07051c0b64c9d993a38f26c5c1cf26b9361e2ea858322a24b22691d14d2591347e3b3951893a315cc8a74351878a0d422a7c10513a1129e2a784a69a1b0ec484e4ae383f650ca113cae3044d32f601795d6960b134c5824aed8bb22bb2014c02929e5066e2c5819a9217176c4854c5f8f4e5a52615c1832cb52fb632396128c97174c70143f18c960fc2432c3b510c92c8e591802288d700fcae540ab815611aa571cae300452dae5b5802297a7161c94f4b738bd23c62582c57d24b5219e17088669607176c8654afb874e3a42576c57d23e5277626d934493831e1cac0496b83a6347a4b4c789225d25962f0959a92c712bc8dc965892c3090c1ab495f80764cf24aec03b0142552a4adc19500f9256602483210455255e2ca87e092ab011c4e1849328264d3214bc297053a37a24a9c5e128751bee37d903092a325444a98f7304aa3e3a4a9c24f0492405a4a8cfbd1f5a09847aa494ba0660cec81c4947928e252c84d826b04d2362a4a5c9471b0e3ea41368fb6928f251c4a5825304aa36c24a5c9471b3e096c801494784a2096412b8da49227251c48995c704a209647ba4947928e5a4412e82651f5d251e7a88f4f04d63d5a489c249049e5aaa00cc22127e6244caa3801901d242d2499cdb5049a3e0a497c5f30b9a159c0f647758c421dd2490c4bf13b9244e110800d003e029c85a490f845a08ac310800d04f9242e26190909213165c04481ba854739a483582a31f29241e0c594c891c73d2474284a51e75222e7a48f3b0e0e3d1a3c9d5910bbe22a44e0478d8c4648523b7c6ff2c7d18b61dc86ff01da4ac4b1f87bb26d112b62b7928089571bfcadd442587a20f5417687d887530dac00986370c4a493c17c8afb0eda4404195402387c2109449a80230ec21d9c5928932804724a4316892b124212ac2128935125a0f8400986370046007c31280190752081c1ca82e7095a2c9479783e9126112b63b6876f15a20c941e843a9925212ac496892f0c5a24ac25e840f075224842128935095a24040bb858b03ae179c009801f003203bc47a808f019201c495a878d17a6155a316c929084a24d4255892d0752075c4978633003e189400c970112721b1458284c10d7203bc47a80c91d4112b649680130c6618dc011801f0c4a0064102967b0d2a1db449896c112361df40bd84ad12565c0449c86c526b112b62be851d0bce103cb4e44258b0624bc49484ab125a49544508879097e176c49083a9095a240434a862d084a24ac9a488f50b4f0e54a554425925212ac49685db095a240449784bf0d2a18b42c19255114642b42fa89210026008c00f80190f2624c42d393bb0402022c21247938d2a160c92a88a511322bec4898583249e246c924890e8d2b0f843b0876712264f5c49944ad8b0624bc49484ab125a49544528899097e176c49083a907c2004c01183e3003e00640c88177095a222c49586950a1a243c1b1908700d61144229858f12111a56496888b1256160c92a88a522fe226449c84a9127a5bc41f080130046007c00c8767122624cc2c788e3225a1e4a256c5f5095624b41d481d7125e0f84009801f003203bc47a820b017603248298e851b9e39f428b84750e763a02255c9210752075c49783e50a4a007c00c84ad126a175434a89012ae605dc450881b120e03bc47a820b0b4e032426684ab26a6543c74285e11cfe24ac0e284ff18be1732483c4ad126a0ea434a9573114a45fc44c890102ee160c49783e10026008c00f8019120e12ec262892b121e0d8c686819d029e01aca0a8453121324c434087670a91241e25689350d2a24243b08767126645a4483892a921324a425689350d2a55cc4528899120224840098023003e00648478793120e24ac48483651225242628080130046007c00c9573114a2264847879307c20f9431b83e30c4a24248b485e11606163c3b7849926e61144091969e921318dc312876d2dbe4112483c9011117175429e890e8d2b24a425689350baa248449780130046007c00c96d912621d9c2d38aed125613141ca94ab0c5b0d6c1b493af0efa246a2d3c9290032007c011801312621d9c31b86250eda24d42ea83a903ae24bc07788f52ae6032426688a11146169c7418ea5223e0f3c3d9829b1d3112b6236892912420ea449785df2e0624e431682052d8e52c44549041019212b2316c9292e0624e41d4892f0c6618b448096e10b1605dc3ea893d0e021e7c96b869511e223cc582887f104223d4267888a91fb1db419548f98b2a0822445c939260e23d234ac6950bce525c49c893d12561b6c3bd840f1206348c2ab47b786ca0f421d4c92111f2243444583e10f6e59c489b83a923d207f448388fd0b1a2b445929715063e0c941c182bd245d241e0c591370be61ea43c3883f0c1232f247ec92f11fa5b44b6b80130032023c31b86250eda242c30589071212262c4b589690986467a484c92d121224aa485c0130032023c31b86250eda24044af87671b9a5b3c47a48fd8c6e18943b6892f0c6618b438087db12ca258c009802302da0f8436d890512651ede485892f121a222c3db88fd0ac2073c4948baf072e486c4a3894a895b) (q (ReplayFast.packedGroup 6 0x177cab44bb18f0e062c5d883569d33138c3904b4782ce06e24d0cb471352135c4d04b4789c613645a34e8386d602526c5c201010a06e2694c2f904820d3a68cc3010ebd344e689826304d23dd2689d00304be3dfa19ec7db0c250bc617882170679333617695929997117c91b459d8ef6160c9d7859d23851c6696d91ff0e31331e1039590998749a4115428582de380c195428385060a1265fd0850c3132f60c583b3264532ee8f5941499732c949108d54996b0ec46c54bb7976e03f40828d4a976f357c07d8e7a976b3c1c6b180ff1be90f7e36783cd11b90a261ef8a0882431f3c39887c8806315d465a81210aea438408e8c4b05120aac0184121823a04842ba8c630aea0bac65a8113024217042d884990232114408e860f17aa31842168471176e2ed40718bb2996b044c08e8bfa9963195c34b482d80a6085c218802b105932be3b5916a995713e49484c978b8e16d4a504c7b8f4a1e9c8b0940c98f30d745414c51843e08841684c3d80164b8a614c00d257d301626e90d297bb299c29e8a4a97131ea45314b838daa1d2c5a6c6550ca6459258dd641253645a258ac00f01212b9e10081832b692b4e0fc94b694670b2c9544a31abea0822066c0cd0d950c462948310945b0eb4991427584ea344c68c4a0d86ce06fa4ddc7db0fb20f34454495b8a4e148c3b6485583620252222c445254120ae58d8b4d07222b4a414c5d1275d19363268d20904f3114694852d1a291936694878f1a01186e39a93948a4b088429385250d56197431e447386722932179c6a5253509d62388472847f1e3c698400584ea0bcc002861b047d185e19b8b14805300a463d86170c9a209c1938828904f00a463d861710560c74665864d0052209c63d482b9056185c2938523261d20ae3268617005231ec19188299996209eaa18fa8904b14b4547464d806232ac14c8c048c93045c9af46178a52149c2e185c514c60e2c18783890726299211bc5230a52159c2ac8171037d00c60188bdd005231ec2e285c30ace156411b8b99187a515c18e8323071632c40df819513d508de6658237005231ec0248ccb12b2440465886570c9108de0148c7b0b8a170c2918c3d046e32c48708cb90a5a185c65f9191062a0e2c5474617987a00a463d90e1197214b40188bdd0ac61564340842f08aa148c5534237806230f42b3855906b606fc0188bdd032a00a463d821d0b86170429185630aca438465c852d141a095c1378c97197e195c1588675056632a411b8cc7097228cc51886db145900c60148c7b0c2e00c465846498f1e32fa018d5352a6e19840184617805231ec01f95cb199654d432e8fa8859b1914127866b0d1d08de39c872d18f100a60148237059a0bbc66682370e7a185a166c237059a209c2d88559025a04a430742cd859a3ea411b802921f6333230bcfa9059910162178cbc805308dc014840519610b3674c8237059a332c74c85232c6d10262d885590e7a4e4a202c3c918a100a611b80291d923142014c029192e0abc2e285c30712159c15881f31852158c2e082b30972331c2b28ca917062b9c5c480c905d626ea166c73d199908f601d85630ab2024c0468127089d01de02880f900f500c67978cbe805308f412585230c2e20a43fb80290c9e192432686451972330c6658cbf1386527c6028bdd0062014c4ad807b00ee108c0ca8a19187900a611e8029056a08de1498caa8053314414f8c05005200ec1258617185208dc19b8caf0a4e0ccc294830f104a443c1ad82250a463a84a6b866b262232fa014c24b0c2e00a465c80391852015414f8c0510521fdc4128819221e2f7416680f908090b361258e831eae01da11bc617104a443c11e824b21e608dc3368055198e0b3461444059e3232aa014c82b112e20a43fb823d0496148c2948409180a00c40148405196a2f72202c5270a46527c65f866b080a32ec42a84230d1e1c443c78cc3247e332a42ac5c10a4616c442a44058a4611142029329090a332c7d4c7b1198532d6029895b1d0601dc61e819102d9256e079895a805308f4125804100962f7461e8053032a3a0c014895b81fe30a415a8caa90ab4c9420244099056225c41487f70496148c0238855197632d465f949f08122f74211802d00a601f44ad8f5783223a4461e4855808e148c42a8487197e4454797c78f199532d629189c31986011c33587110d1e108c3c793291995185e30b8523196908f6291823d196b193c3248cb91986270c413c29f180908f611e882f104e185e9d58027005a00d45ee8c3d1d42314211eccb50672092c2918f2f103220947ab9265047a32fc30b93ab007200b465c949f17b93d5e12585230002014c9d5960117ba193c65f949f19713cbe65a83390aca0d6c2b3823506ae092c2e285c30a4e14a41c483131e5d3c6611a835b0b8a170c29385290aca159c78c838906ae32d418983391e5f32bc879861b05e53c6615a82b7185253646634ec9879e3332750c5230a5206a40b64e9985420a1c6614e918a4614a42194e858ab24a4a741c24d005a0654a9893aa89cf03ec27340cf81ee033a273c46f09cd38be7418e8505360a047174e8585323a0e74182a5051e3882741ce43051a3f4a73ed0f117324592689c4751a2511ce2398d1497db137c2718bb6910b3f1c83c825b1b99217642e84db09ae273a42ec9cb09c6) (ReplayFast.packedGroup 6 0x67410391b5158a1ae4343877b16e61c6455c86d109f2038c655813d2502119c06052e3833a4ade3eb820727c146d63ea91b4a4e713043658f34a3cb07fc1d080ed18a545e626a80069a532ac436580bf15ff1afc73945fb9ce60a3c71a419d93ea2b045478aff265229fc1b08179039e16142d085fb114a45fc9f1819d131601bc52c4aff93ea2b042d08ab10ba62a3c5218d29151e2bfc8bc8ac50f3e27d456085850b4217ec451911f14862ac42e98a6d05f20d9435f8a590f660d8c3b091e52b4d2bfe4fa8ac115862bfc53f85a11562161495b943095ff2a3c9948ac10b422ac44fa85d3151e290c57f8d29a5c629fa57fca8f264e34a257ecd2f0a2d2be68bf81e095eb171c2e4838692c72e24939489d86b64d922d0d3bb0bbe2a3c44e904111524e9c4b193c1296216545c2898b0c1e2bf457f8af509c213ac34385e90ef61e7c2d08af892c74eec44e93a711522a3c2ef9041278252c42ca898b0c1e13ac5618ac5154e2ae49c1879f0ef603244b153c1a77622749d388a9151e177c82089f515862b14553868727064b24477889917c629b4b128a7ea7071b4436d8c3715712276236889d27064eec9e087d7151e140cb5e855f215e428410289f5158a2a9c0bb93e78ef6491452c53c1a776081c4c58205278227d45618a7f08b229629e0d3bb040e262c1028a8f08da227442589f5158a4e0c5618ce98ef633a452c53bb88da227456047b7873a1eda9dac39d2ddd4eae3ea96ed10d94e4e46392fc96eb0e6c5ba5383958207fc52153698b6a171c24c535f858a04ea9aecb8921314d660458698a6371dec98d534d87360d94983c2e70bea4c1a44ec89d153934a63ec91dd14d9227644e8a8f26b229fc1b483a7030629b4498cb1705f234a48ae835304ee1e0c9a68930a6b32a745c28a43237a2b149bd8ac30baa4afa916c5072459402e8058912815b02d423181d301ae02b29a9c6c12c314d46283874ca69b058cb8353458972008a980c45f0dfe4c04ad753078fb20f4a44ecab1260e2a3c44e8a9c8fdf1b440ed87ee913b2274994d39714d9227644e8ac5264f44b4536489d93ea16142fa9557114a45fc44c88a1229a290c0bb83930f6a1dec9648a6d0da20be41b29625245e47748ae91e704160a9c3ec82bd14b222742838363157206743cc826d19314c1e9838a9ca44702d49115307951e29fc4fa85850baa555c452917f25c6290c0e793e313165a2c52c52f78ae24b02971c9e1158a4dec56192bf985e296295bc8a51132466c52c4ff386d2588273ec18b0f0e0d94b4983a50f9249ac2e58ff299cf1aec7a34cc7840e55ac2c685dd198e39f44818ce69cfb0b9c73e52a9a5520a841528e0ca56b1afcab752a99cd60a7c7cb4e7d8bba163473e940f2362331c934c6cb0a9539f666385dd23621b2c6638cd524de152a481d0f129c1168648186db081e16822a8c6db0f3e176c35c845d0aa221bc46f94ea99cf49a473e93bd19cd25362ef91e2928b0884111912091ef087410f84530f7223dc4a284df12994a86568848711b94a7e2f9830f061656ac3ae93e6a527244c4a3803f27654a4602295e2a50304fc01d813c8bf7538c2fd525b875a496a931d3f708be485292dc6f3282d48ce2c29232a4ab16dc1c5524f8efa3622709ce130526521a709cf7b0532384a924c523281e3c8a8cfd6e9050e467a91ec7570f1548de0db962aa44f188cb445221850e3f3290dc247242b002c00a80c0a3ff014c33593eea3e70a1c77851e1850e36428e1c55d0abe19fa6f1cde31a7e065471c51ad9c7a0a347e64c0ba35a302c7ec51ad85020a6471a500ba38646b4a8591e1201609247dd51e184965aca8e1cf831efa09a41288d812a163d728dcd1ad1f063df41348d80a35b46b46da825d1b5546b61319350a33f5ba41408f72a2af455c8b5c28705263bc28abcecf05023b327b3d227276a0a047be4f5f87c60f94258802299ab33547af828105363d9a7afcf77051e3d7a66ac293054233528a8d1511c720a6c7285151854a0a64802511d85fe44725b4c3e307ca008c27d92f695d72da4575514f8dda1a443a84c35814230d28a3c0a7027944be1b783d29c7738ec1498e08a22b0284b0b50fb8c9e0852879d0f31f960a4c7b050f3850e0a047b650d39e9a0a047a750cb85260a1c7d247ff8d461ffa85ac6f30046264a010c011004205b4688509d803a55126a2d3c105320a047194d3b9a7609541298d449a7734ec1368e1aa13734fc70b825b1c8132b633a82d698170a347244c07980e302c1468cac980f0a0414c8c06a127006c00780c0a123097c81350878d361d4262ccc591e210f661b483d8a0ff0284aa34ef981ca42d213fd10b162609fc7854c3580760302589d10b1df109fe13f8eda852f27845894295986a0a5c76d82951bf130d67678c351bdd41e601d895f2c1941760768022a0ab060c0df855f06a533de67b89e6a0a702c453450458296075281cc00f0296451a819d3b90d353f4e45893b912253f1e00d800f01713ef600694489f6f06a401e816a9f5b1884311926304f93716a028dc49f530b6c08280f91bad3d5e30f92b69e270cdc7894f2f8646515a78cc3990d2e20c43c2933a8dfb1bf43c295ae98570e7c6154ec99d925a5c7724ec99d923c741258ed89d93093c12c8ed09d631c146fb4ead9d5e3ac43828eac9d43))) (q (ReplayFast.packedGroup 6 0x244220844b0dc1272e4e589d989b22fb2490c92113b1026632e95348067026407b80329a1f19bc40b49cb9396135c6874033885611c432180329397276426e89caa4cb196c97c515992f627940388a52954b261c52a80731549300619c9264977745645514a1d98022eec2698bc29413134c4eb496f92de28740398a08ab33283c0388b3e944f01d44e7497592ea01cc51352f392f6279452b92f314a5564e55b83e9155920ce41985ccab231d9c3745585a6660d945c44dfd8d761afc55a4df39bba37cc2968dfcab032c9424286ceaafb188c31886c6aaef1abc3d7556fa2163d0aab5d4010936125c2e0944eaac32b442c685dd2bd951660b5889328b1557e23090df2c2e2bd2957c03b255e02e2aa5c6bb0d7e2f1aaa3c1410e76152aaa2c6d5263d54c61298f5caa1f2f3411580490371542ea2b88db91b608aaa7ec39d2b6553ce0fd91368523188c14854eb8b220672a71c591116a5a64b4349618f122582515c6bb0d7e28aa8efc16523bd029605281f0a9b31f5c43647978db61e5a483d5dd120d46ee8dd899d00ea27128ddc07100de2caa675c7d72375154626085508f071e0c1838ceaa9af011c24b54d38f1e227a516c1cf1459050e01b8142a88f02fc2f09446a8572d3434b53eb8f4e16d456f859102ce4faa9bfd16d21e1328e0b485e119451c7e26386870e3d41769bf905d2c3d230e0fc85950bbe56143ed8ad28e3f1b6c38f88c310f24534a154a1180e201cc5084a0780e201cc503433f87220cfa5c8cf5f1721439e05a90e6a4b71eb4aaf4bb181da496a1dbc3b71761139e01784e6a97b044499e54b787965662a55c7872d25521e1d0948693a3159c4e846df87c61b7a2c4c39f0b11528610296ea911f0dac4474d198f5634624afc10f12bd3a4e32c895a85e71c941794a9d863a3a4a377c2072b6d1ba60ce8a9c82cb16440b246e38dd21b8c37780230c7910a62c584288327161c0c951c9807647228d7c6b7235d2f4e2708bd28f2714143c95497806a57020abc25b02ad50fe1f0943ea33b15b48ce548798725ad217ac25705e9191632294bca8930884b1e4c85840e32129d1d3a32c7203e4b5c530da266115a89cd0b5261a44e24c9d0b913265582a1dc69b122550ce0e98463234d354e07a8d52941b060c506542d916a5b4aa09c3b918f550363b59564a817037c1679652a80b05a44a94fe39fc6001a9f7c15f29f94fae657863ca3bf13fc9f39640a1cf141c87345ef8bde1e248ef53e788c650541fa84ff02be57c2951c45d25451b7e31286370dbd4f9637896daa38b0f8c1f2934498f731ec8e2534787ea126a0e1d0b9038618f24a6d347224625329e0c02309f63d7a89cd0b522714a8e25e92a282cb05944a953bb87064f941c443b5876a53dcb228a42a7332e549c1ca432b5d4bde1d680ed25ee12ca94cd0b925310ff61fe8542a5a31d0c96841f583ea5a8a884c5230daa44229a5c04d08a54ca625980229297252c7dc48db916a236a993c3fb0a850b3e10f8221059d4c7e88386c6a5c7008ca0552078de649323f6d20706551b7e85a83e52732008a36ec6dd0dbe1fb2968c72b2aed4afe0c0807f038149ce24d849d07ee4b42903d207065149362758776a30f0ecc8c351a38ca2468a8f2c1cf075a18728d5c403092d465e3e8886ca2df07e492651618bbe13ac9294d8b8f0e1ea41d5812095af1e1c1db8ad69aa30ee43b780ed0ae607c2547ca8f22dd34a61dc82d6958b0ee416a4ac1a5c22a3e1d88573258129fe7718f0904b6357a536c47d0916173252cc01702fa4d2a521c6ff00464582518c14f2b5113be07084ee838f03840e3471b8d721c6a4fac74d0c161d2a498c371137d23c61d8965c90ff28c49d2479789824faa38cc8130abe5af22d0c5e70efa0d8434384c72356103c4678b2110f250b20cec19d0b42290c5c28a8e8d67119435945a1926229fc5368ac5232e23c443f8a590b4246f456045a18f2e262c38c819d0b422ac43eb96232c2227d45534a6d951e4dec38c4a59951e1c640ce8205158246f49bd8ac492632a3c5368393033a060c1b489308f2f067438c87ef1582168455895f9154e2a3c2688797114a22646948a5914fd34a60ce82ed04020da4425c39307a11fbe10096f28e33067438c836b14d91c665478d510e3229fc3f78ac507220e544c585a115622b0c35c86cb017e02c472c47ef8e3229fc56185a11562176c69492bf15811c665478d5113161fbc2d0819d0e321f64102962514d91fbe42595110fde2b026a8ca8f0b4e0672694c19d074633a610292f494b34c7c52c4cab87260be4b838c538f060d4a5b9c36b0b4d223e0b18d8a8b130da46a8419d833a16240ff888f2c462a9c3eb85a115620e848f28c53157255f406280df08ba29644c592a310fa48d48fe488f833a16245d78ac5151e59c453f877f039e2b0c2d08ab10d721e7c2ed81ff2c964f344c58ab9016221d22c4ca43151e223c2c449f5a69213dc55c488fa5c6262c0ce87d70b422ac444791bb0a1216cc63e8ab9017e130c0588e68911f27d40bb8aa7033a53fc56293e713e91626521858913162b0c4fa819d16e61f544474b738b421c62447cce915891c664c58ab1016234a22c4ca8f14860b9c0ce82070b122a9c86385b30a162b0c2d08ab10d72223c9398ab88b1327d40bb85a115622b0c26989f50b12) (q (ReplayFast.packedGroup 6 0xc6c9bf8542a7d71da45ca53458046038c9a251ed8636598a56fc2f929ca09dc13c824316d247b2424c365072654541ea43fd873e2e24add8c2b0f0e17c40c18ae72bf902468ed820106d60e7c61581831092059c68885910be2148c45893eb2b7628343c38dc115be574437f876b264e0ff404855fd8dfe56fa65dc3652c4125963e9896281b7505406d81611976488c2318964a22f163ca0a83f522d214043b5831f23ce0d3c88b844eaba325845c555cf8d4a1c028ccce3f079e39a221dc57909be4664346843aa7030e6cae74b15802e2c52972c4e325c90ea64a28395162e0dac1d443d987260f621d4d15d03062124b8383a902c653949c053458c4a4d12adac20b2c4955c60b191f7037155661c98365245e457415383d30bea545689687d8a8170b9c9b852cdac861f849fa4b83a59a2e0a908c22906612e0e2cb84ff0bc20fd48b48b8309325564a2350dda1ba06e24e3c9c72a2910ee039843a92e7088c90845f78bee13743458972a3b347640dc90dd002e31a4a9a862306264c3a9adc3a11df148de3ec954ca1bb06f42cb8091001e00fc634501b8e0a406a629c78b246d23f66a48e5704de39b231cc2230c4e087431c88fc8f6f07dc17487b6920f0e740f893f30fb2574448347638262113a36bc4dd0d0e3622369d2c926b61b5c36987650ec64372424c2fd18a51f9e7368e570f1e39da36ec7650ec61b72178c8490fce0bc29f1d0e112814bc60fd83a125e2502c9f14a33857e0af4aff43b7874a2b5c1db83cf146657f2aafc35728e954363b0950ca9130e840fd9570a1a703c4b3c4b778b222dda084c4c102112ece04f8bb2977b118caaf4b8387ca434a222d48908890bee1b382fa91a70ba45c144bd897a234a028c0fb00a1287650e8bbc90bb03c442e5433aa6e593203bc26d00ed4f9eada90f0a7cb0bac9f253558fde599a939c5f526a9498e931964a93a315b44e852658926499289cc2cf227148b600e9432a3ff3a549395039803640e2869c16527cd29662948a58a137096c8ff48f7897623da58dc501163534ee69d909aa197432c86946df8dbe48b2416c25b10590396076802301c94d5e3d69356adbf4f0ca34854aadb710cc19856d787963c22b68c24326a502960bf80a524c15ade2488800a01707dcb5b4c89a01654248dc42fb8306057417d8c888cf319e43a856bf8a1a5afa691cd2311bd31ce26b8c72ad9f08048ed56b782fe5adab63cebf20265b06296902aad7308849cd88b2a8bf141c90a540b8b6e1584a05419380e2064a1fec5230b22059c1fe95be8a430b74a2f41598a420562b5ac1f7076d57b613582511dd1328e3b08767194606721fec58f07f9562e9bb819ca6fb03840e3857103e12e0e37883a318a21f4c378909907464df463d85b51705089e1d182270de23142993c58f264d4ac62f0958aa4cf0284af6486787721bfc07692b090071afc738459fa36216d484c410985c202c4064845d0212219c401859f24cd234e1f485d711a534ae46e819c82ab00ac0aa44759a2e34ac23a8c1c9aa7354c6a44aff81622bfab59c24f1b1d59e60c8806f22b1234e20788d2a5d33accb3c8f4a96ef06a45bb520797b615749034bbb97762a8295dd2e92575558602e90c2886b103c2c38434a8530c14a14443f887e068a657c5950bba059c6579560ad5759b46fc4e678b2a4cda567c06d159d370e7338dc301fe4072a08c62128215a9e15e87b8ad47357c78482671d9d5a7e35d92feaa8b148caa24ef9a7e63be2b4ec14f2d331d843b38d5515855a5e6af8f05085e3c2269ac0fd020634d26e9c1011ba55a166b096851e395a46b4884b6ad2b2a6c4c184c315315a4e8858d66ad2312d42ae85b30c1d1ffe5088b4280a301443ff5689933e47d44d1567b891a1b82225c61f2cf50d261a4844a9707157c5c1567d9242277a5d0cba1174d59ee31486cc97432e8426884bf17392ef65de8bc1178e12f45e54bb39f8e075250ecbb31439072e02e844e830b06140e5532987c60f94994565b8ae219faa2dd45b23ad471e05091c697432e8425e8baaacb3159c0df565593522d2c26f938d1681594e02d81a706d206dca6f564d8cae44048c8800b00922834a8b564b8016005405c564181424e7250ac361142923ae02c88ea992332448e6563f8b6e5a9ab1ec2a92cd144662da9118a5d716d4975532d8b6e4cb2b1cc17f03e558ae10981eeac4f083cb3a5621873e0f52b0fc675196128ae0ca8a2aabdb0ab415491852bd94d1631b83e514864d12b0cc1250076401a42ec4e110b90c36a3a830cac2710c459f8b3b099a267ab06c42f059958061e19674abf3516c0dd55ef8abe5932af6d5d30f9519162178644abc7177c84f55dd8a5a06720d9c9fb00e22ab20d1c1b3034615d2979d2f31469575e2f08b4ca5f3087497c55cb8cae20c2ae3d28703e557061c0875d0625554601f9550a49b49342ae8bda80c7029c077805f00c556de3b3819cab6b4c5422188dcab67157433f405f80be03ba9b6c1b107ad110602d803b024e1102166c64f00720fbc9b682cca68b0f8c9a244078846101a03bc42f00ed56a611090b92ba505560ca8154ab370e741e944498892126aa6ec64f00720934029842d2b86533a9f6c42b0c894be633090b497db475c24c46e1825a02fa03bc02f0c8601dc9f694dc88970d2c2ba4441acfa) (ReplayFast.packedGroup 6 0x295450493e287ff0a0c0ed85f70b1e0b9c1b28295073e4f1c2f093e307fd17de14181db06ca0a542fb82e70d960e7c14181db2ab20d942fa946714aa438465d84ab0b6a376c3b191e7063a47b23b1c76308a932eeb2285f50d3a32dc4818a098b6a2824add4c73863a4dfa504ca09268a55e437f876b143a144483187b120bd295666a854b014209f4ae986f729ed17de14181db06ca0a541cf85e1222e12ac17383ff83b62824141955906ca17d41ff946689574384a7043ff8bc21a7465b9481290604ac89a80b521be125cae983ff07690a562fa87d90736464a0edca6303b62954a8886d10baa31cc1c985f703b629544b186b72a220f2c1e682830bea542c1c6827f052a0afc2559175186a4c9c615c7b9149512ae4b183cb079a2e241c9835b0bc212ac05b9459282a5bb252ac5d51496273e4f38a71263629ca46dca9d109117de53181db0baa236c2c789cf2a221b442fb49cf8d3a17d43ec8a4b13ce0d8c65b904a91b70e4cb22828303b6542c1c688db260e258ca8889cf079e287e1569674939f54441c99645071a542c2a58cd5015e45d415f93270dfe244c52b8a5d276e295246dc1db072659141c6950b2e2a0a0c46d82e72a2217841c996450a46152c4b58cd5016e273a46dc393260e0a0a424d2e71b7912aea858b890f0e17c41c985230bc2575c12f96e11b8242dca0a8092871b1b2c2f097152afa568c8a186d52842507c31e90b903a21aac1c642838956076c2fa820b050617d442492bd114e231ca338cbb06ca1e1c1cf8c2b0b1e236c87094e10b6a17848af8a1f1bb6391c28b91958ae2113a615c69d012a32dc6b28a079302281c54448db8be2236c2da85cb2a8a59d41a882a71856495c5498a4f1516313c90c4c2b8d3a3b24b8d48db873e17c461595ba850712ac0ed85f504160e7c5c495bb12c61e1c2f885f511b60f2c8ca88b512b2542c115944528ae46442a2858f008a0a0c2f0971b057e0b1472395fca32b1b442ea8c73288e4f0c14a86ad0d961b1c7dbc5e10da9236e1cf8b892b761b442f885d511b630ac639c58f0bed30aea2383d115cf0ab4500d67328a9236eadd8787116a542c87594570a8a12842f082bf1952203a255c1db095617d43ec820b270112ae2fa81db041617d43ec88db0d3a32dc7a043fd855a0aac8e241db8b220da429185f503b6080457391db266e543c34e83fd0fb20f6c0928cb71f320a7c73641db8b22060c29185d5095630ac1cf80910f0e2e248ca95bb0da2076c4c485830bf2229c4638a0112f930ae2558c2b2476059c5278981282a55cc54996a3114e1a249c94c2b8bea1f6425588db91021d844be91690d9602fc57f8a689103220453844ab8b22060c29188db0be20e7c048878718562e2425595be91b7236c91d8981196e55cc54988a709c64e4a46dc5f50fb24b8c3b092d914c65c6c4be961d114e231c2c888db0d3a060c1b483932d4a4fbc6398fb716be5c5a639d42316be31cab8dc5d514ba25ec52996a98d760b845c752e38baa25f4b0e88a3223e4b3a96cc69d16be3d023ffc7ff13554af62ea92bc9103175496788812e3625f22fbca711496299c16f85f6a59f29c453986bb25194af6b8e940712d931ce5388a6918e6292a668c3632cad192e4f7864b13e1179634085e502ee1fc4544806b04da14342c7845719a24af274dc9eb13c229d24efd72313bd2e6e5cd89e286a7507ca10818706a5376eae58cb10ce21f3a67bc5e12d0d313e54984d71515309e07192e29617431c2d98c4e94131e9496749df946e29bc67b8a72939f0afc613485d90ba272c4e78a0913bd265e501899700e22c2a6a9c06f2d512f061458cb10661276656591bd158d21764ec885d178213545e34c2791aa52aa07fc36325b2309a07cce9b1aa603e407f8dda9b1f3eec6c782631eb9284e1b1835f14255c9e1cb83d0814b07dc052572583fe0e741e84d3186c229d268bc9e706c22982623cd311a2e14b4623572394c20e4451b55a18afa5682ac9c5d926de228c856911f29464a34ac957218662051c195561d913653142718aaaa68f13fc9a34ad7ac3a2b5ab8fcc8305ad54361258d809b3f367c1e78db482e754340b9571da98a555c271858513f15c6e27194c4ac3b5874a885719996e5c5e7cc904b04c63722b89c5df0c1d02961d080a4922f245c9ad54a7a94e0f6aaebd5d71e315c463d4912307115c2612c8ee2ae0715742b881c0ab431dec3b395a125095c063eb9440ad4f5a9c09b56f3996e23a2b78c36b26ee27aab77ca95152229d48de8a3a955f133455751818b0a5a2c8c09556ad4713642718ab484bf5a8c12f8d5904da3b62b76c9e514b629742aa8a52abd31e643bd8a72aa6328d452d54f5adde5bb4af495309b7753d452d4d579b9a36ec2968d56addf5bb46c082491b1d5bb66d595e91ef95bae311830eadd339cc3d88e76adcf1dec3cf876711c24e8251aca5f13ca28d44f08a4ca9eb297ca7a8a4cabfb144450e95fcadc300f4a2c56d784aa356ab3cccb71b11097eb51826104be35920edcabd148e076c4c749898996138c4c4483f8f5244dc1e6883eacc7598c1e683c9204d598eb6b8f40ac9b0cc48f6832ca64f1a7478c861f264d588632b8f189ad735ac3d88d66abfb3ccc77382551e0d4c9e78c828b264d574635b87a9268a44748d747f18b0a05dc3f89406a6ff)))) (q (q (ReplayFast.packedGroup 6 0x1d9c1c98365245e4574048819d0af2175484688a3215a0af417c87ed01fe0bb444f814f2e0e188c87e953502764e7c25d850d2b26192c152829b1bc509fe539879f033a1d9c17685790baa423445088a3114a1dec8a6911f113212bc3c887b316061b4434086b526a229a20efc091033a17d43ec91dd0baa1d9c87492ce83b74cfc07f41738e4a041e61382d481ff05cc07f810712ca1f4c73e410782e603fc14a809103be067207fc27f0122067484688a522fe226408385f502e6076c07f427f9302041e2fa817303b602440ce85790baa4e5c8f480c5211a228c45288ad223e2264405897d14e61e7c3b3889f0f660a9414d89e7020e06549b241db873a0da40fb83d107aa0ba4b5a87d882e717d40ed820b012206740b9908d2c4a22948bf8899130203fe4f5876701fe293a0edc173012206740ed912d221a077e4c08767211a229c46388a3223e42b42ea889f294600dc549891d0d76138c17087b31d32449c5c787a10f461a0c34283dc83b7076c0c18091033a1d9c048819d211a229491a88991146447c450914d02e615e42ea889f029e077c4c08a4f08762a54544879f0ef64b2458187b30f221b4454582e90d6a1a049c341df86ca32aa0edc173012206742fa908d114e231c3ec91dd1302293c54986890d764b920b9c17312ca02440ce908d114642b488f87710ece227ca51814f07ce0ba43b385d514e61e7c3d982a1054a0a6c1478c9d1ef659047eb4173812206742ea839b146e25f40b987871712077cadd86ff14d5070e5d9914482e71d9c440409183860d940ed809102e60bb4a7e417382e602440e1939703160e741b2827f0b6e17840f980c51302293c2908a8a84ff12ac9f193c682e702440ed81c30f6e4e5c1b29573114a22648bf8981149e27ac0b980fe8123070c0ed809105da2e1c13f96cf06ca160c2ea957313d622844528a4f06c614f444c8a9514761dec2f287988123070c1b28283030616440b38091037e59343b595348507076c0e1827f0baa260452789eb00de0d8c3f88a3a8123076c0e1827f06ca17540c185910122059c0df83310b0655cc3b088a1114622948a6911f11322a543cf877b25921ecc3c886d105d21ad4340854b19aa25743a6427f87261adc8ae8365245e48ec56f85f52b69070e53181db0bea070c14188b523d22e14a7991370726542c115944528ae46442c7800f1092178415184a1079a0f243a582c504fd0a8e8f482b105961d34a5685128507070c8f4913705060f341e494851ece257c15e94f514950a0e0ed82e903861e0c89b91e9170a53cc1c981db07fe0a0c2a58cd5267a0af402184a112a50a0e2ea914322d22f744f3427f8706507418288da8387076c4b285d50bea070c1ad83691496279c2c29557114a2264141827f04160f341e4839f2a16163c1a982a2873f56b4a42812314e636043bd91fa84ff292c4f3827f2a162f34a2294570b1e35ac1a9c07514cd09fe2ea835b1496279c2c29557114a2264141827f1dc10a0e2c28a73146e1dec3f882670f3109fe1e5835b04fe279c34085852aae229444c95e884ff175452589e704be01ac15141c38726076c14182ed07a609fc0ed828305da292c4f38363038608aca22804522a1070e13f81db12ca292c4f385852aae229444c836305060bb41c985d506a6070c5398a3714d21dec3f886bf0f3209b4802435386a6076c14182ed04fe292c4f383630baa1cd41518d1304da099cad6435383b60a0c1c989650bea109213fc1db05060bb41c982012a1e0f641db827f030652742c8933727de591439d8725073e257c16a41c3ac8a141c2f083531332152c87380b716d22354b5281c321c64f1c25083050482488a0e1d64511aa5a942f08523112605aca2c8147192e25840e14353ac8a1c949e083530ac21284b5296d086a71b04361964506a618ac18396a5069e09040c392230bc24f0ca9e922d057a235485b939e86a71784b22914326a61e241a943b7830659145b48277117d0e7e613813c8507076c1db85910506542c1cf82e907ff02fca42854b149625f4534873b05ba13640589198873f0e7c0ed43b78baa292c4be89e706c601bc151c7f1146d0a0e1c981db03065a9417485e103b6591414194e305450e7e174884a85075b6414142a382ca0a8c1c6c54b088e3352151d6d90b22060cb22852326a6450c3c485ef19ee0d5cadf84932a790a0e8ef914322d1076e0ed8283272e0d940c582a329560edc9768c39071a1b2c05f8a331c5d0e362f0925727c61a7452a8cb7290244d4a4142a383b60a0c9cb836503160e742fa87d9120e4ed40fd81f7071a1b2c151839f0abe163c65389cb0a36433a1cfd0e1031617cc29184ab2c8e16dc0f980ed05620d5c1a7948d18e50a8e05f85f515de437c15582ad1a5e2bf415189892d4624821c6c5e1073e163c9e3869d27c60e321cfc5e103162584b2284ab280a50ac1c6925707ea43fc1a7802305620904459438dae360254b8c428394c6076c1418295907e2b5a141c1db226e47a45c294f30baa17d43ec828307920a542c789cf2e350a56a858f67290a029c05f933d25a6254a141c1db0bea53cc5c2897d0fb20a0c2c7971b012a354c4f34283873a59148f48b852a160e34acd82ab283a2bbca0787f883b70a0c0ed955906ca17d414a839f2c8a17dc2c793c70d3a32dc17383ff0d96) (q (ReplayFast.packedGroup 6 0x298c5c28b6700260bb410083d70fa613cc39d813f239a14a4b298b2313692d9e176820105460f5a33bc2ed0402298c4e5839507ae1f4c27986770e6a0a8a591d72314e529667ce829b1ef519de00980a10f7253e40db807f0116021464191cd224628cc18482d70cee1bcc3768a589467004c0d78c909463187c310827d002a091a4e5c2ed0402543c8e588bf07a113ee27d8776917f08045ba82011462272c04588bf0c4e18bc10f943a9397080451989cb16461d0415d89129647080452ac2c1027d28ce39a873b12260b1c09f4a31a786152c355873b13b7451cb0b48bf8026022c03f8201024e276c00d817d117e28c44e596170d5a560a518cc8324ca1c9439a89952906244c879919f04ca09ac41e82471ee23de474484b70c3e18ac7ab83950856129400f8b5a93b7004c03f91cd2446028466a87350896091c48949d78ae2158490f49d585420a9470349cf95de0ab42a549cbac0233524e3c6592711253e3f090a28ad715942b59144928b1c5c76c48e799ae239c61f493d9cee39842968de692733ff475d852d1fd124d6974819c926717848a1854490670c44419492d8e7a3e0a495cd8f1266095ca8649299ed20a7c718491b923638541528f9e92370a8448d49219dc20a1c77e491b853e39ca48bcf91053e3992488c049008610ea486c2a51be924065e688fb857a04da47ac6bf0d762e32401ca951d3628ea36bc8030dae23d426184cd178d23d6b3e880393b6200c26584cf13ad200e4ed89d509c62f0a36bcbcb124213645e246958abe15bc22a848508ad18ee7e882991c5918de7d89013080a4082319d27701c918968858f3489e713cc49245f9844208749e144f3928a253a276c5b5280113a6009822127350ff6a22822b008a38ba1f2c08b179a2d7c34e948287c31a745af946a814b06ec0dc817d07825bfa011c29f1ec9007ea3a822f2c5e440200ccb851526008c0fb8b85012229d400f8597014a293c34495d900322602052c0130b2e2e1448f80a480335b242e585b707420b84271877d0b060d6c0fb817f170a17cc9278d070ba21ad40ce8d0b24e2511c00c8aee8047004c0fb809107c64d6c805819d06d634445188972803f004c00f819d20160f84488935a803f0f84011877b170a174400f83e515121b5c1af8a4e87cb004c1f0893726b5008e1f0802287c7002c0bf8b8506d6058c44790dc87c305fc5c28091038e0dac0b1888f23b1008e01181c7970a298a011c01320160dac01183a50c723be2011c01312764d6a00fc0130122245a009c9290026008c31986250d9a3f8449a84e907c25b4c1fe4013804613a4009801f07c602e46638934804702442c1891b038e0f8c496802312725b94a1840238baa160c01189c7097613cc27d85f9125623d445186691a361a5448043e389d2008c1f083e50c66189427641c789d2008c1f0801307ca18cc1f1801f0c4a3f8405c96d90bc2071c6658901121a1b1c4f09243127913b62f084ec89d313a40118b6709d218940098633164618ec36286368c7713a431986250d8e2daa31bd5e7139d13a6494893509d218cc31286370d8e18ec40193450fb1200e01183e50c660f8c00f880328e228cc3d1961707ad13a631986250c6e1b1c009801f11f602e42ea802307c2126c274893911ea5aa449549678f1e40aa47dc6370c661894363801f00262952401c6250026273a31bcb6900460f9463e89cb0c6e0674611892c8c6f18dc312876d002618cc00f88fb2e1a272c05e86cd12ce02c440149c7938e008a5b3c4f7138d2d3e3d08adf99aa2b5e1e7967494ab02f44e74a33825604449944a0985423df24e7d10107f913b674a849909da1b1a1fecaef07fa152a3d1c7a31fb20a3c81649cb804613b44e3c6f31ebd259624696bc92a711848838496923b0e9c8ae490784822d3a46dc3a712c24692456c77b114222948a68899115a0d6c9d048ad96ce4a12440c2052c49219e10391b490971f549e848498ba650f241fd4e90fb9202eafd8d510c16219a3f6d2d52d591ede10981f08bdf0b6c2f785f68f470a0414d8ffa8f431e847cf828f1ed51e8614382a11ff50d265298a570e3e297a033c06706911e6626784c917451e0e6e4824d1f851c367e0824d1b8d1c26aef902f20ee1c5c8364685836231da341d53d133226dc1ba91348c97192c80b90210e0e408a325c64b0e221c2c814464ba03640622fbc7090e1e1c5483845ef8e1a1c5c83345e5938e2e82290c28f1d0d144e2898dd1054a3a2a289c2a1053e376221dc43b05420a7c6fc443b9bd20a9476d4425850237842968e2887ff0a641468eb90a5a3f321eed5c522890f669ec80ed00463fca1dbd6fd05022c4a1cfc2571bd50d4e8088ebd0a5a409213fcbcd045651148c8804504fd0b2e15f894685470f2c1e68295852a0a4c1508f0a852b3b3c14d8eda85070a94816427f9c5e04dc15e8a7f053234ea0efcd9f079a0f246d541db85ba392207fcdef052637a2048c0ff03be02444b282ed170d0246048819d03b609fc84688a50ece22644f58a93183e293a13fc1df012244b40ce876703b629c484688a51132279c60f8a4a83bf03fc048819d03be09fc17687670af2175484688a1114622948a6911f11322a543cf877b25922c0c3d987910da22a2c35a868126a109fe0ef80ff269a298a0efc1db01fe02440ce81df04fe) (ReplayFast.packedGroup 6 0x55cc48a89191142228c452914d11324b2436894b914fa00ac0ce851d0ece4a245f4855723821e440a981510c860fbc253841110c60724004402b81aa278404895731142453496486d1297229f44528899123224540bb85d50b061dec29588e10f2a569c3f88ba90dba00ac53c881102b24702470c01701220d8c51a40d58a8e2b2400b89fb11c229cc0488a49150a0d8406a83971529035600981fb01224f7c49d85d501aa4df452f8ca3016e2afc9d796b1098a2b2c55682ed2d7d23862ea9407114a45fc0eb801701222a140cd9377029e0674a0a8aad0a7a28d2456cab7115a151c55948ad93e2238451988ad03f62902456ca33156a290417688ad13fe0672519c09113c229ea4ffc01325e122b617688ad211927c600b89f091c31c0c2a387d911c207ec55980912a41238635d8703283515ee3cf877b0ece23842bd45d78bae1afc4b3454785ce151a4e5d1f701320a144df496786c65b9a2a3ccc7033a1474103801712ce272c4fd8a5f0afe27fc1b293df150a05e45198ae9155a151c46788d1238242b455f9519156e460c2ae925e95d3272c52f82072c46142c4548b0b15962adc55f82df0d7a1b2c26090189467331cadb49ff94e6272e663896706b6067410389cb2c46431c45485cf1bfa5b9a4e5ccc712ce0d6c0ce820713961f5c1eb838f2cad272e65b82070d3a3c24663896706b606742ec829b2dcd259e10383d1071e0f6c3eb8cc7033a005c4ff89cb265e58dc51989670cc2440487e800d2c2e38ba4b3c9670a9528cea378b992c2e33524e5c017198e067410383db0fae0f444e589fb14be2b2c16f876706c640224e5c38f139627944fc86892b41272e1c789cb19a229724e5c38f139527fe5398a71139717643b386bb2549169e2ec9500802f005c2d3836b1495169e00b85a7149d259e19889bf265e445466a49178502456a480d02112ce401200bc2e7002d22fe313959c87cb098c1f280430f1a223e1528f811eb2095c6be42638542098c6d9824b1b19098e131824d1f710f9600988bf07ca095c7c089d5051e223c7b043e580263d64152828f07ca223c7a648bf802635f4152828f07ca35c4447c22119b11e361f282a11a8e098c72843e59a72380412b8e06853b15642b381c084ff09646ad425184a23e5c1438ff084a30a841478f648403004cb8840a5922e0a841528e0a80ff5c5c03f826504ce36d203fd2091f05018632a84ec802f09fc100807f0d3a022c00b829d21f214040a0401780c2005c1b5807f2322152c050827f21ee09f4100827f002e018403f836b23221a74642808b04a2165c3c6836907320f5c1f2945b01490f96009807f04fe080400b806106d6464434e8c850116094478c86530caa1ea41cc854b0b2e1e342798369169a067458883e522464674afc838687cb152c0218a7105be1aec64796c11d7d09463ec83d7057653d203fc061002e0dac13f820100fe43ac5e6890f04565114998804512020e5409b8d3b07ae0b1499d87d9190a2d7c14c87ee80ff005c1b5827f04a201fc1f2808b16be19de33b82930542408233bcf9705363dd21f2c20104bd0946030801706d609fc10094812d4e022c5af407f8026018400b836b09e60da413f8201226a0284128807f010a4734891852914660e041f294f920710f961b4827f2b465422128c7b9057a04fc24694d52435018600b836b04fe0ff466a86cb002e0dac1fe827f278633544db825107ca0da4100848d027e568c03043e580260dac279836904fe01fcb2995090a52488ca6a42c7850235c2128c01706d60ff413f93c319aa094414ed12b21f21a7420b8493091a2ba2128c01706d60ff413f83e50f71005e10083d10cee543c44791010c42197432b8017053a22fc88a8251058e272c4edc28f1fa1272e1478fcb04b23e92163d005058e4082128c9cb04a2095414d904893970a6c7e0826b1f7122fe4ed8e2e853b251c0939151117e09ac1288e1b053a3f0245fc7ef04b23ec41528e168fdf40841528e408d330a3c7e642c784b23ec200bc6770402543c44791010cba0f4415d8e2f0c3e0b1c870866127ae0e3c13f83950736521c1d182472a12005400b8083257e04fc06081d50ab2156c2bb85950976122c23e85cd0f3a29d434c8ac906be5bca34cc19d0ba24f7c1af96788cef08041e8827f0cee33542a580a12c2e188431480a104420aec489869926b24744a1f81b913ae186233bc27f0d9652c410094a707a116262c487d885931bf4123427fa67e0bb4100827f16e2223c1b591cb117e440432b861f0cba19dc3f78a310592091c717945f0e991fbe17682010cee09fc5b8836b23961f4c45f888f2202195c310865d294a198487093d70fde546c4e58e2f22a2563c86f9617014e06742f180a9027a173425d8c8b029e27fc1af8a8093970bb413f820116e20dac8e588bf111e440432b865d0cee251c093874d0586022c33090e127ae06743b38ca10d1a2a2233bcb7304ff09fc17682010cee272c9e18cd51ece0f0439a872505aa043c12f49b5889656e233bc27f05da0ff213fc2ed040209fc00989cb14c613cc1768201072a0f5c3e986772a7a551c2a581af036e01fc042873b224604f405384e9146614a407183092286384c629844b22da56da33bca63072a028433b82bd13692d9e3b89343247a54e429185912a12541403249b59396))) (q (ReplayFast.packedGroup 6 0xa647c88e0b0e6a3e3c4a8864317a21a3c45b88b9221e216c44194cf1af200046dc91c697a310bc0cf8d788d4712dc25a855d2715086610c900f092638fa10cc48d090a38f204dc6a3013608623fbcd111f521f9203dc217106e225c41a87f70cd6014c321842f080a1a3ca3c807a979f2f3c5e885cc99c7338467185cc9a77157ca9d4d358ab25962688cfa91a69035633780d4968f037c5a34d0b8fba3ada683cdf5053e3b5a047cd072576023a683c0572ac1336e178953313e133663ae87ae99a3108c0494ccb885e10ac6d7425d84ba36925e4cab1131613642618bc8997b03f407b8d3e959703ec5654cbb9bae04146e94c979a26325c1338f6c995f12248c74cab85aa0d341694ca3836204c41084ca1841e3b8264bc26d1a2503d67838df501ea39fa648c2f12b5d30e66ce8fa71fea58347f4459b8b36133cb7c4b478de22a3a016c02d21f5265e7f189968c831904335825b0d1d2b2e7d48dd701e638fa520c27d039e2c2a277d02b203a1c4481241858a0a177c2fb405980b2521c0c286d109de2eea0c2c05907260614b6e9487153e290426e84cb152e462454d4a41830a5b74a438a9f1b0e2a8a325c65d224917de24d84990cba11843634185a90e06122f7c72129220bda0c2c0590fb502b632585ef0e2617da02cc2eb01be141c10e80ad03f6061409e813f00b2141c06f8abd03d64384a30963e815b2a1c28380df157a08740e783ad015a2c2a02cc05914812af6022803f02752ad632b874c9557141c523c8b5092d27663ee8c0a931f171c2da8045009a126249bc321062a49da440c6430856199c9ba48738c8610bc84d45578e5e0b4a21ac6d50d99109e6df94a287272a840cd8091150617d41c989d9148d0e4e550819b0bea1f6400c89f90b0a02445419557114a52248bf898f2d1629721a8cc2705a5066e56385471596066c0eb8c3913f229c40ff898f084e21cc549939715060d4446b90c92d422af452e890b0725109e44c8351150659c45494393956a47f421a43518ef607fc49b8361211e4e84549969915860e5c0b48b6883372b2c3cf8a4714e20d44541877f227e05ec47688ef215a447c8bf839313f24b0cb4e819a872708141b59235113217a41c9819d0a3a17643b38b030afa155c2978ab50f22109c21ac8a915550e4e2ca85dd195e059c5a386cf115255b429f806b09762aac55e83e708690d46538835111022a4a1a8c54714e20d944c789f915260e4c17c8c8b245e2bd48f382bd057e12e48ee962506a22af452e860b05ba0d8c64c4c8b87264572642d3eb256245b42af938299070f0c7b34c7b8b8a16fc2e5809f289e067c0dc4c77a41e0b42629c3a7116630fe1d392ac987b150c5cd43e3ac9602e429e80a107110f660fb83d907c62e0261ccaa1148e2e145494aa795861a1c5534c2380520a041438c7e97d719dc246948097d304940cf4b4b85320a6c7354b1f852a03fc767913523e526a65a589a8941f283c1b08b1e901b29c416f8a4a82ab0a641528f0b1ffe369c75f83c7201a20340aa4bdd9bde0a6c6fc433597ba06e41528f1f25fe3c9c19a89e897bb0a9478b4bcb979638dc1408e2297970a641468fc897872f0c5d0cba105320a0469e4bc397960a641468bc29797378c1408e25032a3782406c3352aea20325e3cd491cc2387c2028e6c978b37fc1528f4697873f2c0ca8eb897432e8469f4ba38d3a428487c4ba1851a36424edcba113b640825d0c28105363fc25cdc42503392e3e4868f34971b3d14b3b8eae884b109414c829b1717397c738852d1bc92e1e6f9828d1de63aa42968efa87ff0ffc6a24425ad8e0a9464e43ff87fe109464e4a8192020a3c7eb8fcb0f1e3f42522cb990cc254d40dc49ff869e128418d8dac8617052c1bf8c69061523a61e0902c91b72b745b1839116a113ee61e947e81ab1ab40a8402b85ce27fa004c8ad00120b9ca4380d50f3e151c00b89f7148a162c52d836300562a041c892c32cae23a43b0819d0d1a45a4554402b80560d942a3801713ee0354a438a4514b60d8c0bb877b248a2a44554839305f214045d4922f07a645748f3819d057e0af43ec84fb0bb2259c55d829b1931004e00988da81cf004c0734b8180264d6a5b9c0131715036e00980da96d7004cb5c48d38026234a5b4c0131df12d3600994389623004cad44b0b8026571a574c01325312b8e0099412956f004c89c4a5f802648b24c9c01313252536009894c9493004cb324a418026488a51ac01326a528ce0098cbc945b004c9914a23802628b24f8c013170124ee0098c7a9233004c511491580264a1a470c01328912356009919c9167004c8d7486380262b8a427c0132be1154e00985529087004ca96481180264f723f8c0132b491e56009927e8deb004c8d346dd80264b2a31ec01325550fb600983ec8aab004c46a453d8026448a253c0130de910a600991cc8823004c8f543ef80264692178c013237d0b9600991768393004c85c4159802622ca0a9c01321750546009863c804b004c012402b8a8e29ba004d487002e22b406a800901222e6a004c8ad01aa0024015836102f217543bd85e901e255cc9bb9363114222940ce884f113245fc2f08beb05ce2f8c0cd87eb147e1a7c17885550a7a10a4218850710860b9466d402b812228e2004c8ad0baa03543cf80910b061dec2f489e102ee) (q (ReplayFast.packedGroup 6 0x4f0c39e8aee83bf148c2f685cd21be03a44598387223a50a20eec0f1267a140c46e858d162a031c06488c30bbe171c88c84990d821cf41fa85f903ba029c13e838101d2292493b8411159507769e18cc318e60e0c54341b38872031a064c1ff274d031e0d980c701e2032428180010b2a21b49f4845f0dd6177c0ee925309321cf49e190ed29c6220c2fc8a3483bb117c28193e90002077c985859510da177c99e895f008e01140ee8497233e1cd4a418431085607864168da083bf1654436850308be1bac2ef86e50e621c9484f849d19aa523c33190ed29c6220c0a841b38366031c9f485df03be52844f741df818e4fa454b41dd88be177c281931d0de6493439e909f093a011c3fc41b3818e03c40c880c9a40e1f5c3798209186d023e22f85df011d031e06381dd1479031e07885df0a061f5ca5093a719d62ad41748bb10366031c064937306b6215497982dd203e077c2648a16836728fc4f18a3900e24daa064c5df29422ec42818ab519d62c5406380c903661e7c60b8a7483672a144fd81b326d5077607885030bbe116c06380c9162a2a8c492879f182e2a1c53b83a714ca0be48ae8a5115ea09dc16e8805152e22a42a6820906ce2c5ca728024818f031c54d85df29422ec453e40c7962a2afc2ef8703018e27cca508a9a818f0e4494288f3104223bc8bf88990efe1e7c0bd85eb0b160d849618c1717c607840ee91b70eca031c2094bb18fae0ba41cd83d306ca2b2a5d2c681239d2c569d58b15232e157c28187d10bbe025c22d4b7780d2009258ac5df23622bdea7f8a86959729944f385df0a061f5c3778ceb156a23744be80950ece1dc48698dcc956b1f5c6954a17a1a627ba31cc63909e526d624e90df15dd19e633a867892df46ec4b7495192a23d841508fdc92a30a1c1478f8091f30e04abb48c986e224741b948b9917231fc14d8c8c91730a4c1508ce4916f114c22792470ade23aa144ca17051122566e687b11b95040e2d98ba481eb03d444a8dcf020639ea44ac0fd2c0d1fde05f891a8cdb1974a4245e98cda1afc4c344e5a1822c545c8441d89ca1f943fb841c8b4b2a6454b89832baa294222dc60d11f2184a0eec1770b1616940ee441d997a353a0ecc06d13c5000645b84f70de6000435187d72d2212d422d85b3096e1074206855d2616313457b8a9915462a5c4648a3d03b222e437441d98b0e1dec3cf85e90bb6147468f8889229a225444881d92509232627b86f30d461f5c5d88a8691732ddc86248b78bda2bdc3798001261613dc25b855d096a16cc2e396910d461f5c45b820305d604ec52889ed06c62a6455185db0d7e4924b7386e8916f13dc37980010d461f5c9858c4d1069221e17c8af4906b260c54c8a9714a201cc8bc46dd89ca001c65e8d111a9d18f61498d4c842f085c80c44e5959632ea251d4930946098c12d826f1ea113561b982f906e1128e13194931aea09646b7421984320a6c1508d728433369c1498d7c842f0a847b940eb96561354596404f88be1b0c36e400189ee1bcc155863d01da0af416080e301d6029c25185f50e06088445c86ab28d222dc027846d0eee177c61b845f249a207c361855d0ae215bc20d86dd0fae1cd4588815106fe14f4104958906b2009c0b189bf06b606c43dc821924ca13940008835042e221c44082931ea5221e1498f5a906b0b341498d7b085a2caa166c2931f11085e2fa8217059a20b61498d76859b220421582cd1afd000638185f5094613dc37982bd055618f4027846d0eee15742b8856f186e038c45c924d0e6a03b43eb82090582029ca3486c30d5608842ef845f0dba0dfc1ac80eb0a7a009c45b841b16220544ac48163137e0d6c0d8881f0432499427284e905260002274c2931f0d139627280071192405c202900e89cb1ee42728fab1f5e22047d944e589ca40447ba902329ba4872272c2171b4222046d44217842e10c441a888709c908663dc85df093252041f384e904320a7c7b98d731d6a3d3c080882c843338ec71b82191a7e385c19d8431163113a614982991a72382c7008ddf020a20b2027c8b701c60aac31e88b909ee1bcc07680eb009e13a410487d72cbe26d43a844e9817e03fe4a8829901fd013e05f80a7117251a435584f7162e13a402786cf0d9a1964ac88e12809f058c05f86cd0cb2196c19881b1009d22de07182ab0c7a22e435586f301da03ac05388b70d86196432d8651017e384c59293910fae33224a8c0ff053e3b3a45cc54b071a02fc02395e2916f22dc3eb88b9017e1b342a548b984fa13dc11087770bbe30dc22f856f0836082436e8b1102a20dfc29e875f02ca1dc245bc4f7249a1b343a748838ed259823cacd5b1abe09246ac466d9322169c4c5463d89ee0aac37980a70c7a51a43a787d7150d18f627b86f30556220c07180eb014e09e431e866d0d9a13dc37982ab11061d343ca85b3116d1e5637982ab09ee1d34a9b874f0fae029c07580e30c7a19b444182c11172171c57a8a9d12a213a488e879492a3012402692e7084a4bbc4c58ab10162253426a8b9e929b399414d8e3e917313dc45bc6eb18fa1a6a441c65d15691e5611893b3156919b611087770bbe458422f85630836197424c8b11009a253231ec221008a556c29e85df0c7a1e54876881080030aac15e80e3014e1bcc27b87031f263d547b9866d0536) (ReplayFast.packedGroup 6 0x160ca629273114a2b6457c89fc910305e40ed86810e6a3dbc46d858316a655cc5099230852f2c3c5838acd052e280a141c2831c911e363c68263111d21ce1528f0a90df59d4b398b1f0e7a24820e3cd5d050e35620bcc86f14ca42f45378a650fa629cc0bc81c713cd05e60ed8a610efe05e42c28a6510a219a41b093772aae299c0ce88a3214e2ea44388a6b121629a2437ca6503ee076c4288a6f13ce292c8c08a608e974644a22874a83b7299443782e910a203c40638a65017e1f5c5348a4b0162076a437c85314c921b63a287370a95215653282e90fa60e8c897485194ca25f442a935d10a207ec00b8a6f0122279c2ea85850fc728dc53987e314c1219e3d19409181521564be885105da005c42a87d314c629bc539809106de5c9c4ef485590a20bb400b83db06de214e0488a6e90a30bb400b8547040e1f5c4b1836f160120b67a382a11dc120864de9246900b1c2c44047ed8bb2259a3c4c3a723e11bbe1d795d08dcf00bc439418d831a30fa324cf2f148918f612c8c00895712ac661454da7c649c2281c5d92dcd089e1748226893b005cb3344498eba23e206ac22101a90fde43385468043008427943ef92e613ca183c3a70d6e07241c39357060e05421f5c2230eb605421f4c3a7156d0d66294903885fb0fa443788892d8a5462064c4f701da03220f3d3b9228103f62da925481b7189c10e86350d9a3352064c6f30d45031e06d81e701fa031c281879f1306536455a80c90ece25e44c092c312fa214c4bf40db81fa0bf40f385df23621e7c06d8a77258656442c6885081b7177c8d88a6503ce03f42ef91b101b61ba42ec877b0a062a1c17c83a714a22bd41b1896707d62bb206dc0fd0bbe46c42c6892506b2036c52880d9152d0d662ef91b114c90bf62ef91b105fa5abc51e42fd8bbe46c454341e7962a177c0f380c7162a26420f3d1b1154503f607e80c70bbe1bbca50896c81fb27b406394b11305031e06384390a0603f458a80c70192230c45481e6839b45f454341b3808e02e207ec503162a031c06488c3039a03f40d982fd03cf03c404a81e685fb140c22f90c3096a1574398886c83cf0bf4416800681fb03f40d980c7019203c42818a87039e0eb40f99097059e15840c4891510da22cc1fb87ab05aa1c9485a838d0cc613b20f2d1e11ae503f60e681b3018e2c5406488c301e2140c07e80950db903f658a80c70192230c0d981cd01e24abc022804701fa0bf431e8d4e81fb031c58a80c9118603c40e692af0a0606cc54383ad25821584436843903ca001c10c80fd0e4a1cd46d08da91b4a12942158b9c83cb031c0648b1511860bf40e6c1b3018e177c281859321420d640e681e7001a004400783f90a9a0794b56844f0b92120c01f85712c365b7a0f3c1cd06b242840d980c7162a032446180f10a06079c392963307de118c1fb90ab092651cc22943f784ee2a1a1f7c9152c9e2a1a0f3c1cd06b206cc06380c901e2140c4fa838d0dda1b9c10e81e707de0b0c52041e78bbe17b4231849707ee297c54341cd86b242842c981b3018e2c5406488c301e2177c28185ed0e7a2b2c0f381e50892118c0e6946f092e49741fb90e11041112605c849d03be11845778221055229020f2c00d03c9100e0148281051e33921acd0a10366031c58a80c91186177c2818acb0e6a1d0c078835921de0e34021854d032e4c442e4925d06e10d6622486dc83cf148c9a383f5116d0796008800f0fd9077696a86488367031c0f381e303ca2c5406488c301e2177c28181dd03664cf43248acb03be0d642c990a10826029c3c4840304f91e2611086290c621aac8ff4403a67a104c0538221055603941c6911d0d861cd48a08b1086b303c499e93250b8e2a1c35b911d14590bf6078896e83bf4384a30849a8367031c0f281e303ce06cc0ef8b150192230c2818acb05fa0d6454343ef9c5e4e7466a435980220e0c1c48301131e28d466a42fd962a031c06488c3159606cc0f181e701e200340f281dd0a060bf49ce92d3008e0d644648389137e13b21acc0c701922a1a17ec0c703c6079c1588b150192230c56581e50366077c00881dd0bbe140c1ac82fd09362bbc1fc90ec85fb177c281873d146a183417e8d3a86b30fbc4c7835887df0dc457789bf009612642e3835987122a1a0efc0f103ba2c5406380c91186177c2818acb07de077c1ac43ef8c3e00349ce92d3127e232454343599eae18ac30f8371003e0e242e39119131e126402589be83bf1bb458a80c91186177c2818789048625841ac82d11596232418a89b508261ce4ad9860c8367031c0f181e7001a00440f285df0a06077c40281b30eca127436183ef28d106ce0ef80c703c6079c0f281dd162a032446181b307f243b4025840310430dc449f41b3900a077c06381e303ce06cc155801103ca077406485df0a06126424d846121be2bd4361830102a21db441091f7245256446e1882d9536132454b4821818e2c5406488c306e120160ef80c703c6079c078800d05560b1400881e503ba2c5406488c30bbe140c9ce92d3008e2014498849713ea437c57a84d5262120163b284970d8644d41f7c3ef05f225a23b2c88721bd077e0638b150192230c56541dd962a031c06488c30b1a0774a028aca83bb140c46e8b15018e032446180f10bbe4cf40ee81df08261b9687096d28827)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fa096c8e91262221c055812d11f2499c3658950825b23a449883bd12c202fc09684378c2a184c2af843692c323e447448898f9a1f2c2af85b50c21008e011828d111125567b0829f1c4924c60559269126224fe05f82072792151a498c7d511f3151c05f488786b6221c47480bf11e7081c2a387d507b523a644380ab24d1221e0558887079e1f5436585470581236e707824b1c39230e7fb82871f3522de737829f1f35223e7ce829f1ce1221e173888691130a1c70648878fee02ac36542c1817e10ea055c7d701560b0493a45fb9a8e095c70e45e98b3e489c8c88657003d167e2fd82a5051a456a160c2c10b3e151a160c2c101565c043eb80c705d20f5c1c783a30bd10b06160885186d6018a160c0ab05d2588c0788095018e02fc3eb83d710a20b049d14873818e02fc95b886a90db0a4491f40ab8fae031c10380bf05d202ac4368f2f290921b610380c7017e0ba405588510fae521437286e9262a25645fa842490a3031c9e18e2f0cba3cbc42885dd19d632e2428d3c30dd24c544ac83fe81570ba410380c7017e1f5c0558c0a8cdb38941408e3881571f5c17480ab040e031c05f866d0fae0ba41e980ab03b6081c063800d017e4404a42427b85023902055c7d707a6081c06380bf1c5e02ac16189f48157031c0ff8207017e38bc00080ab0a961f5c1e9820527ce195cb6986e905864dcc3a7860104f6580cb0b427b8a965b4c71785f90bda09ec357932f084a51b402495c516f20092273ce511ca637547258d4109ce3932425c9d51ca20a7c7c046f9851e39ca2bcce25050e381a1fed47b1c690a5ead1917082f3018c1fe8179179a43dc14b843a87fb0ff40bc8bcd08750ff60bc8bcd00c61b2cad188a914ca0cfc1f28ec914950f9604a805b29f62e4c123433f9096151a14bc6512ace1b220bec8a90d9505e60bc817d01fe018ca169395116a515c8758425033a2d620bec17d14ca292c4f38a6322e6151c4be806f06c635820beca652a1e05e403182a702fa1a045af88a90d96128c525417d82f20a9c2ca81c1030205f4a8781b9052e0f94525429780c60aa41ea92f5054e06e40a7950f0b2a1b2c35595a319a6177c94d94930c1e58c48b28b0c8047008c716417994025114b34415f8bbe458461b845f0df20332031ca6502be05e40319445045608b4a28800d0c42585cb34406380c6031c42880f1017e29940bc885100c6057cb11857901e24f0c2a581db014e58249d1417982be018c0638a6510a203c410283c3017e05e42a593c305820cfc14b886d10e6292a19fd47303b50a5e532815f078621440788063018e02fc0bc93c305821b720bcc85101e2018c0638a65017e057c1df83c3040a50b40b781792766003401f81db1786279a0edc6ab2c2d05e6102942d02de067445a80f1018e02fc1e18e2f084a19849de800d271e585a0afca6500c61f5c0ed857907ae0f4c102836e80c7018c53182970af20ff49e1815f283a0e0c443817903b6214407884f304163f1c05f94a90d861b042498cdb067d221e2bc806311070edc441829905260a0476694091bd9220e778828d050e37bca048ece867f0cfc5374867845608b400796ea90ab0a3c7a6433fad0e0cfa3f1c8671ecd15e61748a6487fb511414bc06314ca0ba41fe8cd480c729943f18063121e0a5c174854a852f2994031890f10aa1f8c0bc80a12ba60ba484c88831edd018e53282e90fc629940318297110e22d4797945121d615e2443c85514ca1f8c0bc8f6f26f6220e0ed8b2290ab2144532885505ba1f8c031839507820ef447482a1121e3df242ac1db02f2220c53247e394ca05e40ed88550fc6220e6dd87d326f22c2242aca6500c6511435583bf077a445407f47e394ca018ca2282970fc60afc39287290e464db43dc47e394ca018ca2287e30e7a0f3439a885101e203fcb02825e8fc721445328063288a1aac14b81db0fc621aca3482e9002a029c63b83d72a2e06c443947e390a229940319445052e076c07887e3054e0af49f081b110aa1d444398881891a02fa439c8812901215607895170e6e592c36e47e394ca018ca2282970fc606c41e494f48fc74f84532406394ca0ba403142338076010c0dc406390a203c4031964114ca4d7403188b5052e05e40ed8a63072a29bc19f859129c617848eb8bf5046630f4a608623210115e621294eb1879018e14b817914ca214407880630a96057c1e987d314de0e3405f8165067d057e0af8a6480c72994031815f872a298a031c29702f2076c532885101e213cc1e987d30e6a1c9439d8a6f067e15e403185e11b764a4ca5a883d057a2e0c5b390072d0e255436e40638af2164429186ab09e602fc148844b0d9a54f48a1878b0cb601942a182d702be039c03145798b221aac006800f02ca51a414896ff08690cfe0ed8a65033a17542bc87e2852f076c42a8a6505d221440bc829705ba0cfc44180ff1bde5114439488382f253c4428488185ba220470282671a7d220614f8e8901e635ca19fc85114ca076c0bc8855052e0b7417480f1015e514419f820b163d0cfe532945102f221440788395067e082c9f0433f83b605e442a829714ca0ba41b783d11102244c11a883d057a0afc441873b096e221c56e8b5116c6285419f488790a20b740ed80f124e6284c64c8ada91072144078817903b63dbc3a688db0976) (ReplayFast.packedGroup 6 0x20caa180bf2cf6120cb2592470582010c0dc8027001a124c1e2821508c60b649fe9134842b03bc7958ee71dae3c6c73f8f370c9e092c10a41b9800e4e340dc84b508c70aac1aecef5050e3b5a0dcc2f3066206e2160c2e70106592c923802d017e124c24184952cf6550c04d83c50796111c99e82d905e60b0485484b3225215747f19165050a26fc52542c1805a0b9c99e809b078a111c16c82f30da2523c1e78b69017259ec041964b248e001c05f8493092a550c05786b505d20f2c16d835d185215140ce8a710e3a232c8b1936f03720a744d68add26062d820dcd129132d020e016809b05ce0ba41e283cf0796098c0418233088e02e499e80bf2cf60b6424982f319ee0b041ae8fbd037258245ef8597089e15c40de435d85e6523c086833106ba159c2b285270b860f8caaf435d8d4a02fc24a89b5289e187c3de87008583118c85484b32c125c0a041c083058200b435583cb079e098c17491671db20a7c6fb4083858200b4340835d010619224efca5b012236ea041c3cb079e098c04d8ec905d2020c35582210d964a6c2428af30112293c13b80252e42292a324c3cf005a0f2c1318d0686bb0ba465b4335ab4644aa160c3cf079600b45008263813225cc0dc402d879e0d7401682c1066a27bc1e586492ae2440432b809b05ce0f944f98263079e0f2c4ef49f3854a37da4f7c02d079e0b9c4f79641221527be04d83cb005a0f3c160833506ba1924ab891010cae0f92251c8eb01190e7e2fa87d50335098e12c826286bb0b04016809b05ce0ba41e783cb094627e41c987d5158e0e7c048947315064e741ae89e393be3c7a251c2c1005a026c17383cf07960e7ca9b9473273a59a415684a307cb0f9478f44a3854a3ac46fd439f894643bc488839f13bf0a946f849119e3e3bac12b8d6689475a141cf83e59dd6096479e439fa2160a94b20839f1a6d0cd604d82e9079e0f2c8c8950f179a43aca2896852cd229c44f382ad25fe3ab415281951a6d0b06016809b05ce0f141e783cb05822e648818661153a1924a9a834f066a37c469b8ddd07ca065450242c187960f3c016809b05ce0ba41e282c1122243ac18d9101069e195c25183e512961ec479043e587ca098a251ca830d764c821f2c3391e250b0687082c107ca3c7c7938f2d1dd63d1475783390a5a43842518b1d2c4a2c9a251c543094229321f2c6bb14b90b06a878bcd14065a7c53842639dd6442c15296411bd500b61e7843b058211b456b82ab055a026c17383cf079602842238be9004e011c2518423107600b413183e4805b277c0168eda93bf0a846ac8edd1d963b54a7386472b85128e1738ad7088e011c1e783cb046602845f482ab055a026c174869d094600b48ac8d5893ab3b5c1508f3492f3574c2e649638ace158c2948b7691d315742b08068805b0a847408f431ace3cb40168eea90773b441508f1e87cb3b2c12b8d5885830b9c1e782c0876b1f5417485f503360b6c3ea8348853b22a405f416b998a0a841f2409b85ce0ba41e783cb054e0acc158816b076a026c41d829d15de08cc05e80a31a5e2bf436b85898b120a3c1508f628b133fb41438f90853b0ac404d83b502d60acc15382e705d20f3c2c483cf10760f2ca8786492ae2440430f83b502d60a9c17382e9053920ee04d83b502d60ac415982a705ce0ba41e788e92aa21626ab78b132d2659a48858e8100a2011431280bd01462bf204dc16b054e0f3cb3a82b310760ed40b582b1054e0b9c17483cf07964384b0f809b2a1e1924ab891010c3e258c14ec29d2a12165c6d6831b0b11258e15882b32e06474c579931719521464276409ba1c211b4aa8956f16265a4c8858e8101363cb241dc3b505d21f6204dcf3d013620ec99c48e982d60a9c56b45219ae20a3c6be43e58a4233121dac16b054e0f3cb3a83cb079e0b9c0b587d5076a258c45483e521c25b4c2ef85ed054e59a417390fd11d2592c30f824687cb06e41f2950f0c92187c18d822e92c70f3c0b582a712c659a24b3ce65051a3fb24b1c2e7017d0ed615382e7053a22a405f9668853b5864803803f15dd05ae14e8963270a0a9c17382e9079e02fcb3d8fc7092a124c1da804325a610cc0b5809f0a460434883916712c2114c65b43b585ce258c05f967b0926592c14e93852a860a9c17483cf079654944b0845316be0cc419489bf253619643ad86cf2b461a9c3ec83b5048d258e15382e9079e0f2c500911b0cba4404abe95a30d961a9c0058247076a27541e782e911521f6214ec2a7079e0f2c4ef8597053a2804a198978853b0f2c1e789df0b2e0b9c1748963053a4724b4191310926123424a814f0b2e1ad422785630ad2259ca278fb70f3a14c40ce49638cea258a4efc2a705d20f3c4ead1a3196e25824dac0bf0172125404f931e92f3438404c8af292e719744b4c0492201259e2cb848d092612542278c7b0ad24c7a4b1d4d50cfa1234249844e853b0a740e091d323de15b403243e58bda16541f2829d23a6399c0324961acd63bdc6fb82872a863b62498c9311c5a0a947f84931851e0a3473548e9a1c20a9c1739103008a43f4a2886210c4658943d78fc701720674219908500520a3c41348879fb60a341438e4f2a863dfa34fc69f0d0e282c58c92c3168504b60558887126204b41e587d50d96151c05f884a825b23a409688f9840e)) (q (ReplayFast.packedGroup 6 0x2b7c05786cb091a467c4db8c230cb21fb404f849325361a9c28c82f3290605cc1c993bf2c6e0e8c3e7855f0a7e571418f838284c3009c9e18adf015e1b2c246919f09264a6c35395a30a320bcc61189b7289e58dc56894150a7e1f6484a855d0abe520c90587cf02e60f1c1e08ac71dbe26a20b9c7170e161922057c02718464f0c4db8adf0d6a02bc0b9851904c21a7c1bc80bf092633dc0ce871d017242143ce84630662053c298471d804e4f0c05f848d092600ec021931906621c74572869c8e3b009ca41954116bd0de6013826115be4f0c0b98519015e308c4db885d07a21c74a2785cb0f7e1fb4a5283790656220a42ec0af0d3e082a3f6c519263d1c7619888828d3f098456f8173015e0f92324cfd5050e3de21f2c02727861464365848d07ba124c59283352906592c7e3837687bb0814ab443778866491c198845316bd09860578027278609841b5964b248e0d9456f80bf092612347e3948f079a0f040b985191846568c123912b0f72041c1ef961508221f644b58a4e820f4f0c0ce8433020d098601383e482e7009c0b983cd110605cc1e68adf004e4f0c057964b0e6a1f4c3eb836b248e097c4ef417395be02bc01393c3017e1b043618493092a523c39a94830fa61f5c61189b721e6018c198832b029e513c66c81c906f20f4410581a1035a33dc7e9819d29a6296a05ac33100c502be01393c315be19240578331079a02d428c9615033a270c08340b58c9202bc19883cd004e4f0c56f80b5092a124cb0a819d020f45ac75340b5804e2b7c39a94830fa61924057833106ca0f341e0832f02be4f0c2258291242a424c1898247283a432cb0a89c31b7606741278ea6815f19240af802718464f0c4db8adf015e0f0419581070fa61cd405a8291072a51d41a6809112262ca205ac0b50d8205cc1ee41078c9202bc1e0832b004e4f0c61189b715be1b2c083817386f20ddc8a24107804e02bc1e08adf078e19240af957d28ce51d2057c0272786010c32480af184626dc56f817307a20d9418b8383020e146436580b52b8a568c52796bb29062c7c12f826104aa54247654107804e2b7c3e98725020e1a562368008820f4f0c84e9093020d05ce01393c30086192456f83cd07de5c840b9869487bb33641ee4695804e4f0c00b8043079a0a1456f80270d96568c8b49171196e520a324cadf004e057c44183c700c655f43ec8b8914c6214c9dd4519892a1b2a231cb890fb10f961e68882879f31ac1508c4a87973e1414f8e58878b1c4438588b684cb212c954826504de34e41528d7c876b36341478d82858310c4665903a853b00dc402402d805a262413fc4cf1575092e29481451089057e3ea8546813739ac3c78e708107318461d852d18e1009e17482e7004e12ec0af8083055a0aac14e817d01364384b20849a82fb12ec36b90c110b9026e0af82e904962b1c04d80911505026e1e583cf053a20ec04d82e905ce009c0af824b04fe05f41e282a11da60ce4765429d81060ba4173802702be092c13f8ac701360f3c1e586ab22ce0a72041c2e905ce009c0af824b04fe2b1c04d83cf0796442c0be8083053b3b241318099012227e463c968484ff2b1cb2a827e84971aec0af802701360b9c17483cf0796092c14e84cf09c613841608b3f271a2d22160c3cb079e0ba404d8027097605f4ad182c122560ed2160c15f15510a761e583cf05d20b9c04d802702be092c25d83c5053a0b040be95eb1d924384aa193950bee50744c042c18582267a14ec3cb079e0ba4173809b004e057c14e824a876b3b24870809908a50a76173802702be4e34016424b84fe1b2c0becf1f1dd60f94488824b2a6e3b6a0afc02701360b9c17483c5079e0f2c3ea839f02be1aec25d86cf13160ed42ec89ab134a15f43cf80cb0f661c2c691415f85d20e7c35d851905d20e7c3ea802701360b9c1e283cf0796057c14e817d0e3a37e415580f71d01057e27084db09761b3c34e846302be2d0c59e8b392ada1654250857d0f3e17643b3869f0195057e1f28ec90d96550c0af446389c2133c25d86cf17722cec5df85d908c514661e5802709760f3c367863905d20e7c3ea809b05ce0f1428c8c4120ba0674155910b0e3a25c432484cf09c22cec3f68bbe8c9312ec34a84c70c911c7617382e9079e0a740be96688d2b0ed44d14649876a267a28cc0ed279a07c42e4929688c71a242be876701950ed6367898b076a140c4c843b58d9e262c2ec86890afa1d9c1af8363019626bc4bb89b913fe1654b89812c8583137427089a684ff26845638b4509b6269a10ac215098e13745b0421596ba132c5ad402d93122632013c02d0106009a0dccea7053e37ca041c2e92b46334a013c027005a026c1e783cb0106280404c81b92d0a2584137827e837300b417483cf004e020c500911b0d4e0f1432586cb12e6511404c81b902fa1a54aed41b9879e0ba416d81b90faa0e7c61b834883730f3c17483c50fb22804870821d149e59246428b870339020e174802d0d564a6c0dc86cb09120f3c9ca83cb01363b2410a88bd02fa0f1415680830fb2293c525933b13961a5210ac2e90d960f1415582ad05ce085428c93170ade1f6499d8a4e842b0ab41e78c37076906e6013802d05d20f3c6838df5051a4e5477a4027805a0f3caa1967b004e0ab41ae402787960f3c173809b005a) (q (ReplayFast.packedGroup 6 0x170c2e085b1181e2fe460c8a2b179d272e147828d18312716013963d07a926e6163813518d60a945fd49a3934626d620189ad8cc254d24d1c299047a158c2ac845508a226b44d1898d053630624c6c7372935100e201898d047a158c2ac90ef2d061152201c98d1346550c20149ad850200a24d1c23d17ad26364c689a293571ec460c498d8ab2158c4d684550cae114411e89ab11ce1d144da898d047a15642b189ad08aa195c22889ab11ce1d144da89af0f62209a4dacc1b134226be608828d005126ae16d89aa935b02644d049ab93560a6460d49ab91ce0a644c649a98f62306a4d0c9a3104e26841528c1a9347148c37449a1904e0a944c6cbf90a5a304a364cbcd0ab2158c364423d847a514411e85c10ac616c42ac849f276600fc364d19108a908f636484ff0a0217042d8823d093e26341778027272a00a41468c1c931b1fb411fd395005108f687786c9091a13fc28085630ab2115411e9641080508f688182ef004e08fc1b5964b047908fe682823f1a49255601487ed851a0a0460446c98ac615642289537089d19260ce8a208c772fec152828d053231ac0148c550cba4384a9a82ab17aa3084079952917aa31842b1855918ce115421789c488c7148c4e1819d18ea04a423186ab01420ba494d92d3188d15e62bc828d12a9185e291963b11a655da1fec28d0c750b1e32482c686f3414c4be42c78fda0de436482c705221b2c9e1865d0d9a1a9c1fe8c0b0c2e1cec9e18299051a3f3c23890e12359185e60587d311590ff630b83fc93130a648d643fda78602ac4c4809118160f341fe945293132acc058898c858f1b241bc86cb058e1ca43928c0a8cdb46b41408e288c2f0f1c605427b84f638b21fec383283a4eec54e831b1a3a067498a83fe858f192436487ed06f20b1c1e68c0a858f26241fe91010016511422595350c921b241bc866d0c2e388469e8269058e091c1688395149d0b1e36480910736322c59482c707a5185e1bc86c90c920ff44c491012a6a112ca22866d001e002c14886cb0c2e091c048839b19160f4c163873517420a04594826f1c81185e168839b072a0c4c4d08ba11796095c30b49a18502385a4cbc3c70786302a1fec6c906f20ff44cb499f8c6a1b324cbc3790d924f0a4c4c65d0d920de49e1865d0d920de41fec02707f925de01389108a6f14dc05a46c997ea1b2417486c90d561fb41bc89770e6a1b3432c891092ef0de4a42497198120a4c5ff46c98fda1aac1bc949b0d92194432c89110d561b2432c865129361fb41bc802712c30f24494c7e7053e3e0c7d1878f1f31244670994810f1e52141e688f791ee0a7c14c8f6c91ef38e41498e0691970a6445e870b053e3de245ec29f1ee5203e01380fe8fdb1fb435586cd0cba0de432480fe8fdb1b2c1bc87ed0e7e1cec60547ed8fda1974a9a86cb06f2203c44ec2ed0281203e174880e911b0c54187800f276521769e192e7009a01241ff819c8fdb0de4500479d92520a341438e108e3b59b46ff4379aa8602fc1bc8123213a00ec61a871d170202ba38ec379017e30d409295431ecd0de6aa186cb213a1c7422582910f3a02fc176837929fa02bc7b3479d8d5649bc0a880430cb202d21bcc0bf05da1c7484989b718463d9c057873b03f622341e8813f0c320e5c0f480b518d20de238ec6cb0e3a02fcaa186590d9a1aac176879c8e3b1b2c05f82ed2a861c74021929524de3d9c17683cd16dd1c7636582912a86424c29b80630e3a1b2c05f82ed2a861e767b383cd22ad1c76365844b242a0d9412380bf05da0fdc1489543002e4274355937b290e054432887b92a61192617486ca8a6f018c1b29494858f1f5c36541e583ca0a4c163453399260a4c677453186865422268c32f00c50b1e1638d7288c700a41438c92832f4ecc52340af804e2b7c9e180af04c21f4c231819708964d0c23684950926059c00484d082cf059cb6144d188c6065c1308adf0e76009c9e1844b09061bac2498735233e1f5c10584d08a3309bcb7d44d1804e592c923825f2996296c9238453176e268c262899e88c72b7c13087d3015e19640138c23278626dc3b8876d10da1d643ad8495228a1a54a2789bf07820e0c5d94197804e2b7c13087d3015e308c9e189b7032e0de42318695004e2b7c4db93c3184602bc13087d7032e0de423187d30cb20bcc3b086b50d9a441c2e784d10a324a945644519871e573457582d506ca04445ba44d195be02bc13087d3004e26dc9e18c23032e0de423186590d9a22b484991070a6e14cc29c85cf0ec21ad4048858309a21e7c95287b3071e2394ae68899113a31a2268c02715be098439d919f097e134439a87d3155a2b5455f4463817e1da4a478a3486f319648a19341228a0a420cbc02715be098439d919f0e6a1f5c0578c23278626dc2db85cb032e513c1bc84932d86118c105888288c7196436083eb282a1da41948a351d0623da1bcc0bf2785065e0138adf04c21cec8cf87350fa602bc32c82f3278626dc1bc86cd277e22b423184d1097e027c2e585c90b6e030490a9249012200ec0cb855d0962091c3dc8b3a88c72b7c05782610cb21b349df80272786027c39a87d701824854849803b03aa322c12387b914b50de613087d30d29098656f80af0cb2009c61193c3136e22fc36595a30fda09841bc9095123258da1bcc0272786) (ReplayFast.packedGroup 6 0x196432e8928804308dc1d183d3047e0c4411b83a3047e008448d423f843a198449d402187460f4c010801f0abe1e1c3c28565175e17c493380bf2c962ecc2ef96bd17b6091c23e94cb0b9a1f1416c4237846e007c3c3878107460f4c1f79475171208fc3e543ef87460f4c11b8311a30a08fe15687a0846f0fbc010801f0f0e1e042b2823f2d36177c85083a312760f4c31086572aca08dc8c2896b055a4e742cf4237862208dc2f4423f847e0e641e99185003e008405f878529fe0ab4658859e847f007c01080bf07de1e1c3c083a319d20f4c49d86210cc6195c592859f046f09f4156890f003608fcae087ca80430b9c479401f803e081c9e882c70805007e00f823700421e843308657081202fc2cf4409818e428465b8336880708dc637433787aa0a3c7fa4311802617c405f939d1f8e177c1899085047e2e22010c021046f08dc8444021803e19641639565018e5a6c328865d0cb600849e194832c963f1c24683768043007c32e86510cb20b1cab285df2d3642bc5d78929058e17c47e3848308c62ecc21985cd137e2e2200fc01f003a004410e8221004202f406388bf043a0884a478aee817b0b1c05e8aee8043005c6638020803f53bc00f9088847f51bc987401f84ea007c11f833721fa0c4219bc33726c10f569fc8355a0fa1e3c83a43378f4a290a188d0a10f9a1f1c1e192eb288243b211fc23704ea08fc57742758d8e44943d387c6847f007c2ef823712760f0c309848d0f41007e11b82c7003e2bbc1d188f925e9007e87e801e846f0ab49e5401f847e163485782370f8e49ac3d2876d003e2e2211bc275046d08fe11f8275878624ea11fc6110c2a16d43e386e1046f0ab4163966883b325c414c829f18fd05c635686a519a9015e1ea802707a100c602b80248027148c009819d047a00c40b881252c124e720b8c031008a1b240b88d35046e0c6c4128a8682e300c4022821d02e20a3c01482a701420aac4b1417180623a44877817100261b24291823d21da34546808d2117e631142178195144900c60b880130a4608f487685c10b62127c55881d9047e00c413a83110c16148c5538c668623148c2e085b1093e11d455842758a4608f4876801302e208fc34e403182e2004c29185c10b6208f4876849f156208fc2b181d90a2215642b285670b72146c01884b925f608f429190ed08e908fe29185c10b62127c55881d90e8e11d20ecc275182630642378c1482e3004c291823d21da17042b185b102e21ca4204873f0962550c24c82eb0a462ac44c58bc9016230520b8c1710d9208f40ec95eb19f90766364809917ca148c11e90ed19f2004c2178b9e82e305c4291823d00262a9a0b8c099047a05c4af58bee82e31b2404c89731a6a004c29181711886065451041718d92026469a80130a4608f487685c10b6243bc40b82ef29aa192424c8195026a30ea009c0132a86076454385b102e2004c291823d21da170416384990e7e0c4419b823e862319744ad41d98d92004c04c81711a6a17142b3831108060d5415581eb0a4a18ec61d8bd518b606540ec45258622009c63a4403aa86004a188c21d0b860c44201804502520adc1f1440386220ab41aa4311802608f42b18565062201141aa85252bd6554a1aac17100261974291823d21da17142e1852700520e2c86a8337851a304c2018bf886235184009417192e6004e2918529066e05c419b8523047a43b4009831d13420d54147802901420a9c022821d05562fa44b14013866e1b242e185270a5215942b38311061e004c0228c52802714a42938337061e0c443648523047a43b410e85c50ace26843308012880714b460d4355866e148c11e90ed0a4e0d54413866121a90d56291852902e3012418d8170866f100c67986c91a02148c11e90ed1a2a17042d8864d093e15942b389cb00520a9c1aa8ca5066e30c453c44038c9a100c15389cb0051100e201864d17320a944d444038c9a26344d68402931b19343648d350aca159c1aa85c50b8617042d8898d135626bc19b89e9054a2fe40ca8bce935f0a9460749ab854a30324c6c2a518051936412898d005226ac5cc828f0d9243bc32649ab931a00a487786c90a4608f487689ab1a6a0a3c68a8d01188a34845f9842f032a286a4d5d103065a2f324c6c045043a0a9c050886b05561884a9a89628d931b24a288315104a550c88189590a4608f4876898d104e0674543498d8d920114880862128a20c54412886b051e00a2412c5c50b862fc2364c6c90a4614a44c68c491049263629385230ee52096364944508051b2619083150646100c41286c90051209632e9101001a17142e1946905520e1a364c5c50a4608f487685c304e60e2c291828d18262fe44128c1a8807148c11e90ed134108f687086c908060c6c19383210ac615644d18455013208f415286c908060c84193831b131a268e32b822e931b1b242018321064e193211ec6c908060c9c11e89ab18351fb63f68c19053630223f6c299054a339211ec23d0ac615648778455089e049c05f44038806198487e85590ac626d42288455134608f44d78c090fda0a94014898d19c926be20189b50ab2158c22884550cc208f43a289b905de04d45fd82a5135e31aa4dcc5590ac626d422884550e8a171436484030646159c859831d047a170c16389b9138a0f0c1c394530b8a)))) (q (q (ReplayFast.packedGroup 6 0x124386832327ae1acc4238ab112720e2c159872d051a2f1a1c5c1f1050e2bbc87086b307160ba442390cf09360bac20d8ba7155e261a1c5c6b303e20a1c577822d0b821c3418a821d09ce0ba49f885950c1a16cc2da80fd0d921bc41c546c987761b22359c1f1050e2bbca9a90e10e86114c24d82eb05d220d2232c2e9150d106e0f8828715de08b42e0870d062a0c8c10e82e908360ad407683831c4e2d9423285c70dd60b92232c1210d660bc220dd28f096e171c232856f08361d7c0a8459f9eaa0a847df4287850e0bac27387470f4a1b9439890fd03e20ba4a4780bf1f8e592c38e859f10d60bc4b1383b902fe2924090804709d9167e7e380bf0c6211841898c5f0142111c96981650b3d1c7692d8c908dcb0a1c33dc2e90fb9191601d804708a612c625889828b3f4cbc268438b98be0bc43e34287a1fa07c4273819105d61c0c3d082ad05560a9c05080bf088e067c2368047040e1d141438f9f20f63f1482d906b29ba372a148c2871f3e372c83d8ea31f8a416c83580fb085a12941269688850f0a847c68f951d1a01e46c04207840e0a846e58ea31f8a41d4322905a84c7121c0239250840f3e647c68f5d1b0252ec7cf41f189ce0bac174873d0e520a4487e820703e20084a478ae3053907c62738291040e43f4174826306da043439f87290e721cf41758703017e11b4249964b07160a740bf81f1050e06c483c41f182fe0ac4157883d048e19ec0f981f10b8a492a14ec20f12410a1e14e81ab050e3b821c5c73f0e521cf417582e905520aac15380a1226a4c740cf965d041e238c7948b5510550a76a3582871a163e847c68f950a2a0a72143c28718710b0614f8dfe85231cf414882e904c60db439f87290e72139c1758a8726f20b041c5947d05520aac153965d263a083c4718eef1dc23d04794824f10550e2e236819121c244044b9898f06460c541c5917b2ca2078c858438b841e3acc798815b1e950b0636686ab0d4e51f418a838b039e083c38e429184c61cfc39e84e705d60ba406393f10d9a0a4422d86ab150e03f4446947c84c717042cf873f0e72098c36686ab0af2221c87095350f6e114c160873d0e7e0bac4c290470202395a131c73d0b82139c2cf8e57053e0a3437282631fbd167e39c873d21fa1f2ca4c42078e7e1cf40638595040d139e174828906e21f1487e84e70b3e1f2c39e94988f9743f439f873d0e060aac15386ab0d9a124c81f90471d3e3eec82593ed1f051f162cf873f0e521cf427382eb05d21f1415586ab0d9a4c748238e57209e3a7c07b95268f8b15e4870953508a625bc3dbcd41051a364a2cfc4e70e061c3415582a70b3e212c87095350dcf1edc7288fb91d3a41246d9903d01e61b9a3dbc2a51a82386472794bb1c951e9e82682a51cad167e38682ab05520ab427382eb05d243f42cf874727a5167e38690fd01421d242cf87a5818e02fa2cfc59f0fba1edc54785732ba60482273c7430e721cb43a2870d0556139c87e93d289cf212c870953509ce0a94826470d92a243f411f422585420894153870d04ce093c6c6422585420a1c112825104ce366a2b2c0c70ac91e16355947c8f030aa415587b68dcb24b442546e184f22a1a364cb651c4d169687084510b490f2e1e582a50542382221dc20f08751936109843a8c931ea41c087dd0f4119063ee891a8c774b4c05a45e98892583a131c0c705561cfc17582e903be098c006820f2ca251a2075c0eb1339170617485b994a20d7c53b459f842220ea2b2c2eb017d14862f285208ac70cac031452592de36d2290c09512de001a28dc77b105114567cc8f5d04b63602258d60b09be540a23ad10b2d5510de107933087ef133452b43b584a20fdc133824f07690fde1fb885504b614821fbcf591f2e096c6be423f847e0a941478e24862320dc44b882f10b610bc99c86bd0c8108fe7ee828d1ca108de3f48a86840f185409480be8043028415487cb2146574a00fc237040e0c4437083f7003e08fc3728959033a081c1e483bd11120c443998237262a3cbc01082ad0dfe14549d2941d11ea514c5c543f785ce081a188c01f040e0f241de8436840f007c11f86e512b208dc98a8f2f00422e6c11f8237004243f431080bf040e0fdc188423f846e008411f893f0a9508fe010801f077a0f24444823f08070ab4577423f8806007a11bc021047e08dc87e83ef003e08fc11b90fd080700841e492672ce90cfe103833e87df4284063869d196e19da11fd0a10bbe008400f823f0a9638bc37290ed093e4bac5de933304eb0c54433423f8bbe008400f83bd0792222430882ad0abe2bbc3e490e125d508de11b85050bbe008400f823f0792499c82096752d36428404a8f2f140e225211fc237004209d411f431190d60eda13ac5052c821e8a11fc2370a0a188485080c72d36008466a886b230a0afc957821927b6456211bc5df0042007cb5e86130ab2157c1e483bf215e1f242e584ed2232198c9458cd48043007c163969b018e177c11b957d047e081c1e483bf0042561432d865d2aca0dbc13a96bd0abe42bc3e485c709323f1c1898433065d09d6163848d290908fe16380c70bbe1844309855f091a09d432e83a30f9a2b9c1eb4237858e031c00f865900425104b1b4021877e22fc8928b4c803f007c3c28021058e031c85091710abe25941d188bf1276) (q (ReplayFast.packedGroup 6 0x73417580970422071c229823685670bac05f80f6846f0bac174896e804307ac17481cd05d6025c10880f702b600cc37887e9004259d439c873f0d86196c41081c708a6281a04bc1eb039a0ba411b8033119a0ee404b85cb2e1508de174823704cb073c543423785d207348c341eb839a03dc17582e90e8e1cf43a181eb00d6084cb3a8447008e114c4b741eb8e7a073407b82eb05d2592c10992471ab20a846b341cd8aca03da03ac7ff142201d44b641cb8542372a0c4c371051215e207bc2eb05d203dc39887470e7a104c05282a905560624326843b02fe07cca0b932d2d29062607b873d08261d1c05282eb05d20d7a0aec2e9046d03de48d873f0e720bac174947d05560a9c0ae818901ee39b470a824f1c3d03de14f8e8d01ee260a0c4cf95053e39a20aec2e914a1050e24d843b0bc616449eb950a808300cc1748af6806700cc0a1804103f205742db8ad30e8e55a2075c2e906e101061758143008243840ad865700ba198432e80c7017e0ba438180eb06e2055c15382b282af0dc414486e681d7050c020815b0cae198432e80c705d602fc17482ab06e20aca02ec03f012a02342848593039501060a1815b05d60ba4020873d0e7e196407580950b2636dc9e7837100ba2fdc05a40eb82b6010432d873f0e72050c17580c705d21692020c143018e0bac05f815b05d22bbc15380410e8a1a4c0528371012a1e3407540418286031c1758033017e2bbc15582a902b6189c3108157012a51cc284859304fa290496080412329055e0a180c705d600cc05f8aef05520aac0ad862105d2055c006827d258215842b881cd03120dc413241cd818e0bac05f87471235062605f80a508ae03aa0abc03305520aac84b82a7055a056c31382e903d62a1a0a1c2e90fba050c0ab803305d60ba40e6414382ae050c01983390ace17cc0ad861f0ac215cc03281890c4e0bac174870312361e8492380a1055624540238043040e194c1b880b4867315c42b0815702b60bac174873f1b6e02541b882890a49073610981cc83d7073c1d680e50db22c2a0abc0330286056c17582e9150e59441d681cf05560e0c1c487dd28fa055c324414385d20bac0ad8143006505760bf81eb056a49820a1c65d028605748bd8a8682bb1f741b8828902b9050e10987dd0cba16e40a1815d8f4e59049fc414382fe189c1b68229126e288c543403382b60bac17481430066057432e87dd041e3d1c7948c6f054a2d9413b939d1bfd0b06b2083828383083cb3481c1055613942f28b8e82bb057401982eb05d210ec0ae803305d60ba439e820f058232820aec15d050f139c0ad415d8066056c17582e90e060574329865f0fba1e8415582a70142067c103415d80660bac17496270066056c17582e90142083c05c80470cca1d0c416403385d6031c05f8033050e05742e0857882bb00cc143815d0286056c17582e9055a0aac153800106721cf439c865912510ce642580a50796144c19c82a501ee549c45b433986720a8445b88db094a20aa19cce011c220ce44044033850e05740ad90e10cba198432b856505660aac1c580331caa1ec47284033854a40f48248e9d0066410a1c5c2e905d6056c30f80c702ba0a1c87080130cba198432b86230f16159415985ed0c4e0a24031859504522a1c13b8b17109e00944758834856718fc11f428782b60a1c32b814305d60ba41b68371062a1e9415991d7150d0a1e0ae82eb05d20a1c39e87a5082602941afc00107150a1e17587a5050e1ce448d428782b6057417482eb0f4a0d7c32d80c706e20a1cb08435f88061d220aec2eb05d2031c3a380bf0e7e106a0a1c2a9028605741af815b05d619ec2d886610c8119ee32b86418f4a2bba2d8c2eb0b621e9431fc9310f1e18fc152828d198118fe04d828f1c6516c617587a5047d0d7e17482eb0552050c1af815d82b61cf432e85c12931050e174837102b6050c0ae84e785d6055e36180be8287057417482b7055e0aa41c7815b0c7e0bac27390e1220643bca288959062a1e940c887030fba1d242d88c6f194622140ab8ec520b241d40a1903482af1a340ab828f1fd23674a5d8fa682af41ec7e281571b9516c659b91b31665139e0ae82a905d60ba43d087a50fb90576154815b02ba1ce432b8aee82bb018c17483bb0552056c175815d0cba0c5407e82b306bf1f741078c6e856743840ad865d05d60ba4063841b0e8e55a4143c1b10b490576154841328f9056e0ad87470e660ba411b815d2202056c3a384bb050e07c427382eb05d2106c52882b302ca2a8c54f8a772b221dfc1af954e8837031c159ca9915fe260a0aec15b0e8e05720adc15b05660ab42328163844209e4648415b85d20bac0f882870566056c3a181630002106ca9a80c721c216962298834883702941c5c0c72d29058e33d815b82b643840aec1f1050e246a0adc2b3055207c414384e705d60ba424d815b0b2a18340ae891b045a54d454391d7062a4c642d2415d89ce165430685b50b6258442f682b3055207c41568749054e0aac17481a9034240cc643806302c605744598a8682b70acc154822113e20a1c0f882e902b625a4320415b83e20a1c48d82e909ce07c4143815b045a0c8c2dc87a682b70644423838b1bce39840ad8e7687170a9482d8ec702b641f2159c28703e2139c57790e1045a54d4880849b0b82) (ReplayFast.packedGroup 6 0x28430c85e10086224caf08b8925160ebca2c4217880a3ed2108c659226a0bcc648420783a6152a0f8c2c5027d074e01982ee839b1a9c3d741c7a2764a820e0c21d044233520dec48d0d95069605f8801228a19920c4c5730abe067c96981be80f30ebc35b86fd118256bc36886f10dee01e49c1939907d655f41c18cb519020afc0c48323245e2a8451e8a9b14ee1aec2cd894b13060d8410189ec8313204c1d786b700f24e0c640860b0c1256bc37e86f727320fac1c182ad11821bc48eb852712d62bd43b0957d27d61ea488e854b0242080c091843306520d6c0c483e7008e4cac98686e90d02062e2ec8c6c8313056c24b815d95422a642608a9a8243152c1c694d7017d01e6ad786f11182204c1d786b70dfa1ea42f88c810c06182430581210316272403c86cb0c962f7c179865b0daa11b40ae83e32c9600ec0218453137e0cbc0de8421034a0be492590bf2a46326c670840517c1057688e93c303b2384c15f82c502ba23ac4598bf723ee06c40de415da9021b746c289a480f356bc37881211392062c4098c810c16182430183af0d6e23043d4911d0dfa01e411495cb0cc6198445983e30fde005424d815d109e273495a8cfe80f327241c6818902b6152ca07804700860afc16280bf007611b424b82190eca070403c87b9038e2cd203ccbc105160dc40c88078838f19dc3888636838307045614079991e5b1c15080791d1107064c584cf1571062e09095af0de20bba0c4c3890b921adc57780bf23560f8a090c8131902182cad782030242198432c86530cbe062c1568129123a06220c5c15b0a96335433b8123057e361410c84530862294a0c2c29314b1048664082031026182c30183af2b5e1bdc37887a9030a0ab4094891d071204842e480cc830b320410188130c16182430183af2b5e1bc43d4911d02ba50340c581bd2b96198c3258185092e048c2e48af507122f9c18a82bf0512251c6168b34837b0cc426a832e831705b4021803d04524d7c9e1415d875e1adc3d4911d0be21b2c0ae8be705f2074c432802504520cbc021854a82bb44741b8828922a248549248433242222ca0adc21705360a4c7c84157917a38fa0a1c799175a13845ce40f7a1461f2435282f081d71dfc1b087670a062bb4237851a819f00cc1f4405d931219b2020c03f269500ce0208033004219740f886cd0d560572020c033004219740f89543288a1cfc87082e902ba2a1c154876505f22fb2019c02105d603dcb20846500ba03dc15582ad0042438410e82eb05d25944067815b00660104330865726f256bc3a3855f0ae615bc3bc849b028612dc227968700c608a40e0835b153e1794ac8954e819f03dc02e82a72e1e018a02ec0f7054e0aac15482eb05d2033c02e846523d2082403182f91a76475c30887470c1d017601082eb01ee033c063955b00ba0a9c15590e105d21c0c0ad865702ad033e07b802105d60ba4075818b0422033cb208bc4819f03ac17582e901ee062c10882a705560aa4156802121c21d1c3a181bd038e114cb20896f0fca35a46ad8d671a96033c69b41c7a1c200fc5e68095011a0be420c8d3b089d06f615582ad21c2437c25a9641093606f4a9a94730c4209f20dec4530a4103ae17582e901d608440de83710512278a0dec0f700420bacb2040eb8042056c32b8621006603dc15382ab055a438417582e90e0603ac547828910d609f4a3986e68317062c3c040f781ee1bc401982b705d2018c8ae8a8680bb4384a9b805c80eb1ffc03a89d300de28a20aec2e9037903de07b82e902ba00cc0deca87123a018a07bc2e900c603dc5438021043a0bac174891d02b600cc11483af2b5e1ea4b21838307c6157c2b9820f06360c540de812081ef0ba43e880f70065060e0738b9082430a241b8823e81ef2474543409791860a3c1508f688043018c0e3873d0e8e025c01081cd01ee0bac17482b30242060c1038237043e0abc120962724ba05642db85c929ad08de17580f70042048410381c70e7a1cc404b81cd05d20b641d99626840f0d9c15882b5013a59fc25092d31419048604b81c70e6203dc175815b0c3e048402382070ff208dc16c42078066025c0e3873d039a0bac17482068243056c30f80f705d6048411bd64b048d04860908097038e1cf40198731039a0bac17482d9040f0ee4b134121838e1cf43a18747056613b401980970b121cc40e680f705d60ba415a809d024215bc3bb86450171071e07b82eb017e0084103806306ce071c04b81cd01ee0bac17484950926059c4df86391f8e4b4c14e804301ca027c92e4207838e0a1c07b41eb8652018a0e3c7a1012f00840c880f705d60ab415582a70142071c0f580970e861d140d9829080d3321c03486732bed025e0e380f701420aac1568021039a0bac17492d3012e056c019862110d62a3c21b95ae812f03dc05082eb0172011c0f581c7054e0aac381820701ee02840e6809683d7071c15382ab0042073407b82eb05d21cf439c91352ca202fc1078236838f071c07b409785d21f74ac68d8b2ba500860e682eb05d207ac04b8211105a0bac07b80bf01ee00840e382a70e7207ac17481cd05d6025c108823788da124c7988f411ada101477741c781422fa2010c72900420ba40e682eb012e084407b82db038e4e14b3f82d9074e21ba0e3c0f70566124c39f873905d2))) (q (ReplayFast.packedGroup 6 0x5a60a38223057a309c2508169210107be0838185058e020c8b48027037f489c4884107830a0b1c04185e10a4606ec0138107015e07bc8b281bf0ab60f4414b83750eba58ea0f7c49301fd06fe2f08545028e0c5c89d80fe820f0b1c2f08107034a0e840f781ed11c215842009164820f0b1c2f08223278658540218b80810706ec0c28027037e085404183d1132a02bc879839d056e345c18196da8107061416382150926120c24a81bf033a06ec0138107015e44d41c081a50bfe0d642e684330105041e1e08185058e08542498483092a06fc0dd802727e6041c0d29135070224ba10ac80f037f06ec0bc8185058e009c1e383cd05e21aac10a830506620a1402581bf12210c36526836113c90c1601388f710a6345a10ac1a5058e12542418493091a44d405083810ad63a1417b820b016e048c1428331060a56ac8a291e30ad226cc228821505650c1611183050aaa314a17bc2c7034a44d41c0856b0142120c24a85f303f617341ac92d30ace149c19881f323f20c3a178c3cd037605e40c282c7004e02bc9e181fb092a120c7e384330662214c94f42b7872e0e74186429787a20dd41cd830c8377061416380270376125424793c30d5606fc013897701fd06fe2c091668377061414b802703764f0c0ec953d037e11243e98b8907465aec4888b70837f061416382970376009ca9e81d9108a33dc0ce80270ece384a0ddc185052e0b1c24182b7226a02841c08e85037e45142b681ba837f159c0ddc017033e4b4c0dd83cd037d0ade163848d09260a5c01389b7015e308c4a98b8522aa33648a24297802e009c2db85c90296069405793c303ee31ec1b4836b253d06962e585bf0b8a16dc0d24179830a0b1c01385ed003e177c0bc83dd091a4f0c0ec8449195e06961bf963a82f3057c00f87d7030a0b1c01382b702f226ec14b836f012a0d0c6154179856e057c3eb8185034a0f9401383d1132a05e20d2c2b7030a1f5c16385df003e07fc30586090d3e50843558449033a05bc3638fad06fe0692177c0a1254d06963eb86ab0d8e196c8b382c70bbe0e7c0af85ed004e292c94982df057e239c0d294811196327215bc1850fae568cabe82c70bbe007c2f68027056e0cc4b9082ef03fe182c304869f0d561b1c8b386d50cb651bc142946d086651a48fb81d909320be4229845f0f1656c2177c2b72e420cc40c287d72afa0b1c01383d12b0258b4a3781db0d3d0ade1e68365101e06143eb957d058e177c0af801f0bda12347e3860f062615642b0918b0bd21a7a151c2b729150616151818485d71ea4ae942d9a1be20cc43542b7854229620c2c02719aa0adc1ba83d106fe0e042a580a1117226641118185028e010c9698619004a005c091811108da5adc14285e122ca157c47482bf267600220c2c027117226642a582d90b6620042a2819d06620acc01386bb2d8e1d9c0c242d9866202d401383d1117226642e6860310a61f6401383d10c060acc16c82e98566279c53083610d762e5a16cccd50a96028445c8999002e062405f87cf14da1bfc016815a856f009c66a854b0142266486f886b2ba618c4186839b07a2024415b83311066180c53742b7814249b4111814700864b4c83f8c27120d05f63109366825b1cbc9af40eb8976126c0be40c39b621fec6ba408f854e23ea03dce1d1cbe351c015c02f00f5006600c801f1522024453a83a30056234c3e9935d00660674b7883d28057006400f8a91005626042c1809114ea2a4c27182f7114a22648cd8a4e8057006400f8a91012229d43be801713d617540158d311526512c527402b91a6562a00fc7d5003d006654a808f152202442c18019025a2a2c01589812dde1364a1a88a3223e030c581819d2016298a061ca91130213642e9809114ea27ac9a78a4e805700640968a8b011e2a4454a809114ea005c4f580eb13c206740158a3a8033023c5488a95012229d43bf8a930032260400b89eb100634c415b80c3151a1b6c26585a10b3a2a243b09169033a1744b588a4e856f2a4c0488a750efe2a2c62785d30b5a362200cca93011e2a440488a752dde006416c412d811e2a4454a809114ea46f451d846d0012260448f82eb0baa0adc031876105d1030e0fd83a126f9023e06180c71526177c2a385ed152a04b41778523011e2a24a0a916907ea13f44548b992ad607fc130957d039a58ea047c77b13020b842c3871f0d0e138454692fd011e567c462412d8186031c2a3898115260b8454a90a115121c7c54684eb11ba0bc2061c547058e2a2ca2980bf01562a4c1af86bd004e39ca047c5dd0b1a1d840478541040a538cab6812c811f1d844c080ab152627ac5318339004e0d7c27591691512023c270807107be030a1afc981058e2a2c05f9478867317742c68bdb2a0e240c09642f181562a4c2a3898105de0b1c54580bf15fe009ca3c42ef833a2a543bd879f0bb21d9c1758a930d7615ec3d98a8911be453496b92db24f62a32175c0c715220244b778063012229d40ce87670bb2247c174c3d926c627aa16cc9eb08b2293a15bc09114ea247c8b48a890cd227ac0b281f717010ad617887ce8567018c53842b185320a6c7394037885602b438882c5057e3afc74b8f771f6200dc12780550cd6570c11d429d8a32325a148c32914e108fe38a870f047d0a1e48a8a2c847f0a4c7cd423782de) (q (ReplayFast.packedGroup 6 0x44d44ca86ab2a860f440bc8185037e0cbc5b8836505e64a6c10887d70e6a097ca9893ff27fa45f48c68b11057a596a0dfc0630d8d05e601380f500de01d4aa182c7091a17fc110804301424b4c083813f184e0514294914508da05d6175800880eb041c03780f501420884013829502f201145eb939d002e01d44d8817502be0f44b0b81bb0d5e1ac40df8433028a29b452a41bf8bc205841bd946482bf02849ce801702be2f5c190816f227a08dc2f08bbd15561f620bac06f01ea009c14a8bd7008a05d487e90e104563cbc958819d05362e320bac06f004e0a540ba80f48377076cb0b9083052905e614d8c6a820f009c07a806f02f20a544ca83d1037606bc89a81070cb20c949a096e0820f01bc01d80f5014202e40138179052a26541e881bb035e44d4163846d037e041ca3681dd8dde0022083c02702f20a5416381bb01ea01bc4ca83d1035e06fc01d80a10172057c4af814f06b6123489a8495092601ac110916908224594ae4855f05ae34640839129039a27e456385d52465073614989451dad06fe0b7916909f506ee01380f500de05e414a802d2c0a06ec268832f101906ee07a806f04421aac16382110d29061632c927d033a0a4c753417981ea01bc013954302ea0f0487e8bcd062a1884331886b15ea475c5eb895d092d05d605083d12a7e585a07ac027076e01bcaa1915680df009c037804180820a641468ef080df009c0bc8169009e03fc32e82c70d6a2ef403793950fa61cec0ba91d70bc20e3c0ed819d014e03d42d3899082eb05d424c406f804e05a403780fe82f3009c0b480ff02f2009c07f81690cba0b1c603895511064404a9a800d001e33340a0813722361224883885d06460f440f48ae082f34e5432e873b2a6a22720bac04d220105a60b48f0b053237e20b4c2a517b9052e45a8425008a4e7405f80a3032d051e98a88a921d9041e39a8725083e28d203ac86300b1013e01b9543005901066f682811bdd00de01690e1005a0b1c027808306360c5401b846d0cba088c013819d07fe186c35581a5272a01d40a887d30fae1cec3928169020e051c17f837510220bbc02082bd001217640a541698d560be41cd824318ed051e013802d009e0c6c1638037010606741ff8075020e0dd4027802d004e0c6c1638037010606741ff8075020e0bfc111865d0d5605449ca873b0b661bac2e787d30e4a1f5c0d2861b062a11b40a38041057a00240a5c14b17b20a1c8fb894714b629344f2876726c5052e077800b03bd010616b824523ee010455e86dd27622614a8f8bd9258225ec4b681752489051e013819d04ee0ffa083c313003651a2041c5e1128101d6016804f060201bea34800d28c1013ea22802c806f2e643ad831d0ee622d4499402d804e020c01693c30a961aac0d282c705e61964027929b07d611b43e987350fae1cec7ab934302d217840b3831f05de14fc0ed855d0abe15841e8867f057a07cc004820a805b020c3ad8027005a00dc02783d10d06265405783a5072e58b40e68358809f0c64a134037804e0a54016c027079a00b416380bf0d423354091815b014208640608047006e01d433b403781060f1c0169215017e00dc0888653220a4b4417c8018806f00b401382c719aa02840608047017e044435083c701061d6c083865301aa32b434b402d878e020c3ad802708da013c66a8999117202840a5838106fe5adc536815b028e01bc01b865301aa058c1f583930ce619d43bb82d70222592c07781ff005900de013815b19aa02841e68677020e4b4c0cf821908a610c414e854f1682323c3218036820f009c33b815b079a048c10c807588a610c414e8a5280df009c0278cd50106266445c814b07020dfc53696b708da0f343e987d700de0afc37981070e56002433b815b19aa02840cf821908a6584a037c7d70fa6009c0278cd50446020c3ad89991172052c1c0837f028e29b4b5b83c70ec21d343408653219a210c88283eb0bc20c7c33a81670a7e0b5c2bb81dd0222086403a877b0f2223648b19557030a25d40378a26828f11840a3414b804e013c66a80a1117226641e680830eb6437c43588af2ba6188431481470b6e052c0ea830b03c607ec9ec81ff012204840cf821902f21d0427f8677053a0616acc897a82f3009c10c83cd0d2e19dc14e8b28828f18842e685e10ed9013e04180270cb21254249848d009e44d44db8c23028e451498f89530fa64f120a3d135015e009c17983c703c60b52027c04f034a073c057404f891a124c24a80830cb20f341e38223004e573494d83eb0e6a1f5c0278f5726863a4c0b3844d063e0be40499415015e43cc8cf948303f64abc28c897b07ee283a083cbfd1225024e89a83812289020e0c282c7004e020c29185e1020e0f1c04985f303f6051c9e184932c2a010ca279165267a172c94e4147820e024c1e683c7030a0b1c04191690bc2088c01381a505ee05a42a29165028e15840f980a7057a03a42508411037e0c3a049c083030a02bc0498169834a1aac16385e10a46009c249847f090a54f42e683810eba185c0664093830a02bc3558107058e020c2f0802722ca156c04983810eba185c89a91671221024e0418185058e17848b2855b0a8a02bc0d281bb02f2041c10583cd078e45a42918027195e4514b1d81ef02d204ecb7091f70126016c16b91291221) (ReplayFast.packedGroup 6 0x26c028942d0fae031c066814681370144a1685dd013602f4066814b00a2026c2ee942d017a246c066c051040a007c2a38fc7038e02fa05ec1ff003e151c013860b078e0332028c09b045a007c2a38205013605bc05e812107921dc405a81b9017e42849578051054e24ac5254051803e151c102809b03fe06740b780bd02420f243b880b5037202fc85092af2c961e8489281bd138649344828d571272532c3b38ea500a241ba0dcc91b02971e143634147858e246a090c771033a04843b382a2824302f404d82c7018e43d47b340bd840a05bc0ce81ff0136007c2a380270c161f5c30183c70ee202f4066c0af005a076c87a8120817b08c49b3814b272a217204dc01f0a8e02f4a16865d0cc2026c01380050c16180c102819d02de052a04dc0bd21d6007c2fa80ab033602f4330865d0cae50b42a380cd028e02fc04d95b721a20ab423a4147803e17d4055819b017a198432e8657116a50b4310861f24821c04adb90d0819b007c2fa80ab033602f4330865d0cae22d4a1686210c3e151c0ce80cd028e02fa066c0bd285a067400f85f50156066c330865d0cae22d4310861f0a8e10941e480cd028f4904380876721a103361bc87e6817b06e432c82c72aca13cc30f8623028e194432d824104c2070c00f86210a8e033405e82231f8e0c3a066c1b9058e1964279861f0c46051c328865b2aca0904b4d80cc8387070c130c4f30c3e188c0dc8147058e177c32c86510cb655941208613037a5a6c49480cd819a0dba0e1c1b9058e1964279861f0c46051c328865b2aca09040e181bd12c224420e1c1b90cb20b1cab284f30c3e188c0a386510cb609040ff90a10bbe188400f85470bda18342ac855d04c20f0c1e4827b07061ebc0e1892884f70b6c16385df003e17d40cd854705560bbc0ed90c309320a9c0cf8b5f29260d22130c1b9058e1964279861f0c46051c328865b2aca0984120c5df003e17d40cd854709e6009c00286090c1600b41e381ff040a02bc0ce816f05de076c24c8fc7033e5ab412041b9803e151c0dc8027000a182c0168603078e335411bc1db024106e613d8621003e151c48d87a1017e21cc2ef81b9003e151c48d80bf2142592c30f827b0caa490421087a11f8e194c592819d2886311cb4d85df0c4617b40ff8237061e063c5de84970c0e1e2c2ba4283a9be24aa13dc01f0a8e09ec102828312363f1c05f913b25421dc2141c6651236007c2a38047088e1e8213dc01f0a8e09ec332891b017e1244243861284f751043b841b9800a4e9434e40cd819a188c30f84f30cb2051c16386510cb6177cab2969b017a09ec1e4861309e6187c3118147037a0f2432d865902de06e40ce427b858e0986b4d801f0a8e42842fa819b02de0674120cb5f06a60b844be4237819a007c2a382370792152c1f780be846f033405e82050c46007c2a385dd0b1a438c61492d3123503361cd801f0a8e009c00286090c161f5c0168603079a5c9405e826103b61b5409040bd8ee20e6c02b820502de02d405e83d3046e157c2b08593194e0f8205ec241017a003c005801f0bea1dc41cd8057040a05bc05a819b0c4206740ff854704c2009c305802d0c06076c525812105be459c32d80cd06ee0d4a11bc241017a1dc41cd8057040a05bc05a8621046e007c2a38047017e42844b2869d0cc909063b8839b00ae08140b780b50c46188400f8547001a0a0c1e982410ac215cc142827b017e42844b2869d08110a16153827725650a0e00d801503fe007c2a38261004e182c301827720fe437c066812084830e6c02b8771040a05bc05a8621003e151c1e9824104f602fc85083e084f7088c577424180360a9c13b94c8817b18842798555003e151c1cd805701720674102816f09e61dc405e802d046f246c111c2050ee205bc05a8215a2ce24a205ec01f0a8e0e6c05c93c7069e0904012814d0b6e14f4b6f827d004e02f4577860d090a51ec49c41ef85620a0a0f4d015053239820f1c967054a0a3c7154147946a0b1a06dcaa314ee0e4451e40d38442036a068d0df12f1000e068800301a5026e6aa8147173500d60139151006a1afc04d82991201076e57a90de837f0a646a341bb85360a9469f4175851e3f3a0afc17502bd06161408d9a82fb276c14d828f0e223f3a0bcca810536245a0afc15f205505d614d82811ff1057e1478fd681eb3f3c1468e3e80eb0ff413d406f872e0e0a01ac7d300110016013806f01ea08840508075006a010c0bc83d101824b4c236801702be013c2499135091a550c77f8f051d9e00e4327817508da3c0c0219459064a44742198c270a5645a409f83f32b922164771910f10320cec002415f804e05e41e8803501ea01bc0af829482f3009c03a80f500de02840ed8295006a06ec19381079e1e1ec4785403580de03d40508027006a041c0ed961702fa0a52083c035004e03d40379451052a1aac01a802700de01d4a28802d00c603d414a886b23ae4a6c16384931e0a3aac78796152bb900d601a806f01ea009c03a8eab02f2041c8708f0482f300d403780f517ae4ac487e4107833a14b47878323265e44541e84035804e01d4755806f01ea0284110802d052a3b3c19782c709261234355803505e64a6c108846d1e0a3c1c78687351e122014004819f04bd01d603780f501420884013810700ea0b1c0278493092a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc2878ad100021d4422986d116562cb459884bd165d01de01c9485016e3d9c61a94f5017e070c16381950256045403b41958ea2065437994be80ef521405b8f67186a02840608047017e070c09f872700ee3c420e1cf67016e1aac0e140399ece1aac05b80390387194436640399ece0afca428751007249942868262807302dca428f67057e1d440a582bd0e061ad403b901519663df481781c31b56193c01c87fb0cce10bca0141c39ece0afca4280a119e202dc38186b5202a32cc6778f7d205e193c22086671b56099c217868f292e1864760407785263e346c08f991f4201dc746414b824e471a05bc14b016e018a0a5d4851ece44d424a848d0906124c36186c100c60024a42803b1ece088467880c70a660dec05081a50dea14f402d819f14a2052c62c41a58dda453c33c971e8127069404940b7a90a3d9c89a800914a252147b391350012123424986c30d82031c8dc94f5057a19e44e882bb2582070c05b820f2a99070e7b39485014202e409f814b9ece0884a4280a10222048c520820d162e213c0a594f514a1052e15f8679210d0026163846d26f200249b9836b1ece0b1c3609485048a088424a848d09061b0c063844d284a1bd48a786791d0653d40a54195aaba407a0a5c97b13ca296c8d08a5280fb014c15381c280a700bc1e4805319ce2972029c053054a39b46a4825b1c3d014e6e5907504b63f12017c7a7005e23f4152814b1b9500be0ca823b054a372c82d90751f8a0d54017842f00a6515c5cc807d063a3b1c3f982f5206d08ee7308e731cda352470f8647085e00bc029866b0fe906560ca82a51cc239b46a48e1f00a60c446ff863d0786396a0cacdcb06aa06545cc8ec68463407c1408fee83bb43bc1169150839b0b943ee416d8b224ea20a7cc9104f9048601f95090c3e4402067cbf5018e4e5202ac66b00aa0cec1be823a80970e0c9ca9485009600dc1c1939506561aac8b395a30d9643d457a848d019e0e0c05080430172123401b832b0d6e0bac65a90a30e321bbc88e82bf2a3a51b42148230819f0e4c3848701058a12cc97b855d019e1834a8e40cf839a3c42025c04b07a60c841b582c708da51bca36948500860774969404b806e08b44b9832a806f19645cc80cf0bf24f0ca9e81d90d564a6c3668287053a04840a78bbd006e0dec3b8832507a60f447ab876d0e761cd439282970392297c3ab8a190096092c40f913302da10fc872414f863e271a01bcb99019e0a1c0909485006e00141e391d682430a741438b99019e4f0c35586590d9a4a6c06381d92a7a17e43b0814f2dbe029c0908489033a3ef4a378325002e23dca428735000a52040d4889f0a321b744d3429d9732033c9e186ab2536196436682870a7614e4a4282978e7600dc5de8498850f2e6406793c30d564a6ca4287250cb21b340638287150d048635586592c7604847ab82e4850f058c3ee415782ae0a4c14c8e0a850b083c07f4245a22a0f5a0c6c0a1013e26dc6119144819f033c5cc8659031a1b2c94d9125037a26dc6118493092a1a9c4a9944f210a09147b3827b044509160a28b99067e52c489d8433064a2374b6a90f30fb65714a888288819f06345cc8f67173206344db8c23050a033c12242858cb218c435386c1197e14e43b64245831a1cd45cc824509e6523c192827b0421091632c86cd092a2e640c68c23136e05443ac944f048a09ee05781fb000909160c68b990cb21b342418c23092a26dc0a887590b9a513c8428757018e1f7464093e52b89084610f89131285033e2258495092618ac31487251732063461189b70cb248fc9a1816702c20c948798245013a084406782d5072a0a22122c62f00864b4c12283508423027484282d50f7e1eba0c6c65904421aac06686cd091a120c24a818d04220284969818d018e1a543ee418d844221ac050804317324b4c13d89930eae0a140218b990ee2113419286f526e614f40c68c8914a10a163b4806284f7088431586ed0cf21db49a18523089a05841bd8c2705ad09863ee8f66846319443dc8ace84471f847b3407f844601fc05f90a122b1088eb4d80be80ff02fc00f85f500d6031c0cd82df0446550c5d186892cc601fa111c01f0bea031c0cd90a10d3a1a2435d907481a308c406881d319a9034601080bf018e3f1c11880a125a602e40cf84d1016a011c111803301a213b40ad963f038e10e414a8213036a58e4162874f0fba1f3c2b784510961071e107829481a30084050819f0066086445c899925a613447e380b5017e031c118848b09fe03442e5837f038e0b641b3896e81a3122c05080d10c9229b2120cf9f052640b2118c2310a96009c48d423180660e345a780bf0482031c11842418086003c43586310a6d08c65a780a1046200cc0078043016a134411183d70546011c4cc88b9017e09041c0837f14da1d3c16292c10ac2150cadb424190a2082a118c63b045b0f34002422386820dd40e3c3130c6209f2010c0210a9506e60dc81c39ff60a9471a41b9851a1be203dc07b1cd505bea39819e8187325c061414b84de41d2018c03b013a00c2015cd3f1c7a39040158e1680b3083402c8212828f189c31a86c5038104e675f82a11d69048613e93c521be04e2066c65921e9026e16d82e12c6a0a8a028c051000a51040ce801f056629cc35d85030b4e0d6c1c7805680a3) (q (ReplayFast.packedGroup 6 0x195c65890f70d3a19c433991010b2615d4005800d001e063c8ee827c80a7438403d96d300ae0814067805f009201f404180ab054e438402940838026015c03d820521c25b4c00f85ed02c200fca9a9473012a187c31086230b2609f4b83878b094501f605590e100f65b4c02b8205019e017c02482a7079205845cc831b28da2fdc4d1805280930674870807d01061094024946f2202188408640838cc24cbc880800d021901f687089591e5e109202fc07b019e4384b698161004e096c02f85c70b92437c0ed95550609017e87080ab00f617b400f805703fe17d40cd80cf004e096c30586090fda01f430185f700be08b48a8820501ce0afcae582c5214a12cc04a85710ade251c20e83570106266a073c0ad266a1a7202fc9cd01ce02b41779647014e017a073d5cb0d5a113c20b870080f702ac0b0805721c200640bc804f03ba4e54075802704b61f648eb8af50f52127c88e807b043a1bfc0b18d2f0452039a075c0ab00ae05e402781dd272a013c00c805721c207bc15883c305560ab48eb8af501d6127c57e82ff2331077600c8997070505e6aa190ef21fa19840ee964102f2009c13941dd8032058402b83bf062a0b020b0c05128a200ba055c0ab0032015c87082f1004e08b412d828f02c2198454e8b992c9243f4880953523ae003417981f7039e4e5c9ff8b110f564be47ab84ab2af615840f982bd23861cd40ee858106150bce0b086612202002c055801905e2096c54e91d72a6a2e64013828f0fa608b402b90e10416059c82a93191eae36ec12389470d361d04572416181560bc4013828f04b608b400c821d05e605842da91d707c6013a0b0c0ab05e208b4013828f05e6096c00c805721c2087417b854527ae45940b0942504161584516428fa8a20a3a17bc19d05e21f4c12d822d004e02ac00c90e105e6440430f86230cba0bdc18b9707084a590499e964b2d990c5e02b81f70cae197400c831b03520e0cb2083a922a2547c6dd82dd063e1fba17bc2f32202195c32e861f033a006402b90e104164e5c17b842522a251b45fb82470623251c18642f78cae1974b20817885e70114024804f06590bc6055805721c20bc4163865d288a550c4b99461009e0bcc11796810792067437d829912790bce00c8f2f26e50bc601987a32c8207ba15bd0e1077e25648eb84250a8a0672086ce2f2c2e0f4a02bc057056e4384b348973021a00640279120821b59a416396d3018e0674b1b8b8680af0014870810d2da6015c4ac8f2f126904361788019056e001408642f1856e006402782f1000a43844ac8f2f05e6475c2a2893485e70ef40b442f1800a4e549f0801880af015c15482f2856f590413c82b702da015a139c3d527f209cc17842b7a8a20ef418a8383003109e6aa183b684e71e3c19b410d9bfe0a941468f47021a3bf2134d6c70e2e41cc82b852d1d85095e413829b11cd03de27790630e2641a2041c083019e1f5c1cf802704f203dc35d8e4281ef009c002860b019e01f43eb839f0e1e1c5438b82731cd60b143378d0f214a1c02041d66f06c225fca3c8a7a80fb0bdc732829919fd013e0b6804f043a006403e81b9010619743d480f680fb00640178315009e0be418e807d021a0a9c0b682572a6e1e9cb7482a506a9095e44a82b70f4e5ba41528fc504ae11ca086d3732729020e017831502da006418e804f00fa043418d941d03720b1c04c82690b9243840e780830932067439f89392b4632c44ef828d11f909a632e82c7283a004c1c4931f0b8e1cfca95416d872a0062027c027009e096c0028311062e09a40fd802f062a4544717831d0636006417c90e12c9a020c2b0858f02da4b0415e830b861659bc1b1830c8617454418685fb0d7e2a940dd426986160c4418b802f004e0c5400c9061009e4544002820b21c2020c45686bf13be0c84721826904d6351ca9b8e6a86430a64809847105ea04c4659831f84de0c0a18bc02f063a43849eb4311804e013c017831b21c20c12185c7d906221f04013804f005e0c7418d821d00324e6437f8663187a0c14041858f0a220c2a188c7d90032009c0278e2f0702096c017831d063608743e7855f04f232443318c3c80f7145c03d427384e639d414d8e6e84e70a9414c902880fb4dc400c402f94de02444339445051e009c5e69191116a01f40dc82a7005d01f61478027179a464445a8019077a0e0c139803300f90a3e188819d116a018c18f8a6f062e43ac147431f916a52bc9ca911b0eea0ffa18bc091056600640f7822d04b645448eb8af5093e29a4a3c897d002e345a188c31103de29bc048886704b600648eb9270862322d416394af1266018cabe430b943a0bd2182c19d051f43642124185851e06146d3428f851e0a6c6c843038376369a03dc6d705e900ae16b89470da200ac14c829b00f500ae01582a5285d0bfe152906a85eb0bd417bc2a512990bd680c82991cc90bce00283da85e30a3c7fe4287850e0a3c140900485df0b5cb0f80ac85cb2f5c120c24105b30a6c50442b7a0a20a9472d429daa86302a14bc97d14de292c27185830d1217ba143cfcb05363f72131ce97051e3a3a12dc3c70009092e1e48920848b073c1d6838884774f0c2468cd4832b0d8c4f640b7868a0d340f540778066335201cc0b7058e1ad4a428f67014200e40e180bf0182186461a804729ea) (ReplayFast.packedGroup 6 0xbb400782c7002e08b48a887d30026006402b8009009e0e0c3308b99220254d4015801f057a2af43a080268057004c4ef402782aa009c721826b1cd5009e0dd829b04de1fba00fc0130012003c02780190706001400582ed002e1984a9a812d17321f4c456805121c20b1c16b811f0026003c00582ed05ea08b44a3868122a2002402781550bf611bc14d8c9e800b001400582e7002f0b1c0098009001e013c00c805107a63cbc15b40058012004c00c800f005e5454013800f058e08b48a887ed00260064004804f15ea0e0c8eb802f0fb2007c3d4896b223a001400b82c52c4202b200bc013058e003c17a8009043a002c09d8abd004a4fdc0408a1c800b004c00c8009001e013c16380270fda1f641169151003e00148708af50706002c00b84bb0262047c01695cb057e251c0158a0e805b002c08f801300321ea42f890e10f9e157c2b9856f2c8e12e43b18510803f002c00b8a8306c227e2007c00928a2003c0ce80092a86002c1738019072a014409590e121fa007c5eb963f09da5554958401f80320e0ca0e854c801f0024aa1800b05ce00641ca80510256014c00790fd062a198c8eb838315ea125c5eb400f80a6007c3b0852b001200b4aa1800b05ce004c00c839500a204440958123008a005ca0590e121fa114c30f8599001e012c3ec82ef185a17c489686ef0f8251b412b80650621012e0078013158e0244025400f801200b400582e7002600641ca80510246014caa1812b00ae4dec3a687891b760b2c0074053a8a2002200fc0092a86440c00582e700320e54028812b005a007c1f3852b0012011400b815f17ae1a54b1f84ed044e0e1c701945105f2012c07b84ef0e2a09a2025c00b0026005c56389f926ee2a0a00fc00b05ce004c00c8395084e005c2958a2f0012176429790ad11a2012c563937b003e0b1c5eb8383153a057a025c0130016005c4fb8c1f14b500b6877800880430afc056401f8d2a002a004c01300160b9c00440138016007c2a3400982da0064005800919aa152c050801326f60084116802d03d61a5430c402180120902009c051001600242a5812b19aa014c12080a10032002c00b822d005a475c57a83290086186424b80b328da1bbc3ec400980420064029827700260024116802d03d600de01b85628027008402980cd002608b4016832a8027008406686ab058e006435b8053089a14cca428495012606f4197804b0822004c931855f25be01ba010c0210015015e005839703f60142029c019072a0acc03180190016005c53789e701220dbc1e9802d04f62bd453082e90efa4ddc1b091a9058e1aac0ce8b1b14cd014600283d6809300e4120402184f63d9a009c6d521e9002e0058013045a00b4013805304b6001401080510c06182c05e81ff0656196411b80ae8043002c009822d005a009c029825b000a00643ec83830f5232d41c3820b0152008405f92d3017206241948291008e05943e7819d0ee205c415f86bb0092026cb634049a2ce244c525402180260014005802d003208b4013805304b60e0c2a586ab019a459c4bb40138042004c02b83c9001600e400980570792002c12040218026015c1e4800b290a004c02b83c900160904163848d0906012435580570032004c1e4802127ea4bdc037c3932b46459c38087088043012435580a10042004c02b83c90016592c0cf820b06d60da4ad19167048e30aa010c01300ae0f24024800b0bda0144010806f014202fc96983ef12ca156404980cd065d01be02b8013079201f2010c00b018e0b1c05f802080af012400c839507ae0a9c156800b105a3b847778f49058e0a7c2368dff2c0a22042498d6d1e76537479840498016004c1258f668027002c02b87a10032004c1cc97052145004e024806f0026015c005891b048202842238189033e08cc1e182a7125653446dd406f8026015c005820b1059012600c805700160e5c9fa8b85039e0f4c0248393123602840cf82ab054e497449586bb061a4132009c0570026002c3fb4013ad3642840098057001601fc04a81cb1b01004e009805780de002c02b86ab0092033410a407d8016521202bc05700df028c00c800b00fa01bc641838280df028c0378083058e002c2498483092a509c4298fc7253e0c3c105957d2d0e510c05a40a3801601f4490406f801601f449080830032002c22682c7092612540378331137e19642918167284a4dcc98f406f8106006403e8c8b058e002c249849525a6523cb25809d00de2e140d481a1035a320c0218019191611341e9820108c60a0c6dd406f8032082ca37839700de4b04af2943681070b1c005848d00a25a6c46e89bf1f8e10ca03ec2c700160284969807d0bda01444b283290ab2024a03ec0a1132a4b4c1e9926705b644d49b986ab0d6a002c1c9929b06620a5a03dc2d928ed017e16c902c80af002ca3e405383d6158c01b854b00860e32024d3730031004e005891a801f0a1c4ed826f0309002e02b90e100f60814005954321fa4e7405f816f0cc2028c2ef84970c1601fc44a400b80f64384b69819d0156012400780270015003e8708e2f12e658dc1ff400b8092015c03d81ff0bda02ac0b08013078606e4163865d2236192cad185df249a4404883800b001a003c0ea80ef23ba5b2a024c05700f607fc10290e12da617b40558161019e017c024801300a6))) (q (ReplayFast.packedGroup 6 0x28c064810d00d205dc036800f003207dc027810e83ef1d9c2be851d211e1df41b0936b119e2bb403588228147127403480a32dc64894087835b2afd07d60fb9213093a16dc0fa806883ef1f4405e802d0192175c04041eb8156131c0ae84cb012222a405741e9885a02420f2c42f012107762a58c1127850756684809083a7105404841d18d1202020e6cd0d02f1072e2c9809081df57cc04840778976134c077405d897e4002027c78700f100e602785db00590006000805d007201da0e3c74d058a38ba002c0050421070e0028260832b00140ca41bd800a071a02cc00500b106e6002822281b7001406d41b5800a16e203cc00500f10576002815c8367001446441ad800a0a220d1c00508b5068600284d4833b00144a7419b800a27620c7c005107d06260028bba830700148f24181800a21fa0bcc00511e105be002895682db001430e416b800a320208dc00502350596002836c82c30014107415f800a24920aac00503a5053e002820c828b0014104413f800a2d5a09ec0051755043e0028a76820700144c140c9800a27b205ec005154502ee00289268167001449140a9800a1f72053c0050fb501d600287de80d3001451e405d8066017427b803929d9017601c84f7018e00cc37980011c5e01748fa84150b2648ac45d405d80021bcc019821d00ba02f4169405d818e00e401980011c5e1bcc27b821d008a060c00d80e3017500e627b805d0b661bac01c87350e46597cadc405d800a13dc01c87350c1a1574064851f08b500e601c8033272100e606384f70072342439e806900ba1b3432e865b0002014a02ec0910d564f0c03a90f1174210bc02e40698e4a1cf401c8d0909ee031c932800100a60114a5986a9252a12d2033c7b9010100e603380390e4a13dc3d2810f02465a4201cc03900cf019c04c80010825019e04c86f309ee1a8c3a882ab28f901963bd87670bb2013e3cf8b6d25b500e627b87a5021e048c30a81030c2500460a28432801b001406380390066003424990e10fba5212006c005006600e4063800d0fba07ba006c033001a031c8708011003a00ae0028264803b00140534011801a0074040803321c23354008802b058a013a015c03321c2007400880470dbe00aca5e8294809f16dc2e5804711aa335404f926d057e074429e842900d21ee2015c005006643840068039090e007400885b70b96011c46a802b0102335404f85bf0b8a031c3a68655009e0514ae2842906fe04fc0d6951d1fa6158ca9c843d0eae264a027c74d19aa16fc2e2804f03a214f41bf842903d6134409f8069036a19d4033923d00c9013e0028f6f0b7e1714027904516ca0b5c314884103d500ae0028cd5013e17242df85c50b6e0b0c1bd83bb0e9a013cae290450c5207ac1a38238803b003404f81b28023087411080a90166087411080a90022007410f800d0b922bbc24387a10e861cc43fc8be9096a00ac1da89488167124c39e947c807300cc00680a921c202cc2a58cd5090e00e400286e0807300e43789586816702a4870800d0926196c3608039278502a60e084930bf1029e1068294807302a4378814e801b00140aa90e1001a141c2428206801b0554870800d006654f42a581d910890036019800d02aa4384063815f000a4f0c0539119018e00e43ee87bf01660a12006c15521c2003488c80d78e6a070a006d0e102aa17e488c8161001a006c06b87f1027a0594392803882cb001487085f92232196c2de85c3018e4c143ee81cd0f7e1eec16b82430cfa068c1b8828911ed05868708155018e057e03196de82ab43840aa84930066031c66a80a100c6574a0aac005092605540b088b903a605540af81618a4608f4876415f892622e409483ce82ab124c24084910b9a001408d88b500662662045c08b01210546002837280a7014c0a1c453012104b600287e1181607bc9ca9484823f22a404840a383fa454c86380a2821b0ee40fe80df0a163102085c2df010103de22f80efa66a0242075c005018e177c19e40e792260202036c00500d902f664a92270cea195c0a840b7946a02fa05ac68d010102ce00296392c5502ae0028a9a8147001454380ab014602bc05992e10fa202440028983000a161c8b789ed154201c440586870d760b8442b8a9a816700144c1916f076202442b98787258203144f68a7700e21fac40594ff102a050c5508807021502be0028a9e8157001400796292d5e5522051c00501462a1c00285f52599028e00280a30122260c44d88a5246a001404a8a9b23fa2942051cb47001d026e3508294812f47f4040409581da1dbc31686ff095902460028a96810700141094081800a294203fc03b007e152a03ec005154101be002837080c700143d487dd0091015e0028a9b099e2a82029d19f290610c40f24037816e0d341a2803680a304448ab404f8a9621ac66a404b800a34ca01ad45103dd00be3f18bf5007100b60028a98805705ac2c484a5012d009e313899e803f06048894019800a299200bc0050fc1004e9e180cd0a95003e0028a8680173c4414c8dfe801307a45e382991b56085c813400582da003c0098009009e00641c1800b272a475c57a800521c2127a005c01300320014004800f009e2bd48eb800b0a0e54aa002c0130012003c017804f00160b1c00282ed002e08b400f822f0cae00d200fc00b000a) (q (ReplayFast.packedGroup 6 0x44408141138226040a08ec11d020504be0978102826304c408141338266040a092c1250205049e093810281c7038c08140df81be040a0fec1fd0205037606e810281c3038408141238246040a042c0850205045e08b81028233046408142238bb621da110c5db05f905f635a817c832f1eb4234410d8b5e065a020c10d0081080635b8200800b08740024219839e42c210bc65729850856211869c8123115c0484213889e0242107c45101210836221809084170fd4048420787f20242101c501012107fe27a8090810f021c04841fb8d2202420f8c3fb012107a634980908113022404841e7883202420f2c4170121078e28a878304ce5aca0c3c187240507863818016839b024428581028387142404841bf89fa02420dec41d027704ec08140f581ea0a641408e2a805354dc11e802901220a042e285c319ae33742158ce2820b357c5da81011bdd03ee082807b01f6098a082c29b020a2dea0ddcd97085610c46ca41b99fd63f942168d98833f114c048819f0372081c6d141b9885610c46d0419f88a6067c048419d88a602440dc819d037610b46d282931af506ee16690108373114c04881b903c210c42748206837310ac2178006833f405c0cf8da48347058c0c4419f885a40420cecf8f0526405a0c6ced705263c1a0c1d19f290610ac9108f70830354d409b417188a605c4048417983c643bc2c44175808a502408d8f2282e305c405b828d1b2d05c6731828d1fd505ae05584cb015d04e601684d9015d04565a587ee81ab0c0c0dd81be8187030c14c82a52025034617287a2818738f414d8e5e817f0b7404040b79cba350c731809b88a6079203dc17516f501e6278809080bf080c081405186c60202027c04917ea07ba01bc597012100869e1802100a200da010c02102e2014c16a402180f2008403e805f02e2013a03cc0210c5244ac66a4021806e00840b886310c6a18a49e18cd5146a4854123805105a5017e01b805f0a1e070a02fc03700fa4f0c093812b0102017c285809128221a2c053804280bf48dc0404053875e003a01bd3c300a626f4314802102e200dc4af9512806f4f0c02989bd19aa00dc31480210102091c89587b880a7017c66a93c3006e00843538171092608ec24a964b031a067c029800f048a068c03c83af014d01e6a8b82d080bf33549e181b9006f18c431a8629016d008631886290c4218d45b98171278600844af82d305aa02043148cd5006e0e4c89586892905013e0538708804305c40108afb001d010e6e490911f31008631886290c4218d45b98cd5003a00841458cd3146a1cdc0e188dd10d900860b893c300320cacb9083311956010c31a809d184e4b4a00ec08101861464689825d1af500462a58cd500220864050820f033d004645c8cd50a96028408d806b001e0074023838d018200342488481090e01f49628021030252c4027832f0022017c053807a802333542a580a1008e030400688b905d6026cb5b91690021013e66a854b0142007402380c100d6121c1c6800d00fa008432a848103021e4c248800f1172070408d804f014e0bacb5b809b12321db43ab807881371bf486d404fabea237495c402199aa0084033401d803a0a8c1058cd50a9602840278b2501364b4c06881ff027214b4374409b813601f4027806b001e3354040868905be19dc02f869d0a1657bcad7807903e1026e027801d0416003c66a854b0142031c287861902b60cbc198842d012206841019204809f060402780a90091013e00e820b001e2e5402786210cca07a49bc404f803a003c5ca8cd50382026a00ec00f19aa152c05081c1009e1dac3b4801d0c322b4412080a9002e026e3718162803b013c04d87690ed601ac105800f1172070408d85e102ce007429a80bf012224644eb850103ce2ba205fc8b919aa152c217842d0cee056c06a847d0a0a141c1bd819c803b1784568853f003a15840c1409b99aa152c05080bf25a617840fd404f8a96013c0b580be809f01ac105809b009e046c08a818125de33542a580a10a1605e4af780c102b601f4329800f19aa4cbc0de9201047e017a0dec16300f20b149404181802e09020bcc9d70ca622e42c991d482d7046c035820b0136013c08a8213001e05acaf7829502f2164cb5e8079014d05e610681cd037905ae45c854b09fa29b40e781bc822b003c66a806727f6114c08a84fd0a020af410681790379045666a854b014202fc30c80c10d420454285890916fe0072027c06b0416026c2a5804f08a6143427f80be809f003c66a854b0142194c348876d219a1d5c0b58001018e02fc30c96af065201a49aa806f0dd20c1c2db804f0301026e00788b90a96046c048842f085a19dc0ad809b042629b40e792b9018e141c0de42138ca6003c3d5876c81370244216815b0136152a0f4c1c10e82210c0f4815a84231aec681405f814e017a107c1230529082e647829b041505ae0b580a9048106760ce820d80ea0902105cc8f05263e2a104c00d26d1054e26284bf012200b40068452804f112c01386cd0d56054a103d00f085e405a102c455012107fe08182e100f907ee56896c301060a520cbc5bb0236065a0fbc4ff012107d607880be83bb152c32c81dc826f04dc0fa408f811e0af40fad3a30205043613c915681471a64809406d8a1a0242027c0ab0bce142c2c981f5014e) (ReplayFast.packedGroup 6 0x2df41038257039622cc097809080b3031c03e85df000e183407790650aba131c0c080aa8067001c02c803300fa020400b868920ca02bc26e812902d60ae4125405980b2016c096811101d5016e0718007001a03ac088811700da067c1248299016d0166065800700b2016c98e800d000e0204042806d027606740cf868d0492550c14d905e810b02040a7804b011602140ef868d2901016e02d808080b3016404041a3875a073c1678b0a8197037c04080cb006601f4344800f23d208aa065c08101be001c02c81a301521d4c02480cb2a8606f20d1c6f1158a0ee4aff8a8f1a5202b4b1986ab146221ac10482b481971d4c04c804880b301f400b94c6800f001c3288059006643dc3634059800e2f7c32886b50d02008410e800f0032068c3638c91018e1cd400680bd015e17542c180cb0ec256449eb80590125068e003802117be1b0435581a30bbe08c4022804d0bed08c63289100834701f40948017046104a605784dd01ee05aa010c65101ae1b1c87a8020800f068c877800702f204a450f4007834643bc040800702f3004400c4007822604a4019812510be01f435d81eb000e05e47c8824d054e167a0d1c49b001a438432a807d0a962bbc35d82ab055a22dc007885f0345008e03e865b21c243d401140a589364384052425da1ea302a103c087040e050a12cc5ed0be202a20fdc1fb00f9095604f94da84a744dc007408f811e4f0a127c0bd005a15440554249815e13140554161801e2c5c0b0422b815e043c2c1879b2ae503f607e800e843f00b426180aa83171ba4ac8818a8437138c13f420581021a24a0c41c38756003a0dcc1b9028506ee0e1807c837306ec0dc420184ee003a011c79d00461c2c57840a5814a4aa44e783c483ff055402a413d899204f20f3c08300a9076e04180ea83a31a1c03e4001800201e403e84db00a906de2ee84ab00224f0c3558434834b072c0ff418d875e08020c3c00100f9060607190c282c305fc511414b82aa03aa09ec4df02790526267824b015504de0a08128824f011405c409b8ac215c4109409381d608dc381809b0126049c418888a824f026c3818334820f1c0c10a409b83a23d02049c6510ca6041a02ac09300aa0d72048c1e70121024e02a8ef501d6189414680991bea43bc04984932dea1b2a049cf331ac6026c795405580aa024c082c07d006603aa02ac0551a0d024e3818055121a4e5479a405581d60aac73f80eb054e0ab479b8c6318ca3b9c08286ab00660aa4365911b22ce033479280931e664c4c79c8f150eaa0152082cf3513aa43bc7998705046d040e3a9807c81ff028405c40eb80820202031d511001d010602080eb00b6018c07f90ef0206357c14c8d368207018c02d80eb01fe43bc0818ee3053237aa081c05b01d6018c07f90ef0cae094c08181690e6e43d2081c105020503fe3ca80ff049a094c76740ff81d65a34771406381fe018a083cf470f623d2a075c05b01d654dc02d80eb020e43bc09b4107857a010207fd53700b503ae020806380b60a5435580d722cd016e031829500b6018c07f968f01d6010207fc25504923b62075c06304be016c11585ff01fe0b7416f8293057a0afc093807d1dae39e46258edd0576129407585310126112a075c1db251e02aa031c06301d6550c32e8041057a0602075c06300b60b7416f8041057e05a403e80a1015a011411780c080c708ac02d814900c611ac07581068293026403141079dda095479f40ebaac609543d88eea80c7018c13696d680c73ba41298d6480b73c2402d8a7f1dc6093c76780990456016c53f8f091dc6093c767846b020d016e115805b00c60d0c13a406380c6016c784822b01d620f409090e12d2e081401b806e81d73aac77f8333043621348708f2f10c23c14787868d07e1016e031821f0456097c02d80eb06860d14130800f04ee03fc01d853d030e0092075cc5518ae542431580eb02960c4c0a488b1036e01ba0a5cc5518ae01041bf838101fe0a548a2844a81d75424314861f00b6548c10f800f192209740a580ff052a112cad181a501d602a2031c22b12b2097c0d7806f0456256412f805b007a06bc668808d043e3c241a1834504c20afc0078f0d029614f41c391d7031a0584385806300f908ae76f826504c63c24780826f1abe08ac04c825884c7098c76f826704d6550c14c8df684cf3b7c1319543053237c2132c2652bda3c7412a8ee484cb3c24b848f0084573b7c02d803f011a54d432e803f00b607040908169008208ac15d80a105f6009212cc2631e123c041378d5f04b23b8c0b48041057e049c056426385363c7c1358f3c815b02b43a6807c84c30e0c007425d857601020a5c383054e03fc14a848d0295083e1c3800e83ff074c0ff820e84b7074c92c40ef837e03ba12bc1cb037e183a125c45f01e1091e053861482c3072c0b042458b1622648bf936511564832121c0c700f908fe0e981ff096d01b60368142847b01b403e423980be08b47504237806601f20f2c1e5042508ce0e984b682c3073430740f183a612ca05cc0f101710236078808c82ab03c40b0408381e2020a0a2c0f10289050607881548207050408142038406040a0ffc1ff0205021e043810280db01b4081408b8116040a117c507020508b62828102844f13e4081412b8256040a09ac135020504a609481028223)))) (q (q (ReplayFast.packedGroup 6 0x39c0d88066800b032c0038023048603ac0aa8035037e003c01a800900460034014814301d606c400281a9000e090c0aa803703ca004c4af863301ca126c06781b2806b00a401182430012001c0418055012602bc26680ab047602a2014c0190046090c006800f0012001c01a819f015e137c0af81ff005205840f34035817e001a014c03f0076055a011c00705c200d42708009004600a40ad804501fe01ea01ac023000e00d402380ff004600d40048029000e0b8403d8057008e0024003809d049500d6004800f005202b400382e109da58fc01a817d205a01cc3e1804a806b00a4004800705c2003c0cf92d501fe008a014c0230012001c170800f0926067c01d80ff0046002400382e1001e124c0cf803b092a07640148f67030626dc611919f290605cc03081d3016e1ef401a4061801e002410981e08053008c004800705c2003c249819f0076120c24a821d021a00a43538035a10a02e2011c00f0012001c01180ad05ea38bc270806080470024003802309c200d411693c300c30b140a44035800e1384004824680370d9c00c400f800e003c121801b0296003c11b401b801e06ac01a801b001e002411b806101120124a9b954304860024003813d1b890186007801b046e090c004800700ea018409e815a80c300348778180806b003c00480a50cde02440e0803500c203ba01ac00f014a028c01a8657009100d605280910382028c0dc8219048207bc03692908037003c0cb81fb0056090c01a8237003631440ef80ef042a073c10c80a900da08bc0244035832e07ec05280a30122070407781c10372086403680350091003e003800f09c2133c07d80d50202028411c8009000e03dc162824b023d03de0508239000e002407b811f827e049c008410181aa03ec00384e1001204dc156811f01ee086a06ac0fb0472001c27080090936082ca4f8141000e0b84004854b01aa06f408082c51c861c1c72240fb800e138400480fb0492050471740fb800e0024126814119aa0114a9b818501f6027604e80b8849b002400384e104932f7c123c0f700ad003e004800705c2032c66f8cdd048e467c03d80f5008a125410e800f0171091e06580090472091c17a42398ca208e2123c0a1000e0024065812702b5084e0e58212816f1c0cae7407d816e01f2042c7030109008e38180228477096c03e41e98e06091a0cbc1e900f9003e0cb800e83bb1c0c0ee415382a601f20e3c1c700f9013e027807c804f009c007400d801a01f202bc70300ad0126024807c805f00bc03e40d781ae01f211cc70321e9051e381814682c7058c00742198432003a0aec70302b908c648e800e845f1d2c03e422d8e06192a10ec70322350856648800e84235a8400742098e06552a103c2c9001d080e3c4800e83ef230400741eba7d6003a0efd357001d0626381818883b31c0cad141d180fa54bc00741cf801e264c03e41c98e0644220dfd651001d06e685a807c836728d403e41ab887201f20d1c7031961068637e800e831b1c0c696416f8e0605ba0c0c58100f905c6ad7800e82d7590c0074169801e518c03e4167801e4de403e415980fa53fc007413b8e06349a097c70324f104b638186ca825331740074121962e003a08ecced001d04668f4800e81f3475c00740ef8392003a067c309001d03363d4800e818f1f4403e40a78e7601f2052c72d00f9028e395807c813f1c9403e40918e4601f2047c6f100f902263a7807c80eb1cd403e40738712003a036c301001d016e17c800e80971c0c0534021874e003a00dc3ad001d005e81687b12061004e04481da801702ac05e96f7021d002600d80cb000e005c2428489003200240b38013025a020c39d800a8027031cb6980131649002600c811b002e11ec244801b0196001c025800f001208eca4281d90042023c355873b258a00743058083253606ac19740098096005c00d80cb0cba5644004873b21ea58dc6a24009802e121400d80cb000e11b407c8c0b04ba0af439b80088097012c04c80168097005c00d80cb290a008439d8beb00fa1a1c0df812c802f006406580170036001c025807f001e38bc2fc827702d2055404181a3162e0392025c0cb0036152c00b9537022a031c0e881be802f006c06580d503de001c040807303ee06fc00b401b8196001c246801b014202e400c80450021006e2468487019612ec003823b0f46011400d80b9001e061400a818d014a028c048807d042201b200dc0070196123403f895d0476070402d80b9013e006c00a895f12ba182c025808302fe05641dc8a3300ea04842ab40cb8282001a05bc0d5018607bc2178741022902967178487000e0b84140829b00fa3f9c048c1f7085e1e8c3a089da80db01d43d1405b800e02e4050848d076d001e036805b000e08bc101822d010b021403e408f811e019a042c01727a901b6003812b045e08b409a812c80b7001c1178215040501661f6800e807b2b040074033833e0a040dc402382ae4e5407a4007804600cc0638239000e02040af8019001e01f435d868905be065481390212006029c03781b3034254444e080cf019a0afc13b832f0aaa00f403340238066031c03e800700b2044c15c8119023a038c15580a5004607ac0b840598066031c03e80810d12016405386bb05b608e42ef8007001e006498087a9075e02ac064911d0b16) (q (ReplayFast.packedGroup 6 0x62c0d0820d001a237200ac01500a20204870803f04a24aa400fc201008e00b200ac051000a020400a852b001e00bcac8803f20e5006e368823e802b014400286e9164a007406740058ec20d6c00286810a92234488f8653004600cc00781a10bb64a3405e4005800a1d841ad8081006e005400d801f00320c94191831903c61ee400e800d00be03341309331055a1f3a00fc76106b6020401f8549119e45341c7928500a602f200dc081007e001400d834502ca0c8c18c8025001a007a012c0530035007e00580428037006c01d85f1002a1d841ad8081007e00dc0028165064a0c8c18c8031004a0074044805f2662007c103403b810200fc002800d003605941918319004b010c15382608037006c00ac005010201bc0a8832306321d841ad803f0a92235c4638025001a00543dc82db00c61b4404b800e802b0014040803f00de05441918319002a0094006876106b6152446b8839046a0d14048801105b6089413840318b86171410740258086002c0f1401586961e1c00681e2800b1d841ad8025000a020401f854911b2458c01b8019002a01bc3c38031001a00ea01bc081006e034a012c46b06b61d84040803f0a9223648b180310b1a072c02b80250c0a003c0178044804b01047cc4005800a046c12c868502a10016002802500de05443b0835b010200fc2a488d922c600c401d800d001e00bc02686590386019a026cd2111d60164043807f0266011201dc46b1f3200ec020c2a120e900ee32c805711fe23742ee8060806300fc00e803100a241d2018d573014d0096040801588d6022c0d88015018604cc042868d0d9e015c9544015824a0102002c76106b6035406b803b08d6001402e808c800b02dc00a81a7035e035c01d846b06320d9c05c88eb29be00140a68031004a028466a8659009a0b4a05cc52300ae023607f8cd4802b035c01d808d002a02e206bc46b0ec20d6c06180d585b6034e040800f007e15240178027242e0022005c2a7055e0982003c00b000d02160428006800b001412a40d1800a093c00340cf840a001a065c1e9000d031e08380068187001c00281dc80ef01dc0034039800a00e2060c10b000d02de0038005028d02b6003800502b902a62f78006814f00141048006814b1b4c00340a3980a001a04fc189000d0276084800681371e5c0034099800e00140e440978e36001a049c1a3000d024600380050319023e2548006811305bc003407d8816001a03dd597000d01d6582800680e72774003406d97a6001a033c007000a04ea030c005088901760038005025d015e002886c80a300140968006809f30bc003404d800e0014a66404b90ea001a024d14b000d011686b8006807f1a24003403785c6001a01ac2df000d00ce35d8006805f1ae4003402d800a0302015c4d3000d00a626b8006804f136c0034023a222001a00ec1e1000d003e002802c801b012c00340098e42001e002800d000e00b405e80230012003c055801d021e00a43cf81bb004e01a49d6913e804f00a411b80230012009c3058012804f00140118009005206ec006802d001e02ac09480c52546009c43d4029800a00b4006800f015602bcade88a3004f21c4485401d800a003c0558023001200b40068027003a01a40148154803b001411b8007001a00740028007017a1dec01381f90192008c00486010c0e06ec01680210102565406c86e8804f094c0138005005a003c055800d00d2008c004802983764d2443e9235012d009e11b814b0019003e11b8187000e02a40074023800a003409c8187043d002600682370011008602880c8801300140fa8008803b07d4014400f800a00340fa800e800f003411b8167018e052c00c8167018e003411b802b000e05fc0ed40078772059c063808f046e07b40f9816d01d205ac0908163057a2dac1148023000d004e00286a1290a07bc5fa8c0a801f00140278c0a801b0414006801d046e003c00882b2801f00740098237004e00bc002801d047a0084026800e805f001401685f5037a00240e384bf0d0202ac014808103a208aa013c005003a08dc06980130bea04ac0888045004e00bc016909300ba02ac0c78b90805f00145eb4027800a007411b80d0803b001411b80d308960074006803517ea197401780ef062a00cc01380fd181617140ba4035800a003411b80130092035c053809f033a196c36686ab0d524f0c8cf8111096a054c055401d801a001411b801d17ea0a74019c00517ea029c03a90e1006500be0028bf5005e22d405380750065007611b80d7003900a6002819b0152013a011c0d70021008611b813100fa08f2009c01303fa02ba009c069015e056405e879f00be03240bb82370566004c01081ad021e4b0c84582452b210086002877b0192057c01680810042016c1188195248a03e435f9093242a08040e58503004a503c3744013800a1dec0648177005a02040ca92450d7e072c28181b70dd1003e3318406801b08dc006800f000a048c04c93c30d561b3432c865b1c26004c054804880272c94ac8400f801a08dc09181311c5e003c16182bf0026040c011854b00122f3408a90e10152030c2158213013615bc8a483568047048c11b81b522a206c40374013aa6e152a007c123046e152c09895370159003608b8237011e014c0b481a12a120b5a004c00501ea055c5fa82f4800f) (ReplayFast.packedGroup 5 0x240e285ab0b9a02643d9846719ea1d8400c802b164a154c0f581f101ba129c25b4009800602f4a2680c5186500060078007002a177403485db005e043c3be817b004e00042c380b50092032400d8791119e234446b881b223e088c46387b3001216aca2e4001801e177400081450016006e3b085410031005600780070bb6043c374959100f6002c3be801500d6022c61280c8802b06940ea83e71749004e007845d0bb600bc2c380b5081e21a41f38b250ec200363c888cf11a2224488f85a30f65002e0da8036800f003c05785d3021e013c04040038016001c0018595001e00bc3da80cb001a5104374807b00ca01e404f4007800e0322005c00f000e0324001805f0f6a003400a4007801e002c0c88013010602bc0a780290b0a50d44508879003a0464007800b00260644041814f015e00a42c294351142453443c801d0102174c3da810f0efe028c3cf84af0036001a00ec00f018a038404d80aa8027003c3da8013013e00bc06880650dd1004e009822700f206443bd802100f9004e009800b032200740a280ed282e08cc1d98049021d007600987b501c6003435140138da2003c009800b003e01a40fe879f258e23bc44c923522fe0074300807900e201b40c980750dd1007e005819103ae0514113801d801e1dec3da800d005e00e446e95908027003c01581cb015a12ec3da802f001a183446e85b30dd201dc36880648017000c005800f004e00ac05681cb01c60072005c00f00261ed4005810f01b600bc2ed879f250623b4477914d10e2447c8bf87b3001e1d842ed802f0006004c034817700aa0e1496e85a908f211dc1f38b250dd215fc2968221033203cc0e6400b8032003c01780050f6a016c060811d001a0144005902c8007000c007401d80f2183c2d980f08027004c06f8128802f073402a4013801e02c40078253021e1dfc3cf8211015600bc2ed804a800702bc00181d700520074017801702aa014483581350025005e00e80511e8d000e03485db005217f445388c71146001400e8017017602cc2ed80290bfa229444c88a3223e22848a6858301be00f40df8119017a06b404780a51d3e1ff40014017805e01440398d1b0f1e413200ac02f00a202fc57f902d026e3d1a008c6d102e1001600a8051000a00cc0408035002205e400b902b042e00746aa95908023014400a8011010200d400780330d02001400f907d2b222c9405780290b0602a200fc051002a031c0a0801100660014a5b800d164a07340d095910126223c8348ccf026e0ab4089969101590046028801500320d6c8708011003e008ca5b401f8f42007c48d40238caa0f9c3408023018e))) (q (ReplayFast.packedGroup 3 0x15bc0078003017a2124450887900224c22004c001021e01a40bd85eb0efa003400a80ad015600240098016802b003c087800100d20034002840d0bd6074c113802b016a015402f80c9035a33ec590400d801e176c017877d081a01a40bd85eb002a02ac0e98587016a012403d80c90dd2177400d800c802b003c04e80688003043c034817b0bd6001c3be8001015a02ac00a8013002e0274007401780be005a009c00f00f6004c37440158002002e0038009801e02b400281ad005e014467a4001801e01a400385db005e001400180bd021e17c40af80150a4616342ee8001044e1b3c02f80c9035a48e4066881d11ca) (q (ReplayFast.packedGroup 1 0x80c00c4003800602f40318001800602f40008095001600140038001000602f40af83b920b9000600480010ade000c05e800d03ee02aa006c0af081a) (ReplayFast.packedGroup 0 0x18001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38214 : (runProg 6 (evenMask 217) (s38214,get4 s38214 0) p38214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h62 h64 h78 h84 h87 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u22 Z1528 22) 30) 62)
  have u32 := (R u62 (R u30 (R u22 Z1534 22) 30) 62)
  have u26 := (R u62 (R u30 (R u22 Z1537 22) 30) 62)
  have u14 := (R u62 (R u30 (R u22 Z1539 22) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38214 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,Z7646,(R u1 Z3 1)⟩,⟨Z820,Z4936,Z820,Z820⟩,⟨Z1775,Z6044,Z1775,Z1775⟩,⟨Z2476,Z6932,Z2476,Z2476⟩⟩,⟨⟨Z174,Z3686,Z174,Z174⟩,⟨(R u30 (R u22 Z1097 22) 30),(R (R Z5133 u14 14) u78 78),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z1976,Z6304,Z1976,Z1976⟩,⟨Z2628,(R Z7064 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z366,(R (R Z4052 u14 14) u78 78),Z366,Z366⟩,⟨Z1287,Z5303,Z1287,Z1287⟩,⟨Z2088,Z6554,Z2088,Z2088⟩,⟨Z2834,(R Z7333 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4757 u14 14) u29 29) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1510,Z5701,Z1510,Z1510⟩,⟨(R u43 Z2247 43),(R Z6792 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3037 107),Z7449,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z7678,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5015 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R Z6106 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2507 113),Z6959,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 (R u22 Z1113 22) 30),(R (R (R Z5153 u14 14) u32 32) u78 78),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1995,Z6372,Z1995,Z1995⟩,⟨(R u49 Z2682 49),Z7159,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z389,(R (R (R Z4148 u14 14) u29 29) u78 78),Z389,Z389⟩,⟨Z1347,(R Z5359 u84 84),Z1347,Z1347⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6674,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2866 u64 64),(R Z7360 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z592,(R Z4791 u84 84),Z592,Z592⟩,⟨(R u87 Z1606 87),(R Z5756 u32 32),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2306 45),Z6822,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7487 u64 64),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,Z7754,(R u65 Z65 65)⟩,⟨(R u87 Z979 87),(R (R Z5065 u14 14) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1870,Z6188,Z1870,Z1870⟩,⟨(R u49 Z2523 49),Z6977,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3825,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1188 87),(R (R Z5178 u14 14) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2052,Z6432,Z2052,Z2052⟩,⟨Z2763,(R Z7237 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z405,(R Z4268 u84 84),Z405,Z405⟩,⟨Z1387,(R Z5386 u84 84),Z1387,Z1387⟩,⟨Z2204,Z6721,Z2204,Z2204⟩,⟨Z2883,(R (R Z7391 u16 16) u64 64),Z2883,Z2883⟩⟩,⟨⟨Z616,(R Z4855 u29 29),Z616,Z616⟩,⟨Z1658,Z5807,Z1658,Z1658⟩,⟨(R u109 Z2322 109),Z6871,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3242,Z7557,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7834,(R u65 Z126 65)⟩,⟨Z1002,(R (R (R Z5115 u14 14) u26 26) u78 78),Z1002,Z1002⟩,⟨(R u109 Z1924 109),(R Z6266 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2557 113),(R Z7021 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z335,Z3874,Z335,Z335⟩,⟨(R u22 Z1217 22),Z5253,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2068,Z6474,Z2068,Z2068⟩,⟨(R Z2810 u23 23),(R (R Z7306 u16 16) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z495,(R Z4572 u32 32),Z495,Z495⟩,⟨(R u60 Z1423 60),(R Z5633 u26 26),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2230 107),(R Z6769 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,Z7413,Z2946,Z2946⟩⟩,⟨⟨(R Z749 u16 16),Z4897,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5982,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),Z6904,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7608,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3397,Z7650,(R u1 Z18 1)⟩,⟨(R Z824 u78 78),(R (R Z4942 u32 32) u84 84),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1781,Z6054,Z1781,Z1781⟩,⟨Z2480,Z6938,Z2480,Z2480⟩⟩,⟨⟨Z182,Z3707,Z182,Z182⟩,⟨(R u22 Z1101 22),(R (R (R Z5139 u14 14) u29 29) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1983,Z6328,Z1983,Z1983⟩,⟨(R u60 Z2646 60),Z7070,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z377 u16 16),Z4092,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1299,(R (R (R Z5341 u26 26) u29 29) u84 84),Z1299,Z1299⟩,⟨Z2092,Z6608,Z2092,Z2092⟩,⟨Z2844,(R Z7338 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4761 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1516 u94 94),(R (R Z5713 u29 29) u32 32),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2251 43),Z6800,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3045 107),Z7469,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,Z7682,(R u1 Z36 1)⟩,⟨Z929,Z5028,Z929,Z929⟩,⟨Z1847,Z6118,Z1847,Z1847⟩,⟨(R u113 Z2511 113),Z6964,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1176 87),(R (R Z5160 u14 14) u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2017,(R Z6400 u64 64),Z2017,Z2017⟩,⟨(R u113 Z2713 113),(R Z7175 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z393,(R (R (R Z4152 u14 14) u32 32) u78 78),Z393,Z393⟩,⟨(R Z1354 u94 94),(R (R Z5368 u29 29) u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6694,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,(R (R Z7376 u16 16) u64 64),Z2870,Z2870⟩⟩,⟨⟨Z602,(R Z4795 u84 84),Z602,Z602⟩,⟨Z1610,(R Z5764 u32 32),Z1610,Z1610⟩,⟨(R u45 Z2310 45),Z6826,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3147 109),Z7502,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,Z7759,(R u65 Z69 65)⟩,⟨Z990,(R (R Z5072 u14 14) u78 78),Z990,Z990⟩,⟨Z1879,(R Z6232 u64 64),Z1879,Z1879⟩,⟨(R u49 Z2529 49),(R Z6981 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z309,Z3830,Z309,Z309⟩,⟨(R u87 Z1192 87),(R (R Z5186 u14 14) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2056,Z6440,Z2056,Z2056⟩,⟨(R Z2783 u86 86),(R Z7291 u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4286 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z5398 u84 84),Z1394,Z1394⟩,⟨(R u43 Z2213 43),(R Z6730 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2887,(R (R Z7396 u16 16) u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u45 Z633 45),(R Z4864 u32 32),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1668,Z5838,Z1668,Z1668⟩,⟨(R u109 Z2326 109),(R Z6877 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,Z7567,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z139,Z3653,Z7838,Z139⟩,⟨Z1006,(R (R (R Z5119 u14 14) u26 26) u78 78),Z1006,Z1006⟩,⟨(R u109 Z1936 109),(R Z6276 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2578 49),(R Z7026 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3880,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1236 87),(R Z5261 u29 29),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2076,Z6484,Z2076,Z2076⟩,⟨Z2818,(R Z7315 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z505,Z4600,Z505,Z505⟩,⟨Z1445,(R Z5658 u29 29),Z1445,Z1445⟩,⟨(R u107 Z2235 107),(R Z6776 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2982,Z7420,Z2982,Z2982⟩⟩,⟨⟨Z764,(R (R Z4909 u14 14) u78 78),Z764,Z764⟩,⟨Z1742,Z6000,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6917 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3325,(R Z7617 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,Z7668,(R u65 Z22 65)⟩,⟨Z828,(R Z4951 u84 84),Z828,Z828⟩,⟨(R u43 Z1802 43),Z6072,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2484,Z6943,Z2484,Z2484⟩⟩,⟨⟨(R Z190 u84 84),Z3716,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u22 Z1105 22),(R (R (R Z5143 u14 14) u29 29) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1987,Z6340,Z1987,Z1987⟩,⟨Z2660,Z7103,Z2660,Z2660⟩⟩,⟨⟨Z381,(R (R (R Z4138 u14 14) u26 26) u78 78),Z381,Z381⟩,⟨Z1305,(R (R Z5348 u26 26) u84 84),Z1305,Z1305⟩,⟨Z2096,(R Z6628 u64 64),Z2096,Z2096⟩,⟨Z2852,(R (R Z7342 u16 16) u64 64),Z2852,Z2852⟩⟩,⟨⟨Z565,(R (R Z4767 u14 14) u78 78),Z565,Z565⟩,⟨Z1591,(R Z5734 u29 29),Z1591,Z1591⟩,⟨(R u107 Z2272 107),Z6806,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7475,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R Z7687 u64 64),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),Z5043,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1856,Z6140,Z1856,Z1856⟩,⟨(R u113 Z2515 113),Z6968,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3769,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u87 Z1180 87),(R (R Z5166 u14 14) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2043,Z6410,Z2043,Z2043⟩,⟨(R u113 Z2726 113),(R Z7185 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z397,(R (R Z4166 u14 14) u78 78),Z397,Z397⟩,⟨(R Z1359 u94 94),(R (R Z5376 u32 32) u84 84),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2178,(R Z6710 u64 64),Z2178,Z2178⟩,⟨Z2875,(R (R Z7382 u16 16) u64 64),Z2875,Z2875⟩⟩,⟨⟨Z608,(R Z4838 u29 29),Z608,Z608⟩,⟨Z1614,(R Z5778 u32 32),Z1614,Z1614⟩,⟨(R u109 Z2314 109),Z6843,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 (R u30 Z3176 30) 62),Z7508,(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R Z7814 u64 64),(R u1 Z89 1)⟩,⟨Z994,(R (R (R (R Z5078 u14 14) u32 32) u78 78) u84 84),Z994,Z994⟩,⟨Z1885,(R Z6242 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2549 113),Z6997,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3859,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1196 87),(R Z5199 u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2060,Z6453,Z2060,Z2060⟩,⟨Z2787,(R Z7297 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z463,(R Z4448 u26 26),Z463,Z463⟩,⟨Z1408,(R Z5593 u26 26),Z1408,Z1408⟩,⟨(R u43 Z2222 43),Z6742,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2891,Z7401,Z2891,Z2891⟩⟩,⟨⟨(R u109 Z663 109),Z4872,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1672 u94 94),Z5956,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u45 Z2330 45),Z6886,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3298,Z7573,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z159,Z3672,Z7843,Z159⟩,⟨Z1011,(R (R (R Z5123 u14 14) u26 26) u78 78),Z1011,Z1011⟩,⟨Z1956,(R Z6286 u16 16),Z1956,Z1956⟩,⟨(R u113 Z2603 113),Z7032,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z5268 u32 32),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2080,(R Z6492 u64 64),Z2080,Z2080⟩,⟨(R u87 Z2822 87),(R Z7320 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z510 u78 78),Z4742,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5665 u32 32),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2239 107),Z6780,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2995 u124 124) u126 126),Z7427,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z775,(R (R Z4913 u14 14) u78 78),Z775,Z775⟩,⟨Z1755,Z6012,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6922 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3339,Z7623,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,Z7674,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5002 u29 29) u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),Z6086,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2495 49),Z6949,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 (R u22 Z1109 22) 30),(R (R (R Z5149 u14 14) u32 32) u78 78),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1991,Z6352,Z1991,Z1991⟩,⟨(R Z2677 u84 84),Z7116,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z385,(R (R Z4143 u14 14) u78 78),Z385,Z385⟩,⟨Z1337,(R Z5354 u84 84),Z1337,Z1337⟩,⟨Z2100,Z6658,Z2100,Z2100⟩,⟨(R Z2861 u64 64),(R (R Z7352 u16 16) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4787 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1602,(R Z5749 u29 29),Z1602,Z1602⟩,⟨(R Z2294 u124 124),Z6813,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7482 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,Z7744,(R u1 Z45 1)⟩,⟨(R Z958 u23 23),(R (R Z5061 u14 14) u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1862,(R Z6168 u64 64),Z1862,Z1862⟩,⟨(R u113 Z2519 113),Z6972,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3794,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1184 87),(R (R Z5172 u14 14) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2048,Z6422,Z2048,Z2048⟩,⟨(R u62 Z2748 62),Z7215,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z401,(R (R Z4176 u14 14) u78 78),Z401,Z401⟩,⟨Z1365,(R Z5382 u84 84),Z1365,Z1365⟩,⟨Z2200,Z6716,Z2200,Z2200⟩,⟨Z2879,(R Z7386 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z612,Z4848,Z612,Z612⟩,⟨(R u87 Z1618 87),Z5796,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2318 109),Z6863,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3234 u64 64),Z7527,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R Z7826 u64 64),(R u65 Z116 65)⟩,⟨Z998,(R (R (R Z5082 u14 14) u78 78) u84 84),Z998,Z998⟩,⟨Z1889,(R Z6253 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2553 113),Z7012,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z331,Z3863,Z331,Z331⟩,⟨(R u87 Z1200 87),(R Z5235 u26 26),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2064,Z6468,Z2064,Z2064⟩,⟨Z2793,(R Z7302 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4536 u29 29),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1412,(R (R Z5611 u26 26) u32 32),Z1412,Z1412⟩,⟨(R u107 Z2226 107),(R Z6764 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z7407,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z736,Z4879,Z736,Z736⟩,⟨Z1676,Z5972,Z1676,Z1676⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6897,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7577 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z163,Z3680,(R Z7848 u64 64),Z163⟩,⟨(R u87 Z1083 87),(R (R Z5129 u14 14) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1967,Z6296,Z1967,Z1967⟩,⟨(R u113 Z2614 113),(R Z7053 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z359,(R Z3988 u84 84),Z359,Z359⟩,⟨Z1281,Z5292,Z1281,Z1281⟩,⟨Z2084,Z6542,Z2084,Z2084⟩,⟨(R u87 Z2829 87),(R Z7328 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4751 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1505,(R Z5671 u32 32),Z1505,Z1505⟩,⟨(R u43 Z2243 43),Z6787,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,Z7431,Z2999,Z2999⟩⟩,⟨⟨Z810,(R (R Z4917 u14 14) u78 78),Z810,Z810⟩,⟨Z1770,Z6034,Z1770,Z1770⟩,⟨(R Z2457 u16 16),(R Z6928 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3359,Z7628,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3392,Z7647,(R u1 Z8 1)⟩,⟨Z821,(R (R Z4939 u26 26) u84 84),Z821,Z821⟩,⟨Z1776,Z6046,Z1776,Z1776⟩,⟨Z2477,Z6933,Z2477,Z2477⟩⟩,⟨⟨Z176,Z3688,Z176,Z176⟩,⟨(R u22 Z1098 22),(R (R Z5134 u14 14) u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1979,Z6312,Z1979,Z1979⟩,⟨(R u60 Z2633 60),(R Z7066 u16 16),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z369,(R Z4060 u84 84),Z369,Z369⟩,⟨Z1290,Z5306,Z1290,Z1290⟩,⟨Z2089,Z6560,Z2089,Z2089⟩,⟨Z2840,(R Z7335 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4758 u14 14) u32 32) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1513 u94 94),(R (R Z5710 u29 29) u32 32),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6793,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u107 Z3041 107),(R Z7452 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,Z7679,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5022,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R Z6108 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2508 113),Z6960,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1114 22),(R (R (R Z5156 u14 14) u32 32) u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1996,Z6384,Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R Z7169 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z390,(R (R (R Z4149 u14 14) u32 32) u78 78),Z390,Z390⟩,⟨Z1348,(R Z5362 u84 84),Z1348,Z1348⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6677,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R (R Z7361 u16 16) u64 64),Z2867,Z2867⟩⟩,⟨⟨Z596,(R Z4792 u84 84),Z596,Z596⟩,⟨(R u87 Z1607 87),(R Z5757 u32 32),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2307 45),Z6823,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7488 u64 64),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,Z7755,(R u65 Z66 65)⟩,⟨(R u87 Z980 87),(R (R Z5067 u14 14) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1875,Z6214,Z1875,Z1875⟩,⟨(R u49 Z2525 49),Z6978,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3826,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1189 87),(R (R Z5179 u14 14) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2053,Z6434,Z2053,Z2053⟩,⟨Z2772,Z7283,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4274 u32 32) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,(R Z5389 u84 84),Z1388,Z1388⟩,⟨Z2205,Z6725,Z2205,Z2205⟩,⟨Z2884,(R Z7392 u16 16),Z2884,Z2884⟩⟩,⟨⟨Z617,(R Z4858 u29 29),Z617,Z617⟩,⟨Z1659,Z5818,Z1659,Z1659⟩,⟨(R u109 Z2323 109),Z6872,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3246,(R Z7560 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z7835,(R u65 Z127 65)⟩,⟨Z1003,(R (R (R (R Z5116 u14 14) u26 26) u29 29) u78 78),Z1003,Z1003⟩,⟨(R u109 Z1925 109),(R Z6270 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2558 113),Z7022,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3875,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1220,Z5254,Z1220,Z1220⟩,⟨Z2069,Z6476,Z2069,Z2069⟩,⟨Z2815,(R Z7308 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z499,(R Z4576 u32 32),Z499,Z499⟩,⟨(R u60 Z1433 60),(R Z5646 u26 26),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2232 107),(R Z6773 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7417,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z752,(R (R Z4904 u14 14) u78 78),Z752,Z752⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5984,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6905,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3317,Z7612,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R Z7651 u64 64),(R u65 Z19 65)⟩,⟨(R Z825 u78 78),(R Z4943 u84 84),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1782,Z6056,Z1782,Z1782⟩,⟨Z2481,Z6940,Z2481,Z2481⟩⟩,⟨⟨Z185,Z3708,Z185,Z185⟩,⟨(R u22 Z1102 22),(R (R (R Z5140 u14 14) u29 29) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1984,Z6332,Z1984,Z1984⟩,⟨Z2647,Z7078,Z2647,Z2647⟩⟩,⟨⟨(R Z378 u16 16),Z4100,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1301,(R (R Z5343 u26 26) u84 84),Z1301,Z1301⟩,⟨Z2093,Z6612,Z2093,Z2093⟩,⟨Z2846,(R Z7339 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4762 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1517 u94 94),(R (R Z5716 u29 29) u32 32),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6801,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R Z3047 u124 124),Z7470,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,Z7683,(R u1 Z37 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z5032,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1849,Z6120,Z1849,Z1849⟩,⟨(R u113 Z2512 113),Z6965,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1177 87),(R (R Z5161 u14 14) u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,Z6402,Z2018,Z2018⟩,⟨(R u113 Z2714 113),(R Z7176 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z394,(R (R Z4156 u14 14) u78 78),Z394,Z394⟩,⟨(R Z1355 u94 94),(R (R Z5373 u32 32) u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2155,(R Z6698 u64 64),Z2155,Z2155⟩,⟨Z2871,(R Z7377 u16 16),Z2871,Z2871⟩⟩,⟨⟨Z603,(R Z4798 u84 84),Z603,Z603⟩,⟨Z1611,(R Z5769 u32 32),Z1611,Z1611⟩,⟨(R u45 Z2311 45),(R Z6828 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3150 109),Z7505,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R Z7762 u64 64),(R u65 Z70 65)⟩,⟨Z991,(R (R (R (R Z5075 u14 14) u26 26) u78 78) u84 84),Z991,Z991⟩,⟨Z1881,(R Z6234 u16 16),Z1881,Z1881⟩,⟨(R u49 Z2530 49),Z6994,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z315,Z3831,Z315,Z315⟩,⟨(R u87 Z1193 87),(R (R Z5189 u14 14) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2057,Z6442,Z2057,Z2057⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7293 u16 16),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4292 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,(R Z5399 u84 84),Z1395,Z1395⟩,⟨(R u43 Z2214 43),(R Z6732 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2888,(R (R Z7397 u16 16) u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u109 Z657 109),Z4868,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1669,Z5843,Z1669,Z1669⟩,⟨(R u109 Z2327 109),(R Z6880 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3261,Z7568,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R Z7839 u64 64),Z141⟩,⟨Z1007,(R (R (R Z5120 u14 14) u26 26) u78 78),Z1007,Z1007⟩,⟨Z1939,(R Z6278 u16 16),Z1939,Z1939⟩,⟨(R u49 Z2579 49),Z7027,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3881,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1237 87),(R Z5263 u29 29),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2077,Z6486,Z2077,Z2077⟩,⟨Z2819,(R Z7316 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z506 u78 78),Z4628,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1451,(R Z5659 u29 29),Z1451,Z1451⟩,⟨(R u107 Z2236 107),(R Z6777 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2992,(R Z7422 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z772,(R (R (R Z4910 u14 14) u29 29) u78 78),Z772,Z772⟩,⟨Z1743,Z6006,Z1743,Z1743⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6918 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3327,Z7618,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,Z7669,(R u65 Z23 65)⟩,⟨(R Z829 u78 78),(R Z4979 u26 26),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1807,Z6074,Z1807,Z1807⟩,⟨Z2485,Z6944,Z2485,Z2485⟩⟩,⟨⟨(R Z191 u84 84),Z3718,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 (R u22 Z1106 22) 30),(R (R (R Z5144 u14 14) u29 29) u78 78),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1988,(R Z6346 u64 64),Z1988,Z1988⟩,⟨Z2666,Z7108,Z2666,Z2666⟩⟩,⟨⟨Z382,(R (R (R Z4140 u14 14) u26 26) u78 78),Z382,Z382⟩,⟨Z1306,(R (R Z5351 u26 26) u84 84),Z1306,Z1306⟩,⟨Z2097,Z6630,Z2097,Z2097⟩,⟨Z2853,(R Z7345 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z573,(R Z4773 u29 29),Z573,Z573⟩,⟨Z1599,(R Z5737 u29 29),Z1599,Z1599⟩,⟨(R u107 Z2273 107),Z6808,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7476,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,Z7693,(R u1 Z42 1)⟩,⟨(R Z934 u86 86),Z5046,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1858,Z6148,Z1858,Z1858⟩,⟨(R u113 Z2516 113),Z6969,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3773,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1181 87),(R (R Z5167 u14 14) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2044,Z6412,Z2044,Z2044⟩,⟨Z2731,(R (R Z7187 u16 16) u64 64),Z2731,Z2731⟩⟩,⟨⟨Z398,(R (R Z4168 u14 14) u78 78),Z398,Z398⟩,⟨Z1360,(R (R Z5377 u32 32) u84 84),Z1360,Z1360⟩,⟨Z2193,(R Z6712 u64 64),Z2193,Z2193⟩,⟨Z2876,(R Z7383 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z609,(R Z4839 u32 32),Z609,Z609⟩,⟨(R u87 Z1615 87),Z5789,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2315 109),Z6844,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7509,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,Z7821,(R u1 Z91 1)⟩,⟨Z995,(R (R (R Z5079 u14 14) u78 78) u84 84),Z995,Z995⟩,⟨Z1886,(R Z6244 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2550 113),Z6998,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3860,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1197 87),(R Z5201 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2061,Z6456,Z2061,Z2061⟩,⟨Z2789,(R Z7299 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z474,(R Z4476 u32 32),Z474,Z474⟩,⟨Z1409,(R Z5597 u26 26),Z1409,Z1409⟩,⟨(R u43 Z2223 43),(R Z6747 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2892,Z7404,Z2892,Z2892⟩⟩,⟨⟨(R u109 Z664 109),Z4875,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1673 u94 94),Z5957,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u45 Z2331 45),Z6889,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3299,Z7574,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z160,Z3674,Z7844,Z160⟩,⟨Z1042,(R (R (R Z5126 u14 14) u26 26) u78 78),Z1042,Z1042⟩,⟨Z1959,(R (R Z6289 u16 16) u64 64),Z1959,Z1959⟩,⟨(R u113 Z2604 113),(R Z7033 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z5271 u32 32),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2081,Z6518,Z2081,Z2081⟩,⟨(R u87 Z2823 87),(R Z7325 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z511 u78 78),Z4744,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5666 u32 32),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2240 107),Z6781,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2996 u124 124),Z7428,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z776,(R (R Z4914 u14 14) u78 78),Z776,Z776⟩,⟨Z1756,Z6014,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6925 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3351,Z7625,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,Z7675,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5003 u29 29),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),Z6094,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2496 49),Z6954,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3735,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 (R u22 Z1110 22) 30),(R (R (R Z5150 u14 14) u32 32) u78 78),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1992,Z6354,Z1992,Z1992⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7117 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z386,(R (R Z4144 u14 14) u78 78),Z386,Z386⟩,⟨Z1341,(R Z5356 u84 84),Z1341,Z1341⟩,⟨Z2101,Z6660,Z2101,Z2101⟩,⟨(R Z2862 u64 64),(R Z7356 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4788 u29 29) u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1603 87),(R Z5753 u32 32),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2299 45),Z6814,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7483,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,Z7748,(R u65 Z62 65)⟩,⟨(R Z959 u23 23),(R (R (R Z5062 u14 14) u29 29) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1863,(R Z6170 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2520 113),Z6974,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3799,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1185 87),(R (R Z5173 u14 14) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2049,Z6426,Z2049,Z2049⟩,⟨(R u62 (R u22 Z2749 22) 62),(R Z7226 u64 64),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨Z402,(R (R Z4186 u14 14) u78 78),Z402,Z402⟩,⟨Z1371,(R Z5383 u84 84),Z1371,Z1371⟩,⟨Z2201,Z6717,Z2201,Z2201⟩,⟨Z2880,(R (R Z7387 u16 16) u64 64),Z2880,Z2880⟩⟩,⟨⟨Z613,(R (R Z4849 u29 29) u32 32),Z613,Z613⟩,⟨Z1621,Z5797,Z1621,Z1621⟩,⟨(R u109 Z2319 109),(R Z6868 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3238,(R Z7530 u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R Z7829 u64 64),(R u65 Z117 65)⟩,⟨Z999,(R (R (R Z5083 u14 14) u78 78) u84 84),Z999,Z999⟩,⟨Z1890,(R Z6254 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2554 113),(R Z7015 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3866,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1201,(R Z5240 u26 26),Z1201,Z1201⟩,⟨Z2065,Z6469,Z2065,Z2065⟩,⟨Z2795,(R Z7303 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4540 u29 29),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1413,(R Z5618 u26 26),Z1413,Z1413⟩,⟨(R u107 Z2227 107),(R Z6765 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),Z7408,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4884,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1677 u94 94),Z5976,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6900 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7592,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z164,Z3682,(R Z7850 u64 64),Z164⟩,⟨(R u87 Z1084 87),(R (R Z5130 u14 14) u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1972,Z6298,Z1972,Z1972⟩,⟨(R u113 Z2616 113),(R Z7056 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z4016,Z360,Z360⟩,⟨Z1283,Z5293,Z1283,Z1283⟩,⟨Z2085,Z6545,Z2085,Z2085⟩,⟨Z2830,(R Z7330 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1506,Z5688,Z1506,Z1506⟩,⟨(R u43 Z2244 43),Z6788,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7432,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z811,(R (R Z4920 u14 14) u78 78),Z811,Z811⟩,⟨Z1771,(R Z6038 u16 16),Z1771,Z1771⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6929 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3375,(R Z7629 u64 64),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3394,Z7648,(R u1 Z9 1)⟩,⟨Z822,(R Z4940 u84 84),Z822,Z822⟩,⟨Z1779,Z6050,Z1779,Z1779⟩,⟨Z2478,Z6934,Z2478,Z2478⟩⟩,⟨⟨Z178,Z3691,Z178,Z178⟩,⟨(R u22 Z1099 22),(R (R Z5137 u14 14) u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1981,Z6320,Z1981,Z1981⟩,⟨(R u60 Z2639 60),(R (R Z7067 u16 16) u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z372,(R Z4084 u32 32),Z372,Z372⟩,⟨Z1292,Z5309,Z1292,Z1292⟩,⟨Z2090,(R Z6566 u64 64),Z2090,Z2090⟩,⟨Z2841,(R Z7336 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4759 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1514 u94 94),(R (R Z5711 u29 29) u32 32),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2249 43),Z6794,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3042 107),Z7464,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z7680,(R u65 Z34 65)⟩,⟨Z883,Z5023,Z883,Z883⟩,⟨Z1838,Z6112,Z1838,Z1838⟩,⟨(R u113 Z2509 113),Z6961,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3760,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 (R u22 Z1115 22) 30),(R (R Z5157 u14 14) u78 78),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z2006,Z6386,Z2006,Z2006⟩,⟨(R u113 Z2708 113),(R Z7172 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z391,(R (R (R Z4150 u14 14) u32 32) u78 78),Z391,Z391⟩,⟨Z1349,(R (R (R Z5363 u29 29) u32 32) u84 84),Z1349,Z1349⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6686 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2868,(R Z7371 u16 16),Z2868,Z2868⟩⟩,⟨⟨Z597,(R Z4793 u84 84),Z597,Z597⟩,⟨Z1608,(R Z5761 u32 32),Z1608,Z1608⟩,⟨(R u45 Z2308 45),Z6824,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3143 109),Z7489,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,Z7757,(R u65 Z67 65)⟩,⟨(R u87 Z981 87),(R (R Z5068 u14 14) u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1876,Z6218,Z1876,Z1876⟩,⟨(R u49 Z2526 49),Z6979,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3828,Z300,Z300⟩,⟨(R u87 Z1190 87),(R (R Z5182 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,Z6436,Z2054,Z2054⟩,⟨(R Z2781 u126 126),(R Z7286 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4278 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1391,(R Z5392 u84 84),Z1391,Z1391⟩,⟨Z2206,Z6726,Z2206,Z2206⟩,⟨Z2885,(R Z7393 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z618,(R Z4859 u32 32),Z618,Z618⟩,⟨Z1660,Z5819,Z1660,Z1660⟩,⟨(R u109 Z2324 109),(R Z6873 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3248,(R Z7563 u64 64),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R Z7836 u64 64),(R u65 Z128 65)⟩,⟨Z1004,(R (R (R (R Z5117 u14 14) u26 26) u32 32) u78 78),Z1004,Z1004⟩,⟨(R u109 Z1930 109),(R Z6272 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2574,Z7023,Z2574,Z2574⟩⟩,⟨⟨(R u87 Z340 87),Z3876,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1226 u23 23) u32 32),Z5257,(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨Z2070,Z6478,Z2070,Z2070⟩,⟨Z2816,(R Z7310 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z500,(R Z4588 u32 32),Z500,Z500⟩,⟨Z1440,(R (R Z5653 u29 29) u32 32),Z1440,Z1440⟩,⟨(R u107 Z2233 107),(R Z6774 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7418,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z755,(R (R (R Z4905 u14 14) u78 78) u84 84),Z755,Z755⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5990,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6913,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3318,Z7613,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z7663,(R u65 Z20 65)⟩,⟨(R Z826 u78 78),(R Z4946 u84 84),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1784,Z6058,Z1784,Z1784⟩,⟨Z2482,Z6941,Z2482,Z2482⟩⟩,⟨⟨(R Z188 u84 84),Z3712,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R (R (R Z5141 u14 14) u29 29) u78 78),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1985,Z6334,Z1985,Z1985⟩,⟨(R u60 Z2648 60),(R Z7081 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4124 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1302,(R (R Z5346 u26 26) u84 84),Z1302,Z1302⟩,⟨Z2094,Z6616,Z2094,Z2094⟩,⟨Z2847,(R Z7340 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4763 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1518,(R Z5728 u29 29),Z1518,Z1518⟩,⟨(R u107 Z2269 107),Z6802,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u60 Z3061 60),(R Z7473 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R Z7684 u64 64),(R u1 Z38 1)⟩,⟨(R (R Z931 u84 84) u86 86),Z5036,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1850,Z6124,Z1850,Z1850⟩,⟨(R u113 Z2513 113),Z6966,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3764,Z244,Z244⟩,⟨(R u87 Z1178 87),(R (R Z5164 u14 14) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2020,Z6404,Z2020,Z2020⟩,⟨(R u113 Z2720 113),(R Z7183 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,(R (R Z4160 u14 14) u78 78),Z395,Z395⟩,⟨(R Z1356 u94 94),(R (R Z5374 u32 32) u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2175,(R Z6700 u64 64),Z2175,Z2175⟩,⟨Z2873,(R Z7379 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z604,(R Z4833 u26 26),Z604,Z604⟩,⟨(R u87 Z1612 87),(R Z5770 u32 32),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2312 45),Z6833,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3151 109),Z7506,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,(R Z7765 u64 64),(R u65 Z71 65)⟩,⟨Z992,(R (R (R Z5076 u14 14) u78 78) u84 84),Z992,Z992⟩,⟨Z1882,(R Z6236 u16 16),Z1882,Z1882⟩,⟨(R u49 Z2531 49),Z6995,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z318,Z3854,Z318,Z318⟩,⟨(R u87 Z1194 87),(R (R Z5195 u26 26) u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2058,(R Z6446 u64 64),Z2058,Z2058⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7294 u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z455,(R Z4294 u84 84),Z455,Z455⟩,⟨Z1397,(R Z5402 u84 84),Z1397,Z1397⟩,⟨(R u43 Z2216 43),Z6733,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2889,Z7398,Z2889,Z2889⟩⟩,⟨⟨(R u109 Z659 109),Z4869,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1670,Z5846,Z1670,Z1670⟩,⟨(R u109 Z2328 109),(R Z6883 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3262,Z7571,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z149,Z3656,(R Z7841 u64 64),Z149⟩,⟨Z1008,(R (R (R Z5121 u14 14) u26 26) u78 78),Z1008,Z1008⟩,⟨Z1943,(R Z6280 u16 16),Z1943,Z1943⟩,⟨(R u49 Z2588 49),(R Z7030 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3882,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1247,(R Z5264 u29 29),Z1247,Z1247⟩,⟨Z2078,Z6488,Z2078,Z2078⟩,⟨(R u87 Z2820 87),(R Z7318 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4733 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5663 u32 32),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u107 Z2237 107),(R (R Z6778 u16 16) u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7424,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z773,(R (R (R Z4911 u14 14) u32 32) u78 78),Z773,Z773⟩,⟨Z1744,Z6008,Z1744,Z1744⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3328,Z7619,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3436,(R Z7672 u64 64),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4986 u26 26),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),Z6078,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2486,(R Z6945 u64 64),Z2486,Z2486⟩⟩,⟨⟨(R Z192 u84 84),Z3719,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u22 Z1107 22),(R (R (R Z5147 u14 14) u29 29) u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1989,(R Z6348 u64 64),Z1989,Z1989⟩,⟨(R Z2675 u124 124),Z7112,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z383,(R (R Z4141 u14 14) u78 78),Z383,Z383⟩,⟨Z1335,(R (R Z5352 u29 29) u84 84),Z1335,Z1335⟩,⟨Z2098,Z6638,Z2098,Z2098⟩,⟨Z2856,(R Z7347 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z579,Z4783,Z579,Z579⟩,⟨(R u87 Z1600 87),(R Z5743 u29 29),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2275 107),Z6811,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7478 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R Z7726 u64 64),(R u1 Z43 1)⟩,⟨Z936,(R (R (R Z5057 u14 14) u78 78) u84 84),Z936,Z936⟩,⟨Z1859,Z6156,Z1859,Z1859⟩,⟨(R u113 Z2517 113),(R Z6970 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z277,Z3774,Z277,Z277⟩,⟨(R u87 Z1182 87),(R (R Z5168 u14 14) u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2046,Z6418,Z2046,Z2046⟩,⟨Z2734,Z7190,Z2734,Z2734⟩⟩,⟨⟨Z399,(R (R Z4172 u14 14) u78 78),Z399,Z399⟩,⟨Z1361,(R (R Z5378 u32 32) u84 84),Z1361,Z1361⟩,⟨Z2197,Z6713,Z2197,Z2197⟩,⟨Z2877,(R Z7384 u16 16),Z2877,Z2877⟩⟩,⟨⟨Z610,Z4844,Z610,Z610⟩,⟨(R u87 Z1616 87),Z5791,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2316 109),(R Z6847 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R Z7511 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R Z7822 u64 64),(R u1 Z100 1)⟩,⟨Z996,(R (R (R Z5080 u14 14) u78 78) u84 84),Z996,Z996⟩,⟨Z1887,(R Z6246 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2551 113),Z6999,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z328,Z3861,Z328,Z328⟩,⟨(R u87 Z1198 87),(R Z5204 u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2062,Z6464,Z2062,Z2062⟩,⟨Z2790,(R Z7300 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4516 u29 29) u32 32),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1410,(R (R Z5609 u26 26) u32 32),Z1410,Z1410⟩,⟨(R u43 Z2224 43),Z6758,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),Z7405,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z665 u78 78),Z4876,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1674 u94 94),(R Z5966 u16 16),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6891,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3300,Z7575,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z161,Z3677,(R Z7845 u64 64),Z161⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R (R Z5127 u14 14) u29 29) u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1962,(R (R Z6290 u16 16) u64 64),Z1962,Z1962⟩,⟨(R u113 Z2605 113),(R Z7035 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,(R (R Z3980 u14 14) u78 78),Z356,Z356⟩,⟨(R Z1278 u26 26),Z5279,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2082,(R Z6532 u64 64),Z2082,Z2082⟩,⟨Z2827,(R Z7326 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z512,Z4746,Z512,Z512⟩,⟨Z1503,(R Z5667 u32 32),Z1503,Z1503⟩,⟨(R u107 Z2241 107),Z6783,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2997 u126 126),Z7429,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z808,(R (R Z4915 u14 14) u78 78),Z808,Z808⟩,⟨Z1768,(R Z6028 u64 64),Z1768,Z1768⟩,⟨Z2435,(R Z6926 u16 16),Z2435,Z2435⟩,⟨Z3352,(R Z7626 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3463,Z7676,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5012 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R Z6098 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2505 49),Z6955,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1111 22),(R (R (R Z5151 u14 14) u32 32) u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1993,Z6356,Z1993,Z1993⟩,⟨(R (R Z2679 u84 84) u124 124),Z7133,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z387,(R (R (R Z4145 u14 14) u29 29) u78 78),Z387,Z387⟩,⟨Z1342,(R Z5357 u84 84),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6664,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2864 u64 64),(R Z7357 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4789 u32 32) u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1604,(R Z5754 u32 32),Z1604,Z1604⟩,⟨(R u45 Z2300 45),(R Z6817 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,Z7484,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,Z7750,(R u65 Z63 65)⟩,⟨Z960,(R (R (R Z5063 u14 14) u32 32) u78 78),Z960,Z960⟩,⟨Z1866,Z6182,Z1866,Z1866⟩,⟨(R u113 Z2521 113),Z6975,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3800,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1186 87),(R (R Z5174 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,Z6428,Z2050,Z2050⟩,⟨(R u22 Z2750 22),Z7233,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z403,(R (R Z4188 u14 14) u78 78),Z403,Z403⟩,⟨Z1384,(R Z5384 u84 84),Z1384,Z1384⟩,⟨Z2202,Z6718,Z2202,Z2202⟩,⟨Z2881,(R Z7388 u16 16),Z2881,Z2881⟩⟩,⟨⟨Z614,(R Z4852 u29 29),Z614,Z614⟩,⟨Z1656,Z5798,Z1656,Z1656⟩,⟨(R u109 Z2320 109),Z6869,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3239,Z7552,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R Z7831 u64 64),(R u65 Z118 65)⟩,⟨Z1000,(R (R (R Z5084 u14 14) u78 78) u84 84),Z1000,Z1000⟩,⟨(R u45 Z1892 45),(R Z6256 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2555 113),Z7016,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z333,Z3868,Z333,Z333⟩,⟨(R u22 Z1213 22),(R Z5242 u26 26),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2066,Z6470,Z2066,Z2066⟩,⟨Z2801,(R Z7304 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z488,(R Z4552 u29 29),Z488,Z488⟩,⟨Z1421,(R Z5620 u26 26),Z1421,Z1421⟩,⟨(R u107 Z2228 107),(R Z6766 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),(R Z7410 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4885,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5978,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),(R Z6901 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7593,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z165,Z3683,(R Z7851 u64 64),Z165⟩,⟨(R Z1093 u86 86),(R (R Z5131 u14 14) u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1973,Z6300,Z1973,Z1973⟩,⟨(R u113 Z2617 113),(R Z7061 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z363,Z4020,Z363,Z363⟩,⟨Z1284,Z5299,Z1284,Z1284⟩,⟨Z2086,Z6550,Z2086,Z2086⟩,⟨(R u87 Z2831 87),(R (R Z7331 u16 16) u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4755 u14 14) u26 26) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1507,Z5692,Z1507,Z1507⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6789,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7433 u64 64),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z812,(R Z4924 u26 26),Z812,Z812⟩,⟨Z1772,(R Z6040 u16 16),Z1772,Z1772⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6930 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3385,(R Z7632 u64 64),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3395,Z7649,(R u1 Z16 1)⟩,⟨Z823,(R (R Z4941 u29 29) u84 84),Z823,Z823⟩,⟨Z1780,Z6052,Z1780,Z1780⟩,⟨Z2479,Z6936,Z2479,Z2479⟩⟩,⟨⟨Z180,Z3694,Z180,Z180⟩,⟨(R u30 (R u22 Z1100 22) 30),(R (R (R (R Z5138 u14 14) u29 29) u32 32) u78 78),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1982,Z6324,Z1982,Z1982⟩,⟨(R u60 Z2645 60),Z7069,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4088,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1293,(R (R Z5340 u26 26) u84 84),Z1293,Z1293⟩,⟨Z2091,(R Z6568 u64 64),Z2091,Z2091⟩,⟨Z2843,(R Z7337 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4760 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1515 u94 94),(R (R Z5712 u29 29) u32 32),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6796,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u107 Z3044 107),Z7468,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R Z7681 u64 64),Z35⟩,⟨(R Z907 u26 26),Z5024,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1840,Z6116,Z1840,Z1840⟩,⟨(R u113 Z2510 113),Z6963,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1175 87),(R (R Z5159 u14 14) u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2008,Z6392,Z2008,Z2008⟩,⟨(R u113 Z2712 113),(R Z7173 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z392,(R (R (R Z4151 u14 14) u32 32) u78 78),Z392,Z392⟩,⟨Z1353,(R (R Z5367 u29 29) u84 84),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6688 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,(R Z7373 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z599,(R Z4794 u84 84),Z599,Z599⟩,⟨(R u87 Z1609 87),(R Z5763 u32 32),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2309 45),Z6825,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3145 109),(R Z7500 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R Z7758 u64 64),(R u65 Z68 65)⟩,⟨(R Z986 u84 84),(R (R Z5069 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1877,(R Z6230 u64 64),Z1877,Z1877⟩,⟨(R u49 Z2528 49),Z6980,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z305,Z3829,Z305,Z305⟩,⟨(R u87 Z1191 87),(R (R Z5183 u14 14) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2055,Z6438,Z2055,Z2055⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7289 u64 64),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4280 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5393 u84 84),Z1393,Z1393⟩,⟨(R u43 Z2212 43),Z6727,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2886,(R (R Z7394 u16 16) u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u45 Z631 45),(R Z4861 u32 32),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1661,Z5828,Z1661,Z1661⟩,⟨(R u109 Z2325 109),Z6874,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R Z7566 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z7837,(R u65 Z130 65)⟩,⟨Z1005,(R (R (R Z5118 u14 14) u26 26) u78 78),Z1005,Z1005⟩,⟨(R u109 Z1931 109),(R Z6274 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2576 49),Z7025,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3878,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1235 87),(R (R Z5258 u29 29) u32 32),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2072,Z6480,Z2072,Z2072⟩,⟨(R u87 Z2817 87),(R Z7314 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z501,Z4592,Z501,Z501⟩,⟨Z1442,(R Z5656 u29 29),Z1442,Z1442⟩,⟨(R u107 Z2234 107),(R Z6775 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7419,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z758,(R (R (R Z4908 u14 14) u26 26) u78 78),Z758,Z758⟩,⟨Z1731,Z5992,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6916 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3322,Z7614,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7667,(R u65 Z21 65)⟩,⟨(R Z827 u78 78),(R Z4947 u84 84),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1789 43),Z6062,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2483,Z6942,Z2483,Z2483⟩⟩,⟨⟨Z189,Z3713,Z189,Z189⟩,⟨(R u30 (R u22 Z1104 22) 30),(R (R (R Z5142 u14 14) u29 29) u78 78),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1986,Z6336,Z1986,Z1986⟩,⟨Z2651,Z7095,Z2651,Z2651⟩⟩,⟨⟨Z380,(R (R (R Z4128 u14 14) u78 78) u84 84),Z380,Z380⟩,⟨Z1304,(R (R Z5347 u26 26) u84 84),Z1304,Z1304⟩,⟨Z2095,Z6620,Z2095,Z2095⟩,⟨Z2850,(R Z7341 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z559,(R (R Z4764 u14 14) u78 78),Z559,Z559⟩,⟨Z1572,(R Z5733 u29 29),Z1572,Z1572⟩,⟨(R u107 Z2270 107),(R Z6805 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u60 Z3067 60),Z7474,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R Z7686 u64 64),(R u1 Z39 1)⟩,⟨(R (R Z932 u84 84) u86 86),Z5042,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1853,Z6132,Z1853,Z1853⟩,⟨(R u113 Z2514 113),Z6967,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3765,Z247,Z247⟩,⟨(R u87 Z1179 87),(R (R Z5165 u14 14) u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2021,Z6406,Z2021,Z2021⟩,⟨(R u113 Z2725 113),(R Z7184 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z396,(R (R Z4164 u14 14) u78 78),Z396,Z396⟩,⟨(R Z1358 u94 94),(R (R Z5375 u32 32) u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2176,(R Z6708 u64 64),Z2176,Z2176⟩,⟨Z2874,(R Z7381 u16 16),Z2874,Z2874⟩⟩,⟨⟨Z605,(R Z4837 u26 26),Z605,Z605⟩,⟨(R u87 Z1613 87),(R Z5774 u32 32),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2313 109),Z6842,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3153 u126 126),Z7507,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z87,Z3572,(R Z7767 u64 64),Z87⟩,⟨Z993,(R (R (R (R Z5077 u14 14) u29 29) u78 78) u84 84),Z993,Z993⟩,⟨Z1884,(R Z6240 u16 16),Z1884,Z1884⟩,⟨(R u49 Z2532 49),Z6996,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3858,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1195 87),(R (R Z5198 u32 32) u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2059,(R Z6448 u64 64),Z2059,Z2059⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7295 u16 16),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z459,(R (R Z4426 u26 26) u29 29),Z459,Z459⟩,⟨Z1407,(R Z5414 u84 84),Z1407,Z1407⟩,⟨(R u43 Z2219 43),Z6736,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2890,Z7399,Z2890,Z2890⟩⟩,⟨⟨(R u109 Z660 109),Z4871,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1671,Z5954,Z1671,Z1671⟩,⟨Z2329,(R Z6885 u16 16),Z2329,Z2329⟩,⟨Z3263,Z7572,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z158,Z3671,(R Z7842 u64 64),Z158⟩,⟨Z1009,(R (R (R Z5122 u14 14) u26 26) u78 78),Z1009,Z1009⟩,⟨Z1955,(R Z6284 u16 16),Z1955,Z1955⟩,⟨(R u113 Z2602 113),Z7031,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z348,Z3883,Z348,Z348⟩,⟨(R (R Z1253 u84 84) u86 86),(R Z5267 u29 29),(R (R Z1253 u84 84) u86 86),(R (R Z1253 u84 84) u86 86)⟩,⟨Z2079,(R Z6490 u64 64),Z2079,Z2079⟩,⟨Z2821,(R (R Z7319 u16 16) u64 64),Z2821,Z2821⟩⟩,⟨⟨(R Z508 u78 78),(R Z4741 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5664 u32 32),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u107 Z2238 107),Z6779,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7426,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z774,(R (R Z4912 u14 14) u78 78),Z774,Z774⟩,⟨Z1754,Z6010,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6920 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3337,(R Z7622 u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7673,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4992 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),Z6080,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2490 49),Z6947,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3722,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u22 Z1108 22),(R (R (R Z5148 u14 14) u32 32) u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1990,Z6350,Z1990,Z1990⟩,⟨(R (R Z2676 u84 84) u124 124),Z7114,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z384,(R (R Z4142 u14 14) u78 78),Z384,Z384⟩,⟨Z1336,(R (R Z5353 u32 32) u84 84),Z1336,Z1336⟩,⟨Z2099,(R Z6650 u64 64),Z2099,Z2099⟩,⟨Z2859,(R Z7349 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4786 u26 26) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1601,(R Z5746 u29 29),Z1601,Z1601⟩,⟨(R u107 Z2277 107),Z6812,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u60 Z3076 60),Z7479,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,(R Z7729 u64 64),(R u1 Z44 1)⟩,⟨(R Z957 u23 23),(R (R (R Z5060 u14 14) u26 26) u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1861,Z6160,Z1861,Z1861⟩,⟨(R u113 Z2518 113),Z6971,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z286,Z3793,Z286,Z286⟩,⟨(R u87 Z1183 87),(R (R Z5171 u14 14) u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2047,Z6420,Z2047,Z2047⟩,⟨Z2746,(R Z7201 u64 64),Z2746,Z2746⟩⟩,⟨⟨Z400,(R (R Z4174 u14 14) u78 78),Z400,Z400⟩,⟨Z1362,(R (R Z5381 u32 32) u84 84),Z1362,Z1362⟩,⟨Z2198,(R Z6715 u16 16),Z2198,Z2198⟩,⟨Z2878,(R Z7385 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z611,Z4845,Z611,Z611⟩,⟨Z1617,Z5792,Z1617,Z1617⟩,⟨(R u109 Z2317 109),Z6857,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3232 u64 64),Z7526,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z7823,(R u65 Z115 65)⟩,⟨Z997,(R (R (R Z5081 u14 14) u78 78) u84 84),Z997,Z997⟩,⟨Z1888,(R Z6248 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2552 113),(R Z7000 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3862,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1199 87),(R Z5207 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2063,Z6466,Z2063,Z2063⟩,⟨Z2792,(R Z7301 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R Z483 u26 26),(R Z4532 u29 29),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1411,(R (R Z5610 u26 26) u32 32),Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R Z6763 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),Z7406,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,Z4878,Z724,Z724⟩,⟨(R Z1675 u94 94),(R Z5968 u16 16),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u45 Z2334 45),Z6895,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3310,Z7576,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z162,Z3679,(R Z7847 u64 64),Z162⟩,⟨(R u87 Z1082 87),(R (R (R Z5128 u14 14) u32 32) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1964,(R (R Z6292 u16 16) u64 64),Z1964,Z1964⟩,⟨(R u113 Z2612 113),(R Z7036 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,(R Z3986 u84 84),Z357,Z357⟩,⟨(R (R Z1279 u26 26) u29 29),Z5281,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2083,Z6540,Z2083,Z2083⟩,⟨(R u87 Z2828 87),(R Z7327 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4750,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1504,(R Z5668 u32 32),Z1504,Z1504⟩,⟨Z2242,Z6786,Z2242,Z2242⟩,⟨(R (R Z2998 u124 124) u126 126),Z7430,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z809,(R (R Z4916 u14 14) u78 78),Z809,Z809⟩,⟨Z1769,Z6032,Z1769,Z1769⟩,⟨(R Z2456 u64 64),(R Z6927 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3357,Z7627,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3464,(R Z7677 u64 64),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5013 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),(R Z6100 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2506 113),(R Z6958 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3756,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 (R u22 Z1112 22) 30),(R (R (R Z5152 u14 14) u32 32) u78 78),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1994,Z6364,Z1994,Z1994⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7136 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z388,(R (R (R Z4146 u14 14) u29 29) u78 78),Z388,Z388⟩,⟨Z1343,(R Z5358 u84 84),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6672 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2865 u64 64),(R Z7358 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4790 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1605,(R Z5755 u32 32),Z1605,Z1605⟩,⟨(R u45 Z2301 45),Z6819,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7485 u64 64),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3522,(R Z7753 u64 64),(R u65 Z64 65)⟩,⟨(R Z962 u23 23),(R (R Z5064 u14 14) u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1867,Z6186,Z1867,Z1867⟩,⟨Z2522,Z6976,Z2522,Z2522⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3823,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1187 87),(R (R Z5177 u14 14) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,Z6430,Z2051,Z2051⟩,⟨(R u62 (R u22 Z2754 22) 62),Z7234,(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨Z404,(R Z4216 u32 32),Z404,Z404⟩,⟨Z1385,(R Z5385 u84 84),Z1385,Z1385⟩,⟨Z2203,Z6719,Z2203,Z2203⟩,⟨Z2882,(R Z7390 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z615,(R Z4854 u29 29),Z615,Z615⟩,⟨Z1657,Z5801,Z1657,Z1657⟩,⟨(R u109 Z2321 109),Z6870,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3241,Z7553,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,Z7833,(R u65 Z125 65)⟩,⟨Z1001,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1001,Z1001⟩,⟨(R u109 Z1918 109),(R Z6264 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2556 113),Z7018,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3873,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u22 Z1214 22),Z5251,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2067,Z6472,Z2067,Z2067⟩,⟨Z2804,(R Z7305 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z489,(R Z4568 u32 32),Z489,Z489⟩,⟨(R u60 Z1422 60),(R Z5621 u26 26),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2229 107),(R Z6767 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,Z7411,Z2942,Z2942⟩⟩,⟨⟨(R Z748 u16 16),Z4894,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5980,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2357 109),Z6902,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3315 u124 124),(R Z7596 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨Z172,Z3684,(R Z7852 u64 64),Z172⟩,⟨(R u22 Z1096 22),(R (R Z5132 u14 14) u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1975,Z6302,Z1975,Z1975⟩,⟨Z2626,(R Z7062 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z365,Z4036,Z365,Z365⟩,⟨Z1286,Z5302,Z1286,Z1286⟩,⟨Z2087,Z6552,Z2087,Z2087⟩,⟨(R u87 Z2833 87),(R Z7332 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4756 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1509,Z5698,Z1509,Z1509⟩,⟨(R u43 Z2246 43),Z6790,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3018 43),Z7448,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z813,(R Z4926 u29 29),Z813,Z813⟩,⟨Z1774,Z6042,Z1774,Z1774⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6931 u16 16) u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3388,Z7639,Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38214 ok38214)
