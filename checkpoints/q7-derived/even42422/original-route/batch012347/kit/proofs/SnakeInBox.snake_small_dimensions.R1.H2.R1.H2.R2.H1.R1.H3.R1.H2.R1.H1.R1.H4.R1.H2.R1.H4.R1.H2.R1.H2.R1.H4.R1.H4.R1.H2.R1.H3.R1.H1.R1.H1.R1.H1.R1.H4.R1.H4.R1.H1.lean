import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s12729 : Store4 := (N (N (N (N (L 69253 95803 16524545476812 27699223616) (L 27824824975 11547632700262408 65918651 12253577372680) (L 41760403 126681 204131 15965777612842) (L 14641550861 7931769028452512 27690310686 14641550861)) (N (L 43330181 33325 17487022116046 15348101308424) (L 21647137417 8317833031813260 211225 23657996296) (L 7824008820896910 45593 213375 8315216164049956) (L 12117892221068 61196997 33327476766 12117892221068)) (N (L 8713 34275686071 8813030826419378 15348108648484) (L 55913107 21274129 197939 22048425996) (L 45435525 114397 32250060816 8317004481071152) (L 32258742416 64868007 95290 32258742416)) (N (L 53302923 28642216581 66973367 58555454) (L 19244814706696 6128983214411523140 216399 11291507836948) (L 27544073 47701 25809682456 27544073) (L 93751 62773995 33344778336 93751))) (N (N (L 75399 8471209515 16524543891628 32265789516) (L 14175577117830 54368971 13449173378055230 5851894024521736) (L 49100427 126663 199029 46219312) (L 14642600461 24342023425124 34132786206 14642600461)) (N (L 37556871 8740695583 32409246441 58527752) (L 28097979021 14919441995 218393 6202638773266444) (L 25946308241 56994457 20438855696 23665336356) (L 16241464264844 62245541 25817546806 16241464264844)) (N (L 10464723799172 17480567059614 64349909 58542116) (L 14588969297028 32405562063 219447 6908250365648908) (L 60386471 113307 25002275856 31184703536) (L 49114803 31777385 34141699136 49114803)) (N (L 20208141 30655220356 25854794584152 64077428) (L 19253271211016 8600134121530564 210263 22855832596) (L 25009673866 58043085 25004373016 25009673866) (L 50163367 65920747 34156379256 50163367))) (N (N (L 9710085 13081846043802 34288819943 34145369166) (L 2285640201 10354461197 17557085600958 22047377416) (L 81439 111193 215971 51462212) (L 28596749 120551 7261196016713758 28596749)) (N (L 39657095 17062196791 32408720081 58533908) (L 7330465535301768 32132404879 210207 11428944694284) (L 30249665177 63069 20438855696 8174891259944998) (L 29655601 29150759 32260022326 29655601)) (N (L 20438913670 42966744112 17075377129684 58543142) (L 14433815 32401365649 222127 8316999649232908) (L 12865061 128715 8951006083193872 32795322416) (L 16655125669522 33483510501 30118821966 16655125669522)) (N (L 14038137640068 40519 128635 5780425768183816) (L 42283669 45591 215387 12116681580580) (L 31455794826 48671 27420301336 31455794826) (L 93849 61707947 27696602166 93849))) (N (N (L 51712645 17205014647962 34288291535 21510536712) (L 21647138445 28105345677 205711 8174474916549640) (L 25677872791 23374361 199555 64045172) (L 23264578189 30724709 8739764289181726 23264578189)) (N (L 52252295 34276212411 16593399685296 31197053032) (L 76309 107089 218399 15964430192652) (L 7894515137982608 63051 25002275856 26351274026) (L 32397157037 61198023 25818595386 32397157037)) (N (L 44898955 25953919136 66974455 58549298) (L 48049811 124627 212301 31712139276) (L 27550247 113245 6766277536267288 8390129521055848) (L 125605 33349030628 34145369166 125605)) (N (L 73231 27560457 66975475 11291504691208) (L 79387 6165082517612825622 218465 43073572) (L 11818533 114335 34131213336 11818533) (L 127681 31871310509 34140126266 127681)))) (N (N (N (L 71301 15492651 16524545476780 8458843629594688) (L 27824823947 11547632702884872 130687 13490527963144) (L 41760395 111255 209251 16240655521834) (L 12868133 15491736383648 28495620126 12868133)) (N (L 51718789 97855 17486886587598 15349980363784) (L 23794621065 8318658068976780 213273 26342361096) (L 7824008820894862 31765017 215423 22860026916) (L 16241464267940 61196965 34132786206 16241464267940)) (N (L 12809 34275686047 125557 15349987703844) (L 40184453 29663821 205107 6204150601765900) (L 60119717 113363 73744 26352846896) (L 32262677136 60657319 34140126266 32262677136)) (N (L 72205 30791797381 64868023 60931688) (L 9857674860046344 6128138514200037396 211285 11428946791444) (L 27550217 47693 32252157976 27550217) (L 10915272581735446 65919723 114784 10915272581735446))) (N (N (L 75403 25684698795 122479 33339535436) (L 14177456430730 61709003 6885977045520137278 6203737748031496) (L 13837 102039 211321 46743602) (L 11815437 118501 8738252460682270 11815437)) (N (L 39654023 17062723127 32409244369 58529804) (L 28097979017 6020685853485732934 220441 8313701114325004) (L 30241275537 65389273 6554757911556112 8319476771639332) (L 90673 64342725 27428165686 90673)) (N (L 10464723799172 17480567057566 65399525 15348109172774) (L 77335 30253883025 211265 8315625259687948) (L 60378758 128735 25807585296 8601228238968880) (L 48064147 57961 28507678796 48064147)) (N (L 27552717445 30657317508 25854794059864 11013942417416) (L 19253271209992 7755433910044820 214359 8315626333429780) (L 31455795371 49759 7190826466705432 31455795371) (L 50163351 62772939 130174 50163351))) (N (N (L 37032581 17205419664554 32409243343 33348972656) (L 6581132813 5984586550283113540 17557083503806 6203875186985992) (L 10069194215795726 25473621 217465 60899432) (L 23801976485 124647 7472302250819614 23801976485)) (N (L 43851399 17062196767 32408720049 29973626916) (L 13380115 32132402831 213279 11703822603276) (L 30249665169 47643 21244165136 23665860646) (L 29647377 27037223 33333768246 29647377)) (N (L 20438913668 50691761 33354359 15972895346736) (L 40185491 32405562001 213321 26343409676) (L 10242569 104091 28491950096 31993683006) (L 91813 17074703682788 32266313806 91813)) (N (L 14041896524426 60661447 33355379 5850794512885768) (L 40184457 60999 211297 14315704852516) (L 88621 115423 27688737816 88621) (L 127671 121453 33333768246 127671))) (N (N (L 39131781 8809174868251802 17487022118118 14521856968712) (L 21647138441 31864494733 209815 6697143594672136) (L 25677346447 31769177 213919 6203878945082404) (L 31855040165 28625445 27421874206 31855040165)) (N (L 6977933276680327 25954184863 16593398636720 32002359406) (L 6564371 21274189 220447 42014732) (L 15418974875792 38427 27418204176 8389846321647658) (L 32392960657 61197991 27429214266 32392960657)) (N (L 44899979 100933 65400551 15350799829054) (L 41758343 108179 216397 32785885196) (L 27545097 25475669 21246262296 27545097) (L 125589 29153899 30120394836 125589)) (N (L 10611335695 27566601 66975467 11428943645704) (L 15899 111315 220075 43597862) (L 14641550885 24202299619416 24469072926 14641550885) (L 127641 32408717997 7262025213843520 127641)))) (N (N (N (L 75397 15492635 16524545464492 28504533056) (L 27824823943 11547632702883848 13449173917031518 16376746007560) (L 49102491 126675 211313 44646442) (L 12868109 15491736379552 32253730846 12868109)) (N (L 51726981 8740697631 15195757161 15971274248200) (L 23798817421 8318657665534092 214297 8319473013542920) (L 7824008685366414 59093717 217471 8174890991509540) (L 16241464267916 64346853 88108 16241464267916)) (N (L 20573393543 13219823971486 25579782202468 15971281588260) (L 55915157 29663761 210231 8315212942824460) (L 30646815364 113355 34129116176 27963465776) (L 21035958691346 119401 28504533056 21035958691346)) (N (L 11805197 30657321157 127609 61980268) (L 19253271211028 6128983214411523092 212309 12116141563924) (L 25144153739 59095765 77848 25144153739) (L 10915272581729302 62248651 122992 10915272581729302))) (N (N (L 19632032900 25684694683 17075330639 34144844876) (L 14177456430726 53843595 34291441343 8174062599686152) (L 10765 126615 213369 49889342) (L 28596773 120549 24469072926 28596773)) (N (L 43848327 17062723103 32409244337 29972569102) (L 28097987217 6020121941324106766 212253 19900934156) (L 30249665183 59093657 7469551592681488 8389845516341284) (L 29647405 64342693 27696602166 29647405)) (N (L 19363335300 98881 65399509 15349988228134) (L 8139287 32405562061 215361 8597100238495756) (L 30917873286 114331 8739762410133520 31721576496) (L 49112723 62057 32265789516 49112723)) (N (L 27560059533 15696548432516 65399529 11014210853896) (L 40185481 8600134121530516 210267 23661142036) (L 31452124810 48719 7261195211407384 31452124810) (L 8668436843023510 62772907 25012237366 8668436843023510))) (N (N (L 39129733 17205419664538 34288819919 34154282096) (L 9573450028423176 5984022775292528652 17556546632894 8174200038640648) (L 10069198377858070 45653 219513 16386952846444) (L 23801976461 124651 8457464676646942 23801976461)) (N (L 52240007 17062194719 32408707761 29974151206) (L 13383187 8389164252632262 215327 12116139466764) (L 13215790084240 42571 21244165136 8315629286219818) (L 15183667729 62771943 93238 15183667729)) (N (L 37558923 50691745 31780407 46179888) (L 41759383 43603 216393 8390117173024780) (L 27545125 128667 33323806736 8319482677219408) (L 91797 32273452260 33340059726 91797)) (N (L 14041895736452 30924181126 33355371 6202638236395528) (L 42283657 36375 213345 15964972306468) (L 12868139 114383 32252157976 12868139) (L 65367705 15195216429 34139077686 65367705))) (N (N (L 43326085 33339 16524813913294 15346490689544) (L 23798817423 8318658068976836 222127 8174887233413128) (L 7821947101064334 25473561 210303 8174203796737060) (L 31855040141 30722629 27690310686 31855040141)) (N (L 6562313 34276212383 16593130201264 114336) (L 22295061 15187877453 198949 5992632050796556) (L 84517 63003 27686640656 31720003626) (L 32397157009 62770887 28502960186 32397157009)) (N (L 53288587 22321733 66973427 15972899016766) (L 48053911 109141 210255 23659569166) (L 12864009 49757 24467500056 12864009) (L 64309909 32300651 108628 64309909)) (N (L 21378702987 11547632702884932 66975419 11703821554696) (L 30235 114393 221537 12117486886954) (L 11818509 30255981217 25005945886 11818509) (L 65372825 32408705709 8458293873776704 65372825)))) (N (N (N (L 71303 32273971 16317982808236 27702369356) (L 10877042234502 20748875 13449173917023294 42012680) (L 49100435 108183 218023 16241460828208) (L 28598829 15491735330976 80926 28598829)) (N (L 6907426824589445 17062723131 12955629020815408 15972884860936) (L 28093784717 8318658068973708 217369 32784836616) (L 30241275545 65385173 219519 8315628480913444) (L 16241060825228 62245573 25012237366 16241060825228)) (N (L 20573393541 17480567059638 65399539 15972892200996) (L 55913093 30253883085 214327 22853735436) (L 47795846 128733 24465402896 8319478382252080) (L 21043475932690 31777385 98368 21043475932690)) (N (L 20193805 28507736708 25854794590296 62504558) (L 9857674860046344 32940337861 217429 42018836) (L 31590275755 59095757 24467500056 31590275755) (L 50163379 62248619 127096 50163379))) (N (N (L 9705989 33738815147 34288819947 32266313806) (L 74257 16108059989642 17557085609182 8314800089090056) (L 19528686249996 8670640303869078 214393 14319999819844) (L 14641547789 124645 7190827272011806 14641547789)) (N (L 52236935 8471211551 32409232049 15349983509524) (L 7330465535302796 32132931215 215325 11291505739788) (L 30241272465 65385113 8736188997316624 31718430756) (L 17064465 60132005 30112530486 17064465)) (N (L 20437077124 17071665 64342741 15972892725286) (L 14430743 30253882001 219457 23659044876) (L 30917873286 128723 27418204176 31990012976) (L 63796915 33483510503 104524 63796915)) (N (L 11839114384516 101959 17144231350488 11015016163336) (L 21649238665 61017 212315 11704364717092) (L 16105367230090 65119 25809682456 16105367230090) (L 98999 65918635 27428165686 98999))) (N (N (L 43324037 17205419660442 34288293583 21510530568) (L 9575653213215752 31864494789 8989227831901374 22315813896) (L 10069198377856014 31765077 221561 61948012) (L 31856089771 32542149860 25811255326 31856089771)) (N (L 43855495 25954186911 32407659185 29980442686) (L 7400970914441363 7825252091006094 217375 14315162738700) (L 15418974878872 63059 24465402896 23666909226) (L 25950509713 64869095 34139077686 25950509713)) (N (L 40704651 50684577 33353271 58548272) (L 41758355 109267 221513 8601223407130636) (L 12865033 8811378329097370 34129116176 8390126299830352) (L 84629 33349030630 105550 84629)) (N (L 14041896524420 27561541 33355323 19899885576) (L 7610840062175368 60951 215393 16239850215460) (L 6588487181 130783 33325903896 6588487181) (L 98969 32408721069 27429214266 98969))) (N (N (L 51714693 30253 17487022118094 14523467587592) (L 28093784719 7754883078391948 216337 8315624722817032) (L 7824008820896918 62041 211867 6204153822991396) (L 31855037069 62247653 8742238190362654 31855037069)) (N (L 6562313 25684700831 30729779 15346766466084) (L 40184467 29663823 208165 8314800625960972) (L 20079520532996 6237280849675981850 28491950096 32793749546) (L 25816291472 62770855 30113579066 25816291472)) (N (L 44906123 30791801541 66973415 16797532743742) (L 78361 15725791765 215375 27954552846) (L 27550245 24422989 25004373016 27550245) (L 32795871380 29152843 34146942036 32795871380)) (N (L 21378702983 11546532114892808 65922747 12116138418184) (L 15482395 111303 197987 13491876431914) (L 28596779 15491736383696 25811255326 28596779) (L 33336421528 31869737645 27430787136 33336421528)))))
set_option maxRecDepth 524288 in
private def p12729 : Prog := (q (q (q (packedGroup 6 0x3b0cf560714d1b143855528fcf923e5818e1344a3701184d128ccf561714a232068555287c742132405f017861d283c6ca1bf42271b68225280c6d63ec48971b5889527fc6d63f149fb0ab8d19156c6da15645cb16a85c9170c5aa170490f1b7890d08bc6e208b490b1b78909245c6de24545571b6855526dca0e26d493f283893d17cca2217c49e32888a1d275ca3627549db28f89d9277ca3227747132808711277c9fe1c4467f278867d276c9da19f49d7277867d17cc9d617c41ff23b81fe3fb49f7068822b1b88229244c6de244495322a8ec1220c6ee254408f099808d16dc6ee3b545b316c888105bc5b605b470b1b987091c1c6e61c147031b987011bfc6e61bf45d716b85d527cc0ae3ad456f1ba856d1c3c6e61c3456b1ba856924bc6ee24b491f1bb891d249c6ee24942471bc824508ec6f208e423f1bc823d090c6f209049231bb892124ac6ee24a49b311f8fe926ac8ba3e646771bc8ec9092c6f20924227089867615649a71448545254c8be3d245031e68501252c6f23de452b1b98fb913fc4e214a84fe26989b1235c9ca13e45ef1b58f6227c89ee27d8a2228a894a40645d31b589f9140c5ae02186463cd85ee17981d2253895228389f626a8a2a14088d612d8886174502f03e80fe006501b19180861e6901940ac1aa3b146f71b586f53cdc5ae191879a3cd88d217a8a2628a8a0e27d89aa254850207084b605c85d53cdc646021879a0748f36234502709388c1408c6e206682293cfcf3e128501f05c8f953ebcfae070501b40181d1405c8d22858a3b28f86de28e890d3d4c8ee1b7846222b890d177c6ba23b81fa1198f5217885de3b34fc31b982563f0501322a88d1171c5aa171500f1b987061bf900b16982693d6c17a3d64f431b88f41401c5ee2344efb1e68ef9400c4e21414fe71b18fe53fcc362128496311688a61b8819a1918ff22584fff1ae81f625dc6e225d4ffb06681c93aec6e211a8eb9120c6ee12049bb2cf894d22dca3e26e41d71b9824e1968705070c1d617881c11e7c8b61e788dd3fdc6ee22c89213f3c6323f34ff328f8996285894212888d20b181d1176c5ae1764fef1198ecf1b78ecd257c6c6033894a257821d060c18e06080193fac6f206e820a0924fe7033821d3f8c5121ab49632588a3a08a867a2434ecf3b382293d9c68e1a48429230c6f23d9448312088c13d0c22a3d084a1157c55e045408f1b98fc1022c08e0228019262ca3e2624fdf3dc8a153f6c4e2274ca3e27485f13f5c8ba22f872d3dac67a3da49c328389c13f4c07e0744fcf05e81c93f2c47212c4fc718d86ba1bd4fc316987093b1c6f21218ec5176c18a1764fbf18f878e2344c7720f8c753eec6ce16686fd3edc07e0714f2b1bc846e3b149fb1ae8f61225c9962678a3e27d896227c889608a49a316b8f2925dcf6206689fa08a89a225d498f288898d3ecc6ba18e8f620728faf27b8fab28889493cfcf3e28e4fa71bb847a08f86aa2484fa323d88f21cb4f9f00580e93e6c5b223c88813e5c5ae1764f9316b85d13e3c9f627c4f8b2568945029ced207240a302880020294f471e88f450a6c76a1cf8299225c5e21bd488f22388961cb4f870e484213e0c39210a4f7f20788221cb4f531b786f62798a3e2588a3a3d44f7b08180fa08e4f5b18c85aa3d64f772798f7328f8a393dbc6de22b84562434f6b1b788ae11a890d3d9c47e06e8ec53d8c63a1bd4f5f1b8844a07f8229142c50a272c9ca269ca362694f5b17281ca3d5c9ca28d89453d4c22a17b890d3d3c6ee11c89213d2c76a2474f4722c86ee1e7872e23d881e247497327d8971256ca362564f432588f3f28f8995204c6e62044f3b19181d11e1c7861e0861d230c8fa230892101cc78601c4f3728a8f3327d895125ec0b203740ef260897902fc0be1ab40e7039800603b4f2f1f382d53bcc5fe1808ef13cac6ca1764f270ca8f2302c82d13c7c4a60e1429b21487a901cc0720a64f1b1f088053c5c21208380193c4c20e10a4f0f1d48805260ca322604957074893b24e8955281c6a215149371da87a9159c71224d8a0513ac06a159877a13a498720087cb1f187ca1ab438b1f382d9059c1660e2493324c89853c2c04a1d784d1153c04a1d784d5150c54e1a285413c1c04a1d78289008c736008827d3c0c7e203082dd3bfc7da0b648131b2864a1c0480b202871a204411b28f8961045c11600381193bec8a62348ef71288a1e28889993bcc6e61be891e1a885692cfca0e26a47b31e5879a2cf47af1ec87161eb4eef1b985ae192861d346c2b20a88d193bac6e619587053b9c6e6163851215b4ee31f688393b7c90223f872d1f5c20600647d31f587d21ab4edb28d89c9257ca22257452b14385293b5c8fa24948431f682e120fc8421c8883d3b4c96228f89413b3c90e25c89f629344271f886ad108c4261aa84213b2c1ae08082493afc6e207d8ebd3b1c20a08f4ec319188cd3afc4523ae46b71b586261ad86f53aec1a208a4eb700d80e1) (packedGroup 6 0x528c7900cccae03b83e60fd82720cb81e232482ba31480260168092050803103bc2720cb829612683720e480ee0ff416707a81650dcc69a1a586ee1bc90b610a432f0a581e2007869a1a5803a0e9828a414843109cc01e3288cae0a882ae0ac8c923148272331429712686ee1bc84920a58cc10a7c03a40c4297126844909fc74600e828909bc7760a441e331e849a1b986f209b8c56078821a31842731d1802e0a241eb07a8c4e0ae8c8d07ac2be09f403331982a20af8c6a00c8c71059cc8231082c232940ef32b8c7a32481ea0ae8c5100cc776016829d007c16600780ee09c869a1a586ee1b986f21a085fa0e983b20eb8f960a5842a3e08c9a32f8c5e0ab82b23118cba00c8cb616f8b062de8bbe1778bb50a5c6ee1bc829509cc6ee1bc82920a3877601683a609c8297430849509cc69a1a5844d059c3de42b40ef00780ee0078ca205982920a387760168272323827f0b18c3909cc2be0ae8c9d059c3de0f481661128c860af82ba32e8296311401f0dc8cae1ba86ee1bc801e20f885a0dd827212590aa0f4832643142731b986f209f83e205982721128c6d09fc77e2a08cba32682b642e40232068bad007ccce0078cc211281662a0401f0b986ee1bc849612490aa10383c20f484020c9832e0ca8ca23248cca0088cb2315876200787b61cd83b609f8cd225f887e15943731ba86ee1198cae0dc84ae31d477f1df82912a0c6ee1bc8bd62c3866b11a8b69119c3de0fc8cae1ba86f20db837212b811631686ea1b986f22a08bb22068b022e88b5a19a8ba9019c0660a3444f10a8f8231182c632e444b11286ee1bc8b9211981661134a831ba86f22a08b0a03d8ba5113c44e2bf84562bd444f116846a2d4444b1bb86f21128b861168af9112c6ee1bc844a1138b113e0c6ee1bc908a2c490b22db41671a686963e040ef0a88c91008ccb23328c6200880ee05950c73288c920aa8cc5327c2920a387760168c4d325c05a0a3429701687760a54c7f32590c631f82be32750c70ac82a23234c973208ca60aa8c95430c4aa31e440f1bb86f21058491102c40a10350bf1148b6d42bc6e631e86f242b44671bb86f22dc8afe1198b9142ec6e61bc8c6e31181ea09c50b70f4849542ac6ee1bc90aa12550b31178b8542bc3e209b50ab42a84912ecc6ea1bb86f22c48bb203d8a89422c6f242247f31fc872d42ac69a1a5839210c4d271968705209c7c220044e720984e615a40331d080321354d131cf874a23742e30b582e202c835125bc96e0af82b20b18d1125bc96e0b082aa3494d8336090a925bc96e34550ab39483163674d830c1830a36050a72a080ce2e650a300a809d427cd760c58df135fcd7e0be83163904d7f36282f235f50730018016064505b000801206441df077809140cc7520a24e5f16386fd359cd660bc8d5d0c4ce523608312397430335d8e2e0c08e09104c4123824e371f682d525bc2b638d4967249892a22f8fa1254c0b203846e31c6883919ac1a222a863611a907241686f5072c9e23ea81c9156c96e270896a1b880f613885f219a85591f4d032259467319286ca1c141cb19181ca254455719c8555072c7d2072502f1a3869210b47d700d803e17541b7080902e080824609081b61f5509b3f589293d3c8fa3d3501f11b84b13e9c6a214e420308081ae08f4f6300980e12c5c19e2c54a2306d8f61212c58614384e22884527161850e212852527dc6ce27d40a705e863207d80a52a8caa21c186021818fa52a8c6921a3847a407847a24846db1b786da2a84fdb1b68fd941bc6ce41b4f5b1b0819e3d6509707d902127dc59e1c240a706880a627d41c713881c5424c8aa2298be9423c6061c1508b4228af61198b4d422c46211a8af91dcc19a0299021071c07e071476f1dc876e18750870bc830639b508306781c941fc4ba171507b00182d92c5c19a2c5507716487090cec33a0e2505302c905141cc6661988ecd41bc59a1c2506b181823d3f7cfde3d4506701e81c1025c006025506300e80dd3c3c7ce3c34a0305e8a01417c0b20b6505b3ee89e5415c61a09249931f880c20b64973264898e25c8f6b2918f69414c71a0b64e873a185be376504f1d384d13aec1f63ae504b07d8229411cf8e1bd504302a80dd346c4e2346503f135874e151503b1e6901140dc8b224744db1d784d940cc95a087450b0678fcd089c4ba1af850a17141c706680f60718faa089501f186823d406c6a215250071218fef23e89213fac53a00f84d53f1cf560704fbb0468f723dacf6a3ae4a0f1928a0d272c8a624247270828249170c726228439727285c106cc1b20e549bf02d8efd089c96a26f82253ecc8a624347d3221901d158c7d2158851d3e6c19e0744f7b1d28805273c6561c349b719586fd149c4ba171852626d89cd235c6be12e88d61714f6306b80193d2c23a082848d0e5c39605b47571d584d13cdc51215a440f10389d928cc6c605e8fce12e8a313b5c742134484b21285553b2cfaa27886464018fcd)) (q (packedGroup 6 0x194c6ce194474316581d90e5c62a12e85761388395011ca0e26683721d080463b5859a1ea442710984352e1c0aa3ad4a833e28fcd1f9c6ee1df87561a79035133c046133477307d86322a042f70678fd1089c08605e8225076c25e2e1414707d8771026c6724028a0d00bc2fe0bd8dde1f982e600b8e0209f830100bc02e33e82f637782e63c184f237f402f00b830e37e402f0bd8dde0b9802e1f983020518099015c0560768091026c09a03742f70bd8e0931ecdde0bf8ded31dc5be3884c730c682f23814c6f0be83163774c6b0be8e092a6c0ca0348a99319c0e635d8e120bb8e09318c72a20340e70b980e5083c25e083444b11288d5317c25623041cb06781c918dc63611940a711480a5171c17a17149c71168ffd18dc9c622d8635316c8b23fb4c570998ee92efc6ca192889a0dc8bbe28f45cb1b085c9314c00e038421f1b0817a0874c4f22c9005311c89a1764c431db87a930ec0f204a496f3ea896d2efc7422374bb722c8a423ba492f0a4877e24b461705e808618546f73eb86f528ec1f628e40af02b80e12ecc85a3de4bab121820a23e842d0edc3b60dc47ef02881a5197cf161fb44eb19788b206a86f20938d261a1868e1a4861e40d84ea08e4ba722c8929136c0861364ba31d084d52e1c65a1c3486f21b87ad150c7fa150409b00380060264b132c48dca37082a23714b132c4821a3574b130868d6a0a88d61025c00e0254b0735f83220bf8d79235c6423f44723047807e23546530988d25185cfc611944931658491104ce1a1048e150a9c2a60ae8e65004c0120058111178c7220d4405b0168755141c0060444313185831102ec0ba415444b17885ea141443311282c610c45db19485d91f7c3e209a46170c1831a0c58d950f2c8ae0f242d71f782d5091c24e06a8f4a09144930408492095868a1a4856e1858239091c1aa09382452c0c8fa24744ff1058841033c0ce13f4aff16989cd124c256124446718a846528cc63228c44ff15d84fd07ac57a07a4afb0688af924cc9322224afb22b8ecd242c90a20588751bac6ea3f844c313085d52bdc7ae0a54aa714582d9172c17a172437f0df8921267d0462674aa322990152a0c17a1dc4a5b10e8abd069cd0e37c82a637d417f05f81a5290c68e2484a1b0868d7526ec7fa0dd83510f0c91e0f08f7d25fc74e1d28f9125dc1ce26e9001258c036064482b1a38995083c20e2e347e33d98f9518fc58625f449718f903908bc19a0688acd088caa612e8a9d083c7e208b890612682221168495069c20e06947e308b83e22588ac90d8d03e14f42b725d8a8508bc43a20a8a1a07d82b608b8a3a2da422f0d8865a1f8870e15c85922da8a8608b8bad28ec4520688f410adcb6a2b28ebe0ad89690d8c3622f24a1b2e089df1208bd524cc9de284482b2f1882a24c44971258e1924cc9fe279811a3af8b6922ac55a3ff482b0f88bd62b289fe279811a0668f5e1208b8103dcbae03d8a850adc19a0ad47d719687e11a6c7d6038466724c882a164868a1a3856a184891d18dc576346414318d845a229819a1a6814227986663b345631b3858e1588f3512fc4be0dc466719986f5156c4522da422f03d863e22a8452068855a08b49fb3848d0e0ae8df1275c4822da47e3169870d0adc8aa11482b519ec45a19e41233678d420488db919ec8a619e85e21f844cb1d384c9265c48a24844d33c2899613447e33bd88cd147c7e214749a31e38449266c64a26849971d3834525fc6be1e3907e0778eda1798a1a3ef471319287d61c449770da8bc925bc99a128493320a859241d8ef21bf42b72788faa263844a3ce82b60f2492f22f892d043c05204344db0208a59012c04a13648d70288d0d13ec4fa29048a314384e217c867d1d5c28e0a4806e1e1471319289a21d581e111cc4721c487051e9c7ce20047231cf87a61c88801216c71a1ca88a1209c6ee3c080b21ab88f60b747ef0b2842d1f1c74a22845df0f183ca0e3876617747b725a8f691ddce6e0c18e4507fc8a607f476311c85b51cdc7ee1cb47131808fed07fc19a07f47030008006043469b0468f721a6467b229845a1288f42265867a28e469b1168fb219e90211a5c646234468339382f239a41a70e681a517ecd9a16f8d51069c1a605b44fb16a86be27543970e584f9177c9321c4456709082461a4908d158c5fe1c045271b78f72274866e3ec4493165870217f860615b86a608e44671af907d113c6463f4422718a8225077c62a235402b00a81dd112c64640444331918f99106c6ce397440f02d82d1078c64a07843d30968aa10f0c39e26a437f22f88ba3e88f7e24940bb1ab80ba158437319286ca3e4433b19586ce1c1429725b829627e8e3a0ae8d2909ec27a0c68d7d0cbc41a1ab429725b8d3a39282a6398427320988021f1891d07ac4e21b1864212e817a17188d627188b614941e31b285d5059c5d23dd8f51050c66219e897503bc6463f79011016c26e059403302c8339007c032078849a007837e) (packedGroup 6 0x1d9887e18c86de1b085aa172888a23a8a1224589821ef838e05a867d029caca02987762f583ea0da8b6a115896e14243eb1b786c216a8a622a38632142819e3d6845622b86b5029c73602983ea1dd8bd61898c922b2462718980a63178b0d094cc1a1018af1029c3f61dd8bd62da8bca1dd86261ee82520298ac91eec8ae115849200889122918faa1428ac9094c8ae11586de1b085aa2ad86320678f5a09486b725089462628f722748eda0f283c624389121d9887e1ee85c9189c3e62f186261ad89ee3ea83f62da82522b247f31ff87f122dc24e40a47771dd8bcd228c6c23f38f56149485304088be3b845b712185b5212d006121861a1c948433e890351ddc3f61dd4837220869e1db47d71b887a91ddc7761e9cc4e1cd479310e8b7d1e1c59e04947772c387362b280a6275473710e8b8101fc45601f471309584411a9c43a2de427b09e808625589ad198c9520d145fb0008c5109cc8b234482710bdcfaa0bd45c71a886a610a45471558872151851219845831608dbd151c87a14e85fa151437f171837d1bdc79203b46db09989f5198c516211453314c8351128c45618e86da128866226744431108ec502ec8fa08286f2121900602e85b51b6cf3e3db46d30d4834225f87a51afc0c20cb46833c8831118fcf0a0ee427b190808609e40230088bd507bc65a09381aa07b41e3078853228342fb18e86f503ac0ea0be8e6d18ac77642182ea3944623188862a0ba830e390462b39382fe38f46230c1831a1a0439b0e68f110b7c0b20b7456b15a89be264856d183d07a0a2455721c876a21e421f07d819a2a0821d0bec2fa36740eb0ba830a363401715582ea0c3830a362400b005800a03a402f00b8e05037c01600280dd17ec03e2e845c31c585c116cc3ee028439f0e785b117ac17a2578fcd177c8fa10d40bb18280b9044c37228d899902dc0b604445d72278f95171c8f223d8f7e42643db1e183d9163c68e1c1450f08c84890b1c0861e5850d0afc58e1448fea26942bb0b182be0ae8c490b1cc360b18c89168c73e21887a9162c15a1bf455715583220bf8d85155cd960be8e69107c7161c688350cbc41e0cb454317e8d910e5c6be0e541c719081c5149c632171451f0cd8f0d041c8b2041429f0cf829d030c0c2147452317a85dd0f0c8fa0f0450f1908975141c62e18f44fb2298525139c0da26e44db1b28711130c6d2130440f3a18ea1090c69241a4207103824208182d1133c25e1f541c716081c511ec65a09a447722d8f72155446721a870d110c61a40143bb3e483ba175443316f8d59102c02e38344070678a310fec6ce0958ee90edc8b22c0427b1e59001094c17a420423b1108b4908dc26619c421b0ed81e1070c5a2036854106bc1e20ee8371064c27a2c1416f1958529059cc7231e41271b386fd042c7f61cd410719588dd02ac4aa059847a2f584762da80aa2f281063d481260678a463ea810a0948c862a141270418f5229189e222b8fbe2b283fa2f3410b19c8bb9041c46e2e040ab02a846e10c825211b80aa29c84fa096808219c8b7a41b8b7611d8b4e067817a02bc62a3b0846502ac4fa096906e094846e11d84a60fb80a202a9076164868a1a4870e13985fe181829215b856a041810a2108c662d280ae04983a60a0816e00641270d188520a540af0eb8eb60d040ab13e825a09483ee02884a619c906e11d847a02a869208182361c184da188850e02b8cfe33689f20498cd502bc4da028821a02b80020a3858902ac4fa09682520fb80a2129867241b847611e86f202a823a181860e06b87061d584da1ac819216280a233f8cf608680b210183a6141419305c84ce06483aa00d8aca2e78cd630b8c320708d0634089421488409162c4da028821a038803a13680a233f8cf6141c2a233c40ab13e825a09483ee028867241b847611e84da141858a02a8219162c58a0444507004905a1418191162c67200080a241680e2136821b335821a337440733e840634044db02084da2948632143ca6e2a28a5229f8a761b68a7a06788ee22b81fa16a86c222844fb12a816711b81662e044330fb8abd059c3ee0fc847611e8bc62b284320598b6910ccb6e2f484a610c425311e8bd611b8b820fc88ee272858a094847611184fa2d78bc2129819e3d486462918aa226383ca0ac8e1113ec8ee1b7825211d8492212906e19c8b6a2eb8b9e2ee8f5214381fa13e484b12488ee272825211d8bce2f284463ec8a4629289e227089f6289884a2688b55289c9a22d649cb0fb8ac9162c3f22f384a616283ee0948aca10cc5d227b8e122788faa10c458b11d858a0fc8b65162c3ee11d8aba11e8b6e11b8b4e23b84463ec8a4e3e385d101fc19e01f864225b81d1155c4e215f881a15589c9112c07e1e3858a3ef8a2628a8b3e3cc844924cc83e3a745cb17285c61ce8931321c17a3214c9f1698811068c1a225c83c9326c0363e78191324c45a1dc4c8f164870d2bfc2562bf4c871908fb5235ced22354c830668a31))) (q (q (packedGroup 6 0x41841a312b8385062c68e28141831a3901905fc74624d413704d87623c9416b2478b020b540f703d8b0d050c14e1a386fd04fc5961f5413b182869e24741371f6832a417412b07990a1040c70e090870903fc71e1ca880503ec71e31840bb2ba87ea2b8409b11a8af9022c0122dc404f0048b8d007c0122e4401b2b0801308e816a04a801206a817e0078bd61208735004c73605a812a006801212680ba2798f7206a86ba1b5817e06f808a0e4847e08289b2230842a09d88e204e813e040813220f804e1278fb23a9802230a404f3678caa24c8e8a08580222768552307401b1cd801a1208169006c12a06a817e0068bd6007c1422c3401b10e816a04a801212680ba27b89e22798f7206a817e06f801a22986961e28b820e4847e08289b2230842a09d88e20dd813e242401b10e816a04a801e004849a02e89ea3b689ee06a86ba05f81be2fc801a2ee817a3b2818a13c82f9006c1ba16b839208289b2230847e10a827604e8f663e188fe04f810203f80fa04d813206d81821fd833606c809a0ef801a173804d05fcaca0f8816b04a80ba27b89e206a84962da412b0048bc5022c442212900616d8baa214827501fc57e1e381c9004c07e022845a075877200483e22b2401301f808a11681aa004849a04a820e2ee87722b38a3a06887b627888a618b82b2234412b2da808a28e835e2a1402b4168029022c07e241849a04a817e0978b0e0f8824603f808a05a820105fc12a2a18b0e05f90261cd417f06a80122ee862e01f8b6a115835e3be416b05f848d04ac12a0048bba06a862e01f8b0e2b28492095843a2eb8b822308b6a115850a067894213884f904ac0122ee81ee2a18b0e2b281ba05e843a2e089b211f839203c835e3d985c6419807a251894e2568eda24f818a05a812e04a84b63f98572031853e2e741ef06a80122ee862e01f88a62b28b6a115850a067894224e84fa2288a2e13b88d1030c7722b2407f1cd81aa01f81ee126820e07c407f01f89de07d81d6156822e08a896a3ea8aca06a862e05e8ff901fc24e01f80c1093c07e2ab8b46317807e0758aae2d1825627d825107cc07e2a141ef01f8bd6030ca861c48b0d01fc35e1cd807e2f58482030407f2f587362c3848222d807e12683fd075c0122ee41cb206884e11d8a09068c46a068418f23f839d062c6c214940bb27f81a901fc8ca01f40a7179852101ac6ca19283520d180b21a6401319c80a600481d62a180ba02986ca176888606a806a0d7867902ec0a60938b0d029c1aa2b286ca192850101ac06a2f5409b02988c60f6406b00486ca19285ae126852a18f809a09385da062889e22484da01a83e23df848a199852a1b986be2c088be08e810a0d3409b0048666192852a126809a02e873501ac64a1b285d60df40132f28012093825e01a818e0da80c22c3418f29a8a8e0ad8a39030ca3a2da406b004849a093825e1f740131cd806a0048bca2b281aa2f588a611240bb08288fa12180c101aca8628386ca1928786056814e18f806a20283122d2406b1b2864a1b440131b2849a063826a02e848608288fa1b285ae01a86ea004418f09589d62b286ca19281aa072896a3af8b0d030c6ca16b86e61ab80c210b406b1b986ca16b820a23e86ae145851a121864a0638a22006872601a8eee3f5889e12f41d70978c9d063c18e13041b7155887221187da240843506ac07e2f340cf0f58c41029cede109872d01fc0a606a807e1b28c4501fc1aa029807e226899a06383721b286561268672283826a1e1814e056863e413835208e40a70f983f606a807e02981d62f180ce06d8ac9033c0ce075c49a22c864e22683e6237879e1e88fa20f08995074cf1600682ca17740a70fd80a506dc9c642f8ffd033cab62c681d22d140a701f8bc62c383e607d86ba22a8aea2b384522258ff101fc0a606d81ee1cd8bba1b281d62ee81f21b2889a0dc84b601f816e26d85922a18aca2e78bae02086421b180cd01fc3e62b282b62a1807e2da4013004867507bc2ae07b838e0f183f60748a590e3c7920abc3f606d849a09d88c22da81ee2f181d22b241f33138bd506dc0a60ab81b609581f106dcbba09586f22bf86561b2820a0fe824a20485ae124889a18f8a3e0dc84c606d86be08e84d2054834d0abc38e0fd8ac9074c5d227b8faa279898a18e845606784a20f282ae074438f07b8bc60f9838e0678b690e3cb6a17489ee3ea863a07489e6262845612882ae0f2424b16b897e26141f319c86a507bc7a62f541ab0298bb9061c7ca201416b07c821630e8249022c25e06a894a022801a06181ed029cbce0fd838e0fa8a5a0f98776029840205b843a05a440305b82510facaca0f98402029838e05b8776094816b05a86162f7416b1b7863216a8169094c2522fa438f0e383c70f98b690e3caca0678a022f140a71cd83f602942bf1b382bd029c3e6100877616a80a630a8aea2d886de18c816b11588ae142819e3d689422518faa228898a3dc89d23b6873a0f183ca) (packedGroup 6 0x23a88e6285817617c88ce2348732029402300880aa0de8bc9008c0aa0de8266000802227d8809008c0aa0de811a20f80022d280ba1eb807e16786ce00887963ac831a0bf8e5a39d8f0626482ad01fc0ba02a837a046883e0d582660008b4a00880d238a87ea305807e30340bb02e80aa0de811a20f82662738156008808634240bb02a837a046883e0d582660fb80022d28ae60088af201f8aee0ce880a02e8121034cc2230680221fa80d1048c0d22b8411b00080aa0de82661658236046880a27384922ee83ee2d287ae0488b9a2b18c822c241232e7879616187ea3aa411b158841e3c682bd02ac9ca08d8bba09984b2111877202a8b0d043c7961e68c25042c10a0c1831a3a3410b395830e3924103000905d03cc0023608b49017c0020178b4903bc0122c740e310380e20bb8db610c8da5038ce7e37485be39c40db0758bb9030cdf20bc8e0902bc0020148b49027c3461888b49024c7161b8407b1a38fa5005c0160d28b4901bc06e39b82fe3a640770d381922d240730998fc901bc2ea0c38e7900bc40a0ba802d01acd6a0c18d5d019c31225e8621017c682188405b3c183b9015cc6e359405337c8e2e0c78d7500fc1f61f49095003c5861e58225000c3f2003823a08d8bba099836e00083de00f805205e86da12c84461dc80aa2c580ae2cc405300f83ee2bb403f18b83de09982360db89ca05e803e02386da16984b21a381e61c38446180877201490920158bde2c681ee1248be1015c5aa06780ae2cd808612481ce3038fda250405305e83d2199891e20581f22cd403f272817a0f783ee099836e00f80520158b621418bdd015c19e02b8055014c59e036815e058805204a809e0a080662c4405730686f6304403f05e82660f489f612c84461dc8b1a2cd819e02b4003003823a08d8bba0f783ee00086da2b4817a2f6819e02b8bed00ac7ae038400f000823a003835612984ae19c8bba0fb83de0fc802a0f4856600f80f22b2817a01e9066253893e04b8572040402b2e08b0e09e80c1003c3f20f7802a08e80020fb803e2e081fa2f5800e2f98aee0678056309805a0968b422358eb9016c67241b8bba17a8c15015c3ee2bb807a118836601584aa16c8d35015c5b233f400f0fb8bd6015864607f800e2c6825a06f40572b38f5229189e2125400f0038f5100fcaae2a38aaa2988a921e680ed00ac3de08e80020fb8b820f48b0e09e8a8608b904a25a8faa2b2844e2f3400f0bd8a45000c00208e825a3ca860611b800e1c18f6640b832a0ea824d003c00208e825a40740030f7823a00082362ee89ca0db82663f28bd62c3866a1dc40030f783f200a823a01b826212b84aa1b980022ee85ae1928a0e09d875614a806a02888620a5400300a800e08e806e09884ae16e803e01780020eb83b201280a201c807a3538d4616f8ced000c05e08e806e12b800e00a85ba00f826216c807201e805a0a4877e09b828e1e0887601d80021be8055016c05a34882a234b407329985ba0668222228405f08e806e0988ac9016cd420a98e5100fc59a1fe86ce151402b01b823a098803e2ee800e12b84aa01c809201e817a016805e350802a376405f0d98b0a429821d016c6ce02887ae01682960178ced024c23a098803e2ee84ae024810a046810e325828e01985fa048411b0eb83b2012840d043ce6639482a60aa8d423a480963d885e1042c26212b84aa1b380a21eb805a350822a03840930d98ac501dc2ba30f407301c8a5100fc4ae12a823a1b9864a1b28a0e086827601d803e01a8212092407714b853101cc17a18c8a6a3fe89420468a8a3ae8a6d016c3a615385c60168421003c23a01b826212a84ae23e8fee24b800e0e6860222f88ba01c852a0df810a0a1835201a80c62588f622ee80762b2817a01e8ce233a82a23394077298821e29a407301b84aa08e826212b8fee18088fa24988be184861a0e6800e24b807215780a21eb80760a583a60a081d101cc6fe1a28f6640b83a63b8856e0438af501bc3f208e806e0eb83b219c8bba15381d501bc06e12985b227e406f08e83ee12c807201b805e1fb40730e98326108406f08e86722ee806e0a3800219c8292170871613581d501bc5b2069405f0a4828e01c8782416806e3bb405b0cd83321524057016829631f80560178091016cc9601642770eb83b20e987e1003c00e001865d08ec23a2f140e338984ae3a4403f03884c600f82b1038c0e209d874e0acc3420d482ce20042af14e803214f427b1178b6908ec23a01342771988351094c43e2a4424f2868dcd08ec3ee08e42470048c09090c0122ff408b10f808908ec04e0fc8aca2f386ba17b422b0b08e51085c51a2a9420f190827906fc1be1c8420b3758e8216f8e9507ac7960e541cb0048ab22ca81ca07a8b21080c0122d441f318d8b3907bc4ba15d8e1d079ca1e1328879075cdce31d8e31072c0122c940af02180ad034c0d215e8eae0548da906ec0820218a5d06dc7520cf880d06cc2e60b641ab02c8332)) (q (packedGroup 6 0x2e400f22c8a0e19587861bf868e40d8ff61118686273825609981da03c86ee1de8832187819600f8012003804502ec9ce05280761f6888d003c01202e800e1618ad502ec5862e5408b00680f2165815a3ba868e40d86721a18bb6054857222c86561bb84a60ec80763b8877a187819600fc3f600480f20068886195878600f808a2fe8a3202e408b03c801a22186561e1803e0228b962fd817a0b1408b28c8b8900fcac62ee8ad607a8ad9006c0f21958106033803e1a39036220801a04f870d006c03e1a3801a3fd84a611186ca033865603c8786097825602241171dc8b89022c0120118ade302800f1dc800e03b403f00680ce195858a3ba401b04180ce19580f21e1827222c86ee00f892a40d813a111868e0fd8eea1bf8c562ef8256053859601387461ea876e0658012300801a011cb2a2b1877202e401b022801900fc106033865603c878609c803e05f809d00fc10603c817e19580f2033878609c804e00f8bb60508ff500fc10619580f2033878609c804e02c80c601887da1da80461e2844624684fe051883a121874216589ce1bf83be045868a1ac817215b84de004812a2ca803e2b1412b04a80ee2ee800e2ac412b04a8b960878ad504acbba16181dd047c7da1f0809d033c11e04180f219580ce3fd9036220814624d829a05f871a013809e20e80b2105841a3ad83bd033c11e04180f223e88f604a86561a386fe3ba88f623e86aa1a7811e04180f21bb891a12a818604b80cd061c4aa1bb82721cf818616881fe143876d051c0f240d89360a6817e1c68121033c1221228746033412f1bb8232048876e1d1884104acba60a6817e048411f03c8113044868e0688ee9044cf1e3fd40f322c811200480f20f983f22a588b21698afe20a89b5044c3b6208881e063888e3d1810503cc01e03c81120f484ea0f9801a09082461018201044c11e0fc865604490361a383f64034113208881e044885608a89cd044c88e04140f300788b22ef40eb04a84ae000811203a80f21f3814600040f304a84ae04480f104ac12e00087ce04a8752044909d05bc15e000412f000811231a8d75044c0320008112039837a0a78629044c12e0004103039800103ecd4a0bf8d31032c30200040bf37a831635c40b71d48042057408f1c3870a1808a41020c92a24986021634063000807204b805d014c1d20cb80b5002c1be19c801e000805201885a6008808e133837a1c383de3f2868e180891e066881e02f800a08180820ef83a203e809d020c1b60678879018c06202081be19c801e2ee8a6a2a78c820fb8a61018c1be014801e00083d200880e603284a6018810218184660c0410306f83d20088052007800203980ca129806208f86921c2886a0c0406307c8061032c01e12c811211b81b205b40830fb81be04780a2007800203980820328cd5014c1be19c801e0ec88ca000885a07081c60408051071c00201d809e0de80e5070c0fa1f141bf007800209980e612b81be0ec8d8106fc266007800203984ae0448d8206cc0020168bba01283ae02681771f381471d48129016c00219286ca0164113007807e00587520ec811202fc07e0008bba01283ae03840b707481d602f8145018c00215981ee3ca806202d416f00081be017413338b831a37c41230b8809d046c20a000411704c8b8501cc07200840f706c8001022c57e083407f03a8119013c312048401f03d816e0138aaa013801e004822e03d8a960458a6a01f83de2a3404f1b3808e013401f03d808a1b38aae023801d03dc0f60138117096906d03dc11e1b3859a03d851205d800214a8a0e17f8ee61c0811505dc11e073411705d836103dc0f6047811616685822eb40f704780f5022c0121668a0e1998bba08b817a08d808a0f48bae0718b0d022c24a14a859a07086021b382264018089092c0022e3423707082360008a9508dc52a07086022a58f4e094422f14a865a2b241cf14a865a09a906d070c59a283852a19680122ee86ce0708fc202386022b78b2e0228fee1118771070c1c215381cd07cc592000825a0748c8e17f81f108ac3f609a42271bf847a1c2418f223818d088c2220c3831a345422334f8306347406b088830a01a422301a8316378421b35b831637941ff1bb83ce0f589aa20d81fd085c2e60b742130b98f1903ec2e603e405b0b98059019c2e601940030008b4905ac2e605a420b0b9821503fc2e603f42070b98c9907fc7f22d241870b9818507ec2e60e241f70b9860d002c2e600241f30b98569037c2e603741ef0b98205070c1c22d241e70b98bb1075c2e60b541d30b98991073c4e62d241bf0b98f2d069c2e6209419f0b9827d066c2e638d41930b98efd05dc2e641041630b98f05057c2e60a241570b98381051c2e60b4412f0b9880904ac2e620341230d48b49046c3422d240d30b9880502ec01230140ab0208a55029cbba026c09a0c2830e3688dae16f8d55026c20a0c8854101fc1fe07d819a19188a61b7846a0268fba1ed8972051866e) (q (packedGroup 5 0x1c3f208e802608e800205881ae2ee800a001801a058801602d81e6038400700e823a098800205881ae002802a0558bba0008162001809a0109072057871a00f4007000875a216815e001803d006c002055800b08e803a000801e0028a9a03a80e612b801900fc0f6005403b000816208e81ae0eb83b203640370098239006c01a367402f12b80c100ac176007851d009c00203980020078bca0d683f20438029006c30a0c38db1003c00200384a612b8082009885e0068152055401b000800e12b84a6020804600b801a1f6830100bc00200384ae1298082009885e055401b0068002009800e12b84a6020837a165809207d804600384ae032402700384ae129808d003c002006805a0eb800e01283b201180a6006800e011803a1c68102099800201c802d006c00e011801a013810201c805d006c04600084a612b80820158076006860222f870e2178ee21658155003c0460f4800e014803e00e80620098035018c05200f803a015c04600084ae04d816500dc6da014803e00e80460198001009c0c6007865200080d6009803608881e22ee87ae06e810a1ec821e1e38ac500ec03a05b40531b38046014804e005805a153811a15240531b3804600084a612b80821c18472066860201d8922058818100fc05216786ce0118002003805612984ae04d847221b816619480a2007800201883a6104803d015c052011806e015402f085802d01bc00216781aa01b40571c68046000809e08580b20648761014c6ce0118002049870a17d860212b84aa3d389221aa807a062875e069809d011c00203a865200786ce02280fe011826612b84aa02183de1d3875212f805204986023d389221a8853e03783a225883bd014c00203a8536360404703a801e00086ce1c184721c285f618085360118752014892a0668055014c0021bb84a6014807d022c0ea0078002003874a0218672079408700084aa0848965018c10e03e4047034821223d891d006cf4e000819a05a400f03c800e044801900fc08602a401b0fd8656006803e00380a223683e61f9829500fc3b2006400f00680f21958786003804600f83b20184047226801900fc65603c878609c800e006803e31382563ba868e40d83b2047812100fc656006803e16586fe1a3903620c882e223403f0fd865603c878600f81ca03b403f004803e11181162b0403f19580f21e18272003801a3fd8c5a23d83b2048400f195878603c8272195808a1bf868e40d801a00383b2) (packedGroup 2 0x48b8e08e80020038021000c00a12b80060008036360400b002801a00180020558069002c00a000801607e801a001806a21a886608680be0fb809613d8d0d005c016006c00a001800200c8131005c00602b400b001800200b8629)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12729 : (runProg 6 (evenMask 217) (s12729,get4 s12729 0) p12729).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s33586 : Store4 := (N (N (N (N (N (L 3589 207147 6697147352768548 3589) (L 30249665183 8738937776406544 30249665183 30249665183) (L 27560457 28501911606 27560457 27560457) (L 62245541 16246167885892 62245541 62245541)) (N (L 10464723799172 197987 8601228238968880 10464723799172) (L 14641550885 21216902172 14641550885 14641550885) (L 21274189 8742241948459066 21274189 21274189) (L 16524545476812 22047377416 16524545476812 16524545476812)) (N (L 2285640201 83484 2285640201 2285640201) (L 91797 14596199980060 91797 91797) (L 114393 15348102357004 114393 114393) (L 31779443 6697144131543052 31779443 31779443)) (N (L 48050839 16521179750484 48050839 48050839) (L 8740697631 66649128 8740697631 8740697631) (L 47693 82015 47693 47693) (L 34291441343 15964972306468 34291441343 34291441343))) (N (N (L 99979 198973 31181557796 99979) (L 85667 17062862796824 85667 85667) (L 8247326714725514 30115151936 8247326714725514 8247326714725514) (L 62770855 16248990390376 62770855 62770855)) (N (L 44899979 215409 8388200543854660 44899979) (L 23264578189 27400359964 23264578189 23264578189) (L 29672017 8953898743689280 29672017 29672017) (L 34288293583 6909211901459464 34288293583 34288293583)) (N (L 23794622093 99880 23794622093 23794622093) (L 48064167 14177439076382 48064167 48064167) (L 31765077 14522126978062 31765077 31765077) (L 31780455 27954028556 31780455 31780455)) (N (L 42283671 37763088 42283671 42283671) (L 34275686071 17479744648232 34275686071 34275686071) (L 12391577405141072 16795915315236 12391577405141072 12391577405141072) (L 220075 16240655521834 220075 220075))) (N (N (L 51712645 211277 8174891796815914 51712645) (L 30913938566 17475181236248 30913938566 30913938566) (L 27567950477 34146942036 27567950477 27567950477) (L 33349030630 11013942417416 33349030630 33349030630)) (N (L 27552717451 215421 32811051116 27552717451) (L 8737018385 54041628 8737018385 8737018385) (L 8459670569719952 14519709476872 8459670569719952 8459670569719952) (L 15195218481 32784836616 15195218481 15195218481)) (N (L 28097987217 55617603 28097987217 28097987217) (L 127641 34132786206 127641 127641) (L 63069 15347299144724 63069 63069) (L 25854794590296 8385581955961870 25854794590296 25854794590296)) (N (L 41760403 37769232 41760403 41760403) (L 25953919136 16521157978152 25953919136 25953919136) (L 54887 58543142 54887 54887) (L 206101 15968461967422 206101 206101))) (N (N (L 43848327 213335 23936918576 43848327) (L 10492234943190562 7260782894543896 10492234943190562 10492234943190562) (L 106063 8738942876680246 106063 106063) (L 8812479994762410 11703821554696 8812479994762410 8812479994762410)) (N (L 9501844199707654 14044983498768 9501844199707654 9501844199707654) (L 32262677136 16517668303900 32262677136 32262677136) (L 32939281045 15352396292104 32939281045 32939281045) (L 32407659185 42014732 32407659185 32407659185)) (N (L 9712814068605956 14594750326842 9712814068605956 9712814068605956) (L 17205419664554 8458839066191902 17205419664554 17205419664554) (L 114331 29976772656 114331 114331) (L 66975467 22855832596 66975467 66975467)) (N (L 21650814607 27418204176 21650814607 21650814607) (L 15696546595972 34136456236 15696546595972 15696546595972) (L 124579 14525357653042 124579 124579) (L 220447 60899432 220447 220447)))) (N (N (N (L 9739 203057 8315628480913444 9739) (L 30249665169 8953892301238288 30249665169 30249665169) (L 11547632700262408 34139077686 11547632700262408 11547632700262408) (L 8601235784829092 55412804 8601235784829092 8601235784829092)) (N (L 20438913670 201065 25548061746 20438913670) (L 12868133 12803044293660 12868133 12868133) (L 25469519 8458293873776704 25469519 25469519) (L 16524543891628 8314937528044552 16524543891628 16524543891628)) (N (L 10876100105 25007256604 10876100105 10876100105) (L 64317077 15421642156060 64317077 64317077) (L 108231 15350786721804 108231 108231) (L 30722645 8315625259687948 30722645 30722645)) (N (L 48053911 20438855696 48053911 48053911) (L 17062723103 14180660309032 17062723103 17062723103) (L 59095757 15347303339044 59095757 59095757) (L 17557083503806 11704633152550 17557083503806 17557083503806))) (N (N (L 3412485 211265 8174478943081510 3412485) (L 10276865685341188 6555171302161432 10276865685341188 10276865685341188) (L 14651005509 28507678796 14651005509 14651005509) (L 119401 60925544 119401 119401)) (N (L 7118946179815563 203659 31726819396 7118946179815563) (L 31856089765 32241635356 31856089765 31856089765) (L 30253883085 8458845508642894 30253883085 30253883085) (L 17487022118094 8176261622958088 17487022118094 17487022118094)) (N (L 23798817423 32263430184 23798817423 23798817423) (L 64843431 17063668109342 64843431 64843431) (L 25473561 14525348215822 25473561 25473561) (L 66974455 8601223407130636 66974455 66974455)) (N (L 40184457 14038120544272 40184457 40184457) (L 17480567059638 15418957791272 17480567059638 17480567059638) (L 24202299617360 14523743888422 24202299617360 24202299617360) (L 204045 13492681738288 204045 204045))) (N (N (L 43330181 210255 8316591358901290 43330181) (L 5513169417 25809682456 5513169417 5513169417) (L 29717011085 33348972656 29717011085 29717011085) (L 28628555 18826139656 28628555 28628555)) (N (L 27560059533 213375 27560059533 27560059533) (L 10700453749739536 65073180 10700453749739536 10700453749739536) (L 109267 14521856968712 109267 109267) (L 12955629021863984 8172551308057612 12955629021863984 12955629021863984)) (N (L 7330465535302796 65111672 7330465535302796 7330465535302796) (L 16545331 7893827524258846 16545331 16545331) (L 42523 15350788818964 42523 42523) (L 65400565 25538624526 65400565 65400565)) (N (L 49100427 14038120550416 49100427 49100427) (L 102083 17484844941352 102083 102083) (L 120549 15972893773866 120549 120549) (L 217369 14319999819844 217369 217369))) (N (N (L 52240007 210267 25547537456 52240007) (L 31590275755 8738526533284888 31590275755 31590275755) (L 6020685853485732878 8740317266225206 6020685853485732878 6020685853485732878) (L 29678157 14315161690120 29678157 29678157)) (N (L 21378702983 51195928 21378702983 21378702983) (L 10774259140674578 14182002491420 10774259140674578 10774259140674578) (L 8599858840176788 16247762769928 8599858840176788 8599858840176788) (L 16593399685296 7329638200133644 16593399685296 16593399685296)) (N (L 40184453 16518895689786 40184453 40184453) (L 8809174868251802 8742238190362654 8809174868251802 8809174868251802) (L 128715 29980442686 128715 128715) (L 17488499299514 8598475701782548 17488499299514 17488499299514)) (N (L 25677872783 32250060816 25677872783 25677872783) (L 52807 8949360573836332 52807 52807) (L 27576869 16383602121778 27576869 27576869) (L 204069 64045172 204069 204069)))) (N (N (N (L 75397 199987 8176265381054500 75397) (L 15418974878864 12527360030744 15418974878864 15418974878864) (L 20748875 28502960186 20748875 20748875) (L 29150759 15970863201872 29150759 29150759)) (N (L 7084555 203117 26356516926 7084555) (L 14642600461 15414394371100 14642600461 14642600461) (L 13040393745 8951012525644864 13040393745 13040393745) (L 17075330639 6907837511914504 17075330639 17075330639)) (N (L 10884489741 27423184924 10884489741 10884489741) (L 64309909 16522768597020 64309909 64309909) (L 114327 16795909023756 114327 114327) (L 33484557013 8316587332369420 33484557013 33484557013)) (N (L 9857674860046344 7258445358575632 9857674860046344 9857674860046344) (L 17062194719 17479207775272 17062194719 17062194719) (L 48719 14525353983012 48719 48719) (L 199555 16240118650918 199555 199555))) (N (N (L 9705989 220481 8177090283216934 9705989) (L 45435525 8455127409114136 45435525 45435525) (L 5984586550283113540 34144844876 5984586550283113540 5984586550283113540) (L 31773225 16799283079276 31773225 31773225)) (N (L 10346570253 215971 8390126299830352 10346570253) (L 16241464267940 12530044393500 16241464267940 16241464267940) (L 30253883025 8741145926484052 30253883025 30253883025) (L 15195757161 8317823746088968 15195757161 15195757161)) (N (L 23794621065 51213370 23794621065 23794621065) (L 98999 25005945886 98999 98999) (L 59093717 15972886433806 59093717 59093717) (L 64874167 12116139991054 64874167 64874167)) (N (L 56963721 17474107488272 56963721 56963721) (L 17480431529118 14183613110312 17480431529118 17480431529118) (L 15491736383696 15352404156454 15491736383696 15491736383696) (L 211217 16378899782704 211217 211217))) (N (N (L 69127 218447 8177090820087850 69127) (L 14103629321 32252157976 14103629321 14103629321) (L 31863442061 7894105623393334 31863442061 31863442061) (L 65919723 11015016163336 65919723 65919723)) (N (L 7189451020506244 221567 7189451020506244 7189451020506244) (L 25950509713 14180660309020 25950509713 25950509713) (L 109141 15347295998984 109141 109141) (L 32409246417 19900934156 32409246417 32409246417)) (N (L 47000211 14594749278262 47000211 47000211) (L 32273971 7190827272011806 32273971 32273971) (L 6237280849675981850 16383594257428 6237280849675981850 6237280849675981850) (L 65393369 8600948797657102 65393369 65393369)) (N (L 7612941 17061789061136 7612941 7612941) (L 26520133 25009615916 26520133 26520133) (L 120551 58545194 120551 120551) (L 212253 51462212 212253 212253))) (N (N (L 70153 207763 8177091625394224 70153) (L 8245948021818506 7472301445513240 8245948021818506 8245948021818506) (L 32132404879 7472306008916026 32132404879 32132404879) (L 6561189211801688108 42012680 6561189211801688108 6561189211801688108)) (N (L 27824823943 13426107645976 27824823943 27824823943) (L 63794867 17068231524380 63794867 63794867) (L 45591 58527752 45591 45591) (L 31254067 8174200575511564 31254067 31254067)) (N (L 14588969297028 14594341644352 14588969297028 14588969297028) (L 30253 48788520 30253 30253) (L 113245 31197053032 113245 113245) (L 55901 31982672916 55901 55901)) (N (L 7824008820896910 6768200607888400 7824008820896910 7824008820896910) (L 60657287 8458840945240108 60657287 60657287) (L 30722597 15352410447934 30722597 30722597) (L 200999 8174203796737060 200999 200999)))) (N (N (N (L 75399 208179 27960320036 75399) (L 20003 14176633763864 20003 20003) (L 61709003 34140126266 61709003 61709003) (L 61198023 16795926849616 61198023 61198023)) (N (L 40704651 205711 31725246526 40704651) (L 28596749 20508 28596749 28596749) (L 21273105 8951424842508352 21273105 21273105) (L 32409245391 8174887233413128 32409245391 32409245391)) (N (L 9575653213215752 34142485532 9575653213215752 9575653213215752) (L 10915272581735446 12528165343262 10915272581735446 10915272581735446) (L 8670640303869078 14519711049742 8670640303869078 8670640303869078) (L 17075377129684 26343409676 17075377129684 17075377129684)) (N (L 19253271209992 8736188997316624 19253271209992 19253271209992) (L 25954184863 14593515615272 25954184863 25954184863) (L 114383 15971281588260 114383 114383) (L 205711 12117486886954 205711 205711))) (N (N (L 18106885 214345 31987391526 18106885) (L 10351222039006754 14588952203288 10351222039006754 10351222039006754) (L 5984586550283110412 34145369166 5984586550283110412 5984586550283110412) (L 17074703682788 16799551514734 17074703682788 17074703682788)) (N (L 4830535840239196682 199555 31736256616 4830535840239196682) (L 90673 47737884 90673 90673) (L 32401365649 8953901428043860 32401365649 32401365649) (L 15195755057 8600947992350728 15195755057 15195755057)) (N (L 28097979021 51216448 28097979021 28097979021) (L 65372855 28495620126 65372855 65372855) (L 59093657 58530830 59093657 59093657) (L 8953906156129462 42015758 8953906156129462 8953906156129462)) (N (L 15481371 7892176377756688 15481371 15481371) (L 50691761 15420836846632 50691761 50691761) (L 15491735330976 16247770634278 15491735330976 15491735330976) (L 220433 15966851354674 220433 220433))) (N (N (L 18619911 217429 8389846321647658 18619911) (L 14105727497 6767926803721240 14105727497 14105727497) (L 8317833031813260 7261199237939254 8317833031813260 8317833031813260) (L 62772939 8384069322156040 62772939 62772939)) (N (L 73231 12803737941008 73231 73231) (L 25816291472 13219120837660 25816291472 25816291472) (L 6128983214411523092 14525346642952 6128983214411523092 6128983214411523092) (L 32409232049 12116139466764 32409232049 32409232049)) (N (L 11415071251 17068650459190 11415071251 11415071251) (L 33738815147 8738939655454750 33738815147 33738815147) (L 128733 28363014180 128733 128733) (L 63083 12116141563924 63083 63083)) (N (L 10069198377858070 8737563386861584 10069198377858070 10069198377858070) (L 30791797381 28499290156 30791797381 30791797381) (L 124651 16246162642992 124651 124651) (L 213279 54607952 213279 213279))) (N (N (L 10756617 217441 8319478382252080 10756617) (L 12868139 7895888303269912 12868139 12868139) (L 8389164252632206 7473268081597498 8389164252632206 8389164252632206) (L 32408718029 6907425195051016 32408718029 32408718029)) (N (L 14177456430730 17480959458328 14177456430730 14177456430730) (L 32664022707 15420568410140 32664022707 32664022707) (L 36375 28361955340 36375 36375) (L 64874163 7330050516997132 64874163 64874163)) (N (L 14433815 14183643782220 14433815 14433815) (L 23069 55617576 23069 23069) (L 25475613 32791128147 25475613 25475613) (L 13449173917023294 12116681580580 13449173917023294 13449173917023294)) (N (L 25946308249 8457050480735248 25946308249 25946308249) (L 18647561 25012237366 18647561 18647561) (L 61196997 55409726 61196997 61196997) (L 197931 7330053738222628 197931 197931))))) (N (N (N (N (L 5637 208171 6908253586874404 5637) (L 25946305169 8950044010512400 25946305169 25946305169) (L 27566601 30112530486 27566601 27566601) (L 64342725 16247778498628 64342725 64342725)) (N (L 10464723799172 202083 31721576496 10464723799172) (L 11818509 11840967949340 11818509 11818509) (L 13040393805 7262025213843520 13040393805 13040393805) (L 16524545476780 5992768952880136 16524545476780 16524545476780)) (N (L 6581132813 99868 6581132813 6581132813) (L 125619 15420836846620 125619 125619) (L 111303 14523737072652 111303 111303) (L 30729813 6908250365648908 30729813 30729813)) (N (L 41758355 17483252431956 41758355 41758355) (L 17062723131 12806265531432 17062723131 17062723131) (L 24418845 114336 24418845 24418845) (L 34290392767 16239850215460 34290392767 34290392767))) (N (N (L 99987 205117 31718430756 99987) (L 87715 17475181230104 87715 87715) (L 105037 32262643776 105037 105037) (L 64868007 16248993536104 64868007 64868007)) (N (L 53288587 216433 27968708676 53288587) (L 31855040165 27669319708 31855040165 31855040165) (L 25469457 7895482965728332 25469457 25469457) (L 34288291535 7331424369671176 34288291535 34288291535)) (N (L 21647138441 25007256616 21647138441 21647138441) (L 50163367 14589757509662 50163367 50163367) (L 23374361 15346760698894 23374361 23374361) (L 31780407 8319473550413836 31780407 31780407)) (N (L 40185481 12526286288912 40185481 40185481) (L 34275686047 14044563013672 34275686047 34275686047) (L 12391577405141072 55396388 12391577405141072 12391577405141072) (L 222127 44646442 222127 222127))) (N (N (L 39131781 212301 8315629286219818 39131781) (L 15829951136902 23125317656 15829951136902 15829951136902) (L 29717011141 32271032416 29717011141 29717011141) (L 33349030628 6202088480577544 33349030628 33349030628)) (N (L 27560057483 219517 32811575406 27560057483) (L 15183667753 55617564 15183667753 15183667753) (L 16522794081424 21510530568 16522794081424 16522794081424) (L 15194169905 11014211902476 15194169905 15194169905)) (N (L 6203464102779016 55674452 6203464102779016 6203464102779016) (L 65372825 6556821374921758 65372825 65372825) (L 47643 14523739169812 47643 47643) (L 13237654830239832 7330463102296078 13237654830239832 13237654830239832)) (N (L 41760395 12526286295056 41760395 41760395) (L 35395 17070915889192 35395 35395) (L 58987 15348110221354 58987 58987) (L 211225 16243339876414 211225 211225))) (N (N (L 52236935 214359 7331429738380336 52236935) (L 10492233063875594 7471889128649752 10492233063875594 10492233063875594) (L 14919441935 8950049110786102 14919441935 14919441935) (L 121453 12116138418184 121453 121453)) (N (L 9505142734590982 16518884679696 9505142734590982 9505142734590982) (L 91699 17067426214940 91699 91699) (L 8600134121530564 15971274248200 8600134121530564 8600134121530564) (L 16593399697616 5992632050796556 16593399697616 16593399697616)) (N (L 9716662896174084 15418152481827 9716662896174084 9716662896174084) (L 17205419664538 8740314044999710 17205419664538 17205419664538) (L 108235 28366684210 108235 108235) (L 66975419 8174888844025876 66975419 66975419)) (N (L 25677872795 27686640656 25677872795 25677872795) (L 8036632797480068 6556823253969964 8036632797480068 8036632797480068) (L 8530729332999330 15350796683314 8530729332999330 8530729332999330) (L 198949 16386952846444 198949 198949)))) (N (N (N (L 4650039322884967428 204081 23665336356 4650039322884967428) (L 13215790084240 10878086297624 13215790084240 13215790084240) (L 11547632702884872 25818595386 11547632702884872 11547632702884872) (L 118375 58558532 118375 118375)) (N (L 20438913668 209257 31185227826 20438913668) (L 6588484109 13215362726940 6588484109 6588484109) (L 29663823 8950875086690368 29663823 29663823) (L 122479 8385306272746504 122479 122479)) (N (L 10884489743 26221245468 10884489743 10884489743) (L 84629 16521157978140 84629 84629) (L 126675 15972885909516 126675 126675) (L 33484564181 8597100238495756 33484564181 33484564181)) (N (L 6414433838244998 6554757911556112 6414433838244998 6414433838244998) (L 8471211551 14592978742312 8471211551 8471211551) (L 58043085 14523474927652 58043085 58043085) (L 17556546632894 12116950016038 17556546632894 17556546632894))) (N (N (L 5509637 215361 8174891259944998 5509637) (L 10280714513697314 6766277536267288 10280714513697314 10280714513697314) (L 10891856397 30118297676 10891856397 10891856397) (L 31777385 60931688 31777385 31777385)) (N (L 72205 211321 8319482677219408 72205) (L 31856089741 33317474332 31856089741 31856089741) (L 32401366733 8740320487450702 32401366733 32401366733) (L 17487022116046 8316999112361992 17487022116046 17487022116046)) (N (L 28093784719 51206188 28093784719 28093784719) (L 25683650215 17475986542622 25683650215 25683650215) (L 62041 15349981936654 62041 62041) (L 65400551 31712139276 65400551 65400551)) (N (L 42283657 14587878455312 42283657 42283657) (L 8950050334534814 16518473613352 8950050334534814 8950050334534814) (L 30257033889 14525354507302 30257033889 30257033889) (L 206093 14317315465264 206093 206093))) (N (N (L 51718789 213327 25545964586 51718789) (L 14103629349 27688737816 14103629349 14103629349) (L 31864494733 34154282096 31864494733 31864494733) (L 28628523 11014210853896 28628523 28628523)) (N (L 27560057477 215423 27560057477 27560057477) (L 10703754299201576 66649116 10703754299201576 10703754299201576) (L 108227 15346490689544 108227 108227) (L 12955629020815408 19095624716 12955629020815408 12955629020815408)) (N (L 7330465535302792 66684542 7330465535302792 7330465535302792) (L 16545323 8949358694788126 16545323 16545323) (L 63051 15971277393940 63051 63051) (L 65400553 26343933966 65400553 65400553)) (N (L 12803069781130 14175560028176 12803069781130 12803069781130) (L 104131 17074673999912 104131 104131) (L 124645 16385210637354 124645 124645) (L 218393 15969267273796 218393 218393))) (N (N (L 43855495 212315 8176266991667248 43855495) (L 12804953031818 8949632767390744 12804953031818 12804953031818) (L 6020685853485730830 8951423500331062 6020685853485730830 6020685853485730830) (L 29678125 15964429144072 29678125 29678125)) (N (L 27821153927 13424765463576 27821153927 27821153927) (L 10774259677545490 14594320924700 10774259677545490 10774259677545490) (L 8600133718083732 16385201724424 8600133718083732 8600133718083732) (L 16593398636720 8174063136557068 16593398636720 16593398636720)) (N (L 28628560517 14044585826368 28628560517 28628560517) (L 17069597 8953894180286494 17069597 17069597) (L 104091 28371402820 104091 104091) (L 63093 26345506836 63093 63093)) (N (L 25677346447 33323806736 25677346447 25677346447) (L 36359 8457054238831660 36359 36359) (L 28625477 16795918985266 28625477 28625477) (L 207141 5992772710976548 207141 207141)))) (N (N (N (L 83589 202035 8177090014781476 83589) (L 7894515137982608 12802238986264 7894515137982608 7894515137982608) (L 28088907 30113579066 28088907 28088907) (L 27037223 16246171031632 27037223 27037223)) (N (L 11278859 207213 8177093504442430 11278859) (L 11815437 16513910193180 11815437 11815437) (L 15187877393 7895893671979072 15187877393 15187877393) (L 12886153900119142 8174474916549640 12886153900119142 12886153900119142)) (N (L 10884489737 28505319452 10884489737 10884489737) (L 32795871380 17074673999900 32795871380 32795871380) (L 126663 16797519636492 126663 126663) (L 65399525 25538100236 65399525 65399525)) (N (L 19253271211028 7469551592681488 19253271211028 19253271211028) (L 25954186935 13219120837672 25954186935 25954186935) (L 65119 15349987703844 65119 65119) (L 201987 16377557605414 201987 201987))) (N (N (L 18094597 222127 8389845784776742 18094597) (L 60119717 39866392 60119717 60119717) (L 5984022775292528652 28508203086 5984022775292528652 5984022775292528652) (L 6489413298765219880 16799286225004 6489413298765219880 6489413298765219880)) (N (L 10346576397 217465 31729965136 10346576397) (L 16241464267916 14041878648860 16241464267916 16241464267916) (L 32401366673 8952252160589908 32401366673 32401366673) (L 15195757137 27952979976 15195757137 15195757137)) (N (L 28089588361 50364451 28089588361 28089588361) (L 93849 25811255326 93849 93849) (L 65385173 16385203297294 65385173 65385173) (L 66973415 12253578945550 66973415 66973415)) (N (L 7610840062175368 10877015178256 7610840062175368 7610840062175368) (L 98881 15420568410152 98881 98881) (L 7931769028452512 15971282112550 7931769028452512 7931769028452512) (L 215313 16791216646192 215313 215313))) (N (N (L 3936775 211285 8317828309491754 3936775) (L 6587435529 33325903896 6587435529 6587435529) (L 31867640461 8738530559816758 31867640461 31867640461) (L 62248651 5780425768183816 62248651 62248651)) (N (L 14041896524426 13420736819216 14041896524426 14041896524426) (L 32397157037 14592978742300 32397157037 32397157037) (L 15725791765 14523467587592 15725791765 15725791765) (L 32409246385 11291505739788 32409246385 32409246385)) (N (L 7400970914441363 15419383005238 7400970914441363 7400970914441363) (L 8471209515 7261196016713758 8471209515 8471209515) (L 114397 16795911120916 114397 114397) (L 17144231350488 31175790606 17144231350488 17144231350488)) (N (L 9998687764228108 17474107494416 9998687764228108 9998687764228108) (L 30791801541 25814925356 30791801541 30791801541) (L 124647 15348380230704 124647 124647) (L 215325 15970877886544 215325 215325))) (N (N (L 10752517 211297 8317829114798128 10752517) (L 16105366963338 8950045084254232 16105366963338 16105366963338) (L 32132402831 7894518477127738 32132402831 32132402831) (L 32408721101 5851894024521736 32408721101 32408721101)) (N (L 10877042234502 14044985595928 10877042234502 10877042234502) (L 49112723 17480549957660 49112723 49112723) (L 61011 15343538936844 61011 61011) (L 64875251 22316862476 64875251 64875251)) (N (L 77335 14594751899712 77335 77335) (L 30237 50364456 30237 30237) (L 25475669 31730778220 25475669 25475669) (L 26129806186588 32787982356 26129806186588 26129806186588)) (N (L 7824008820894862 7260781820802064 7824008820894862 7824008820894862) (L 15833180767366 8740315924047916 15833180767366 15833180767366) (L 26511909 15971288404030 26511909 26511909) (L 202023 8385310030842916 202023 202023)))) (N (N (N (L 99975 210231 8319476771639332 99975) (L 22051 14588952197144 22051 22051) (L 53843595 27430787136 53843595 53843595) (L 61197991 54568528 61197991 61197991)) (N (L 44898955 209263 31993683006 44898955) (L 23801976485 24441802780 23801976485 23801976485) (L 15192072781 8459668263321664 15192072781 15192072781) (L 34288819943 8315624722817032 34288819943 34288819943)) (N (L 9575653213214728 51199006 9575653213214728 9575653213214728) (L 10915271640894486 12803044298782 10915271640894486 10915271640894486) (L 111193 29972569102 111193 111193) (L 126583 8177086793555980 126583 126583)) (N (L 21649239701 8947295231422480 21649239701 21649239701) (L 34276212407 15418152481832 34276212407 34276212407) (L 130783 15972892200996 130783 130783) (L 206083 12254925841450 206083 206083))) (N (N (L 37032581 216393 32792700966 37032581) (L 10351220159693830 15413589069848 10351220159693830 10351220159693830) (L 28105348805 30120394836 28105348805 28105348805) (L 17074703682788 62504558 17074703682788 17074703682788)) (N (L 4830535840238408708 201607 32004693096 4830535840238408708) (L 6588486161 48788508 6588486161 6588486161) (L 32405562001 15343269451784 32405562001 32405562001) (L 15195742769 31174217736 15195742769 15195742769)) (N (L 23798817417 53577292 23798817417 23798817417) (L 65367705 30106239006 65367705 65367705) (L 65385113 28361959444 65385113 65385113) (L 127609 8174063404992526 127609 127609)) (N (L 8140307 8455126335372304 8140307 8140307) (L 50691745 17070110579752 50691745 50691745) (L 52837 16385209588774 52837 52837) (L 198933 16241729263666 198933 198933))) (N (N (L 18632199 218453 31183130666 18632199) (L 10421727417092104 7471614250740760 10421727417092104 10421727417092104) (L 8318658068976780 7472305472045110 8318658068976780 8318658068976780) (L 62772907 19899885576 62772907 62772907)) (N (L 10611335695 12801167619088 10611335695 10611335695) (L 32262677164 14043757704220 32262677164 32262677164) (L 32940337861 15349980363784 32940337861 32940337861) (L 32408720081 14315162738700 32408720081 32408720081)) (N (L 3898878469 17480967322678 3898878469 3898878469) (L 25145726619 8950045889560606 25145726619 25145726619) (L 113307 29973626916 113307 113307) (L 63035 15964432289812 63035 63035)) (N (L 10069198377858062 24465402896 10069198377858062 10069198377858062) (L 15696548432578 30109909036 15696548432578 15696548432578) (L 120515 16247773255728 120515 120515) (L 215327 16248977021032 215327 215327))) (N (N (L 10760713 218465 8389847126954032 10760713) (L 6588487181 8458838260885528 6588487181 6588487181) (L 8389164252630158 8740317803096122 8389164252630158 8389164252630158) (L 32408717997 8174062599686152 32408717997 32408717997)) (N (L 14177456430726 10503708 14177456430726 14177456430726) (L 32664020627 16520084232220 32664020627 32664020627) (L 60951 29972568076 60951 60951) (L 65922739 8174475453420556 65922739 65922739)) (N (L 40185491 14595960645708 40185491 40185491) (L 21723959810076 58769448 21723959810076 21723959810076) (L 24422989 32807665780 24422989 24422989) (L 13449173914926142 12254120535076 13449173914926142 13449173914926142)) (N (L 30241275545 8738525459543056 30241275545 30241275545) (L 27561481 25817546806 27561481 27561481) (L 61196965 58555454 61196965 61196965) (L 199979 8174478674646052 199979 199979))))) (N (N (N (N (L 9733 198961 7330466055086116 9733) (L 30241272465 8951006083193872 30241272465 30241272465) (L 11547632702884932 32260022326 11547632702884932 11547632702884932) (L 64342693 16795923703876 64342693 64342693)) (N (L 19363335300 207203 31990012976 19363335300) (L 28596779 41434140 28596779 28596779) (L 15187877453 7473131447949376 15187877453 15187877453) (L 16524545464492 6203875186985992 16524545464492 16524545464492)) (N (L 10876100109 24470383644 10876100109 10876100109) (L 47008405 16520352668700 47008405 47008405) (L 126681 15349981412364 126681 126681) (L 31779429 7330462833860620 31779429 31779429)) (N (L 48049811 17484863044704 48049811 48049811) (L 8740695583 13218583964712 8740695583 8740695583) (L 47645 14522132745252 47645 47645) (L 17557085609182 16377289169956 17557085609182 17557085609182))) (N (N (L 6836920372497540 207165 31986867236 6836920372497540) (L 91811 10878088920088 91811 91811) (L 14649955909 33336389696 14649955909 14649955909) (L 60657319 16386429344872 60657319 60657319)) (N (L 44906123 218023 8319481066606660 44906123) (L 31855040141 28476198940 31855040141 31855040141) (L 29663761 8458432923343948 29663761 29663761) (L 17487022118118 8175849306094600 17487022118118 17487022118118)) (N (L 23794622089 26221245480 23794622089 23794622089) (L 50163351 15414394376222 50163351 50163351) (L 49753 15348102881294 49753 49753) (L 33353271 8389842295115788 33353271 33353271)) (N (L 21649238665 12801165244432 21649238665 21649238665) (L 34275683999 14182002491432 34275683999 34275683999) (L 24202299619416 58542116 24202299619416 24202299619416) (L 198925 12255731147824 198925 198925))) (N (N (L 43326085 215373 23666909226 43326085) (L 15829951136902 24467500056 15829951136902 15829951136902) (L 31864494789 33344778336 31864494789 31864494789) (L 120427 6905775927597064 120427 120427)) (N (L 23257750149 210303 23257750149 23257750149) (L 15179469329 58769436 15179469329 15179469329) (L 16522794080400 28361953288 16522794080400 16522794080400) (L 12955629021876304 6202226456402956 12955629021876304 12955629021876304)) (N (L 7329364009621640 58820192 7329364009621640 7329364009621640) (L 33336421528 6767927609027614 33336421528 33336421528) (L 42571 14525349788692 42571 42571) (L 25854794584152 8174888038719502 25854794584152 25854794584152)) (N (L 49102491 12801165250576 49102491 49102491) (L 36419 17483234322472 36419 36419) (L 6381115388755739682 15350794586154 6381115388755739682 6381115388755739682) (L 213273 16793095694398 213273 213273))) (N (N (L 39657095 217431 8175854674803760 39657095) (L 5372024290913567754 7894101596861464 5372024290913567754 5372024290913567754) (L 6020685853485732934 7473267544726582 6020685853485732934 6020685853485732934) (L 29678187 12253577372680 29678187 29678187)) (N (L 21378702987 17480957361168 21378702987 21378702987) (L 10770410849977362 17479744648220 10770410849977362 10770410849977362) (L 7755433910044820 15972884860936 7755433910044820 7755433910044820) (L 16593399697584 6203738284902412 16593399697584 16593399697584)) (N (L 40184467 15419384053818 40184467 40184467) (L 17205419660442 8951420279105566 17205419660442 17205419660442) (L 128723 29977296946 128723 128723) (L 65922747 8315626333429780 65922747 65922747)) (N (L 21650812559 28491950096 21650812559 21650812559) (L 101959 7471616935095340 101959 101959) (L 117349 15971285258290 117349 117349) (L 199973 61948012 199973 199973)))) (N (N (N (L 69253 207153 8316590553594916 69253) (L 15414813339792 20411594776 15414813339792 15414813339792) (L 11547632702883848 27429214266 11547632702883848 11547632702883848) (L 29151847 15970863195728 29151847 29151847)) (N (L 71179 199021 7331843934292030 71179) (L 12868109 14039999593500 12868109 12868109) (L 21274129 7473268886903872 21274129 21274129) (L 17075330667 22315813896 17075330667 17075330667)) (N (L 6581131785 25812566044 6581131785 6581131785) (L 125605 17070915889180 125605 125605) (L 108183 16246153205772 108183 108183) (L 65399539 23659044876 65399539 65399539)) (N (L 78361 6765864145661968 78361 78361) (L 17062196791 15417615608872 17062196791 17062196791) (L 30122813644 15348108648484 30122813644 30122813644) (L 8989227831901374 12254388970534 8989227831901374 8989227831901374))) (N (N (L 9703941 217409 23665860646 9703941) (L 5263725831013024772 7469964983286808 5263725831013024772 5263725831013024772) (L 14651005453 32265789516 14651005453 14651005453) (L 16270021161 16386966215788 16270021161 16270021161)) (N (L 6047408653 213369 8389851421921360 6047408653) (L 31855037069 34124353564 31855037069 31855037069) (L 28105874065 8951426721556558 28105874065 28105874065) (L 17486886587598 26342361096 17486886587598 17486886587598)) (N (L 28097979023 51211318 28097979023 28097979023) (L 33201942183 23126890526 33201942183 33201942183) (L 45593 15350787246094 45593 45593) (L 65400503 31980575756 65400503 65400503)) (N (L 29167530633 16512031143952 29167530633 29167530633) (L 17480567059614 17068231524392 17480567059614 17480567059614) (L 30257029793 14526159816742 30257029793 30257029793) (L 197903 15966582919216 197903 197903))) (N (N (L 51726981 215375 8176266186360874 51726981) (L 6587436553 28494047256 6587436553 6587436553) (L 31867640517 34156379256 31867640517 31867640517) (L 29152811 6202225919532040 29152811 29152811)) (N (L 11839114384516 217471 11839114384516 11839114384516) (L 10703752284622864 12806265531420 10703752284622864 10703752284622864) (L 124627 14522125405192 124627 124627) (L 12955628752379952 6202638773266444 12955628752379952 12955628752379952)) (N (L 7330465535301768 12806293058614 7330465535301768 7330465535301768) (L 15492651 6768202486936606 15492651 15492651) (L 38427 16246155302932 38427 38427) (L 65399529 27954552846 65399529 65399529)) (N (L 7616021 14587878461456 7616021 7616021) (L 100933 17488066179112 100933 100933) (L 117443 16797527500842 117443 117443) (L 220441 16244145182788 220441 220441))) (N (N (L 52252295 215387 8317004481071152 52252295) (L 16105367230114 7190826466705432 16105367230114 16105367230114) (L 32132931215 7190831030108218 32132931215 32132931215) (L 15195216429 16239307053064 15195216429 15195216429)) (N (L 27824824975 13425302336536 27824824975 27824824975) (L 49114803 15418957791260 49114803 49114803) (L 45639 16795907975176 45639 45639) (L 16593130201264 8314800625960972 16593130201264 16593130201264)) (N (L 55915157 14044996081728 55915157 55915157) (L 33339 45111336 33339 33339) (L 128667 29985161296 128667 128667) (L 60013 8600949602963476 60013 60013)) (N (L 7821947101064334 34129116176 7821947101064334 7821947101064334) (L 60661447 7895341231806508 60661447 60661447) (L 28625445 55403570 28625445 28625445) (L 208165 6203878945082404 208165 208165)))) (N (N (N (L 99973 205107 8317827504185380 99973) (L 15418974875792 13214557419544 15418974875792 15418974875792) (L 20223499 32261070906 20223499 20223499) (L 62771943 16247781644368 62771943 62771943)) (N (L 11279883 209261 27967135806 11279883) (L 28596773 17063668104220 28596773 28596773) (L 25469517 8458843629594688 25469517 25469517) (L 12885191691914318 8315212405953544 12885191691914318 12885191691914318)) (N (L 9575649051678728 32255041564 9575649051678728 9575649051678728) (L 93751 17486992433180 93751 93751) (L 102039 55384076 102039 102039) (L 65399509 8176262159829004 65399509 65399509)) (N (L 9857674860046344 7891764060893200 9857674860046344 9857674860046344) (L 25954186911 14043757704232 25954186911 25954186911) (L 48671 14526159292452 48671 48671) (L 203659 16789874468902 203659 203659))) (N (N (L 9710085 211273 8600952018882598 9710085) (L 15691169481860 12802238992408 15691169481860 15691169481860) (L 5984585725245949964 32266313806 5984585725245949964 5984585725245949964) (L 33483510503 61974124 33483510503 33483510503)) (N (L 4829408839209325572 219513 31998401616 4829408839209325572) (L 16241060825228 14591636559900 16241060825228 16241060825228) (L 32405562061 8742245438120020 32405562061 32405562061) (L 15195757105 8319473013542920 15195757105 15195757105)) (N (L 23798817421 50415168 23798817421 23798817421) (L 127671 27421874206 127671 127671) (L 56994457 16795909548046 56994457 56994457) (L 66973367 13490529536014 66973367 66973367)) (N (L 79387 21244165136 79387 79387) (L 17071665 17069842143272 17071665 17071665) (L 15491736383648 15972892725286 15491736383648 15491736383648) (L 216337 46219312 216337 216337))) (N (N (L 10228231 212309 8388197054193706 10228231) (L 14105727525 34131213336 14105727525 14105727525) (L 8318658068976836 8949636793922614 8318658068976836 8318658068976836) (L 62248619 5850794512885768 62248619 62248619)) (N (L 14041895736452 51191824 14041895736452 14041895736452) (L 32392960657 17066889341980 32392960657 32392960657) (L 6128983214411523140 15348101308424 6128983214411523140 6128983214411523140) (L 32409244369 11428944694284 32409244369 32409244369)) (N (L 76309 16518894641206 76309 76309) (L 25684698795 7472302250819614 25684698795 25684698795) (L 113363 55388180 113363 113363) (L 128635 11291507836948 128635 128635)) (N (L 81439 23123220496 81439 81439) (L 28642216581 27425544236 28642216581 28642216581) (L 118467 15352406777904 118467 118467) (L 220445 16245755795536 220445 220445))) (N (N (L 5509489161 213345 8388197859500080 5509489161) (L 88621 7473263518194712 88621 88621) (L 8389164252632262 8738943413551162 8389164252632262 8389164252632262) (L 32408721069 5992631513925640 32408721069 32408721069)) (N (L 7258857692533894 14594741413912 7258857692533894 7258857692533894) (L 63796915 14183613110300 63796915 63796915) (L 48663 14519710525452 48663 48663) (L 65923827 6204150601765900 65923827 65923827)) (N (L 8139287 16518487007296 8139287 8139287) (L 33325 53516328 33325 33325) (L 25475661 31733923948 25475661 25475661) (L 130687 11429486808100 130687 130687)) (N (L 7824008685366414 7471888054907920 7824008685366414 7824008685366414) (L 21270085 8951422158153772 21270085 21270085) (L 62247653 16383605267518 62247653 62247653) (L 207143 22323153956 207143 207143)))) (N (N (N (L 75403 214327 8389845516341284 75403) (L 26147 15413589063704 26147 26147) (L 61710027 27699223616 61710027 61710027) (L 64872167 55418960 64872167 64872167)) (N (L 53287563 211313 8177094309748804 53287563) (L 23801976461 24979722268 23801976461 23801976461) (L 13040392721 8952249476235328 13040392721 13040392721) (L 32409243343 8597099701624840 32409243343 32409243343)) (N (L 19499129481 13216058474526 19499129481 19499129481) (L 10915272581729302 13215362732062 10915272581729302 10915272581729302) (L 25473621 14521858541582 25473621 25473621) (L 31780467 8317824282959884 31780467 31780467)) (N (L 20574972553 10877012555792 20574972553 20574972553) (L 34276212383 16517668303912 34276212383 34276212383) (L 114335 16246159497252 114335 114335) (L 207763 13491876431914 207763 207763))) (N (N (L 39129733 218441 6697148158074922 39129733) (L 24471487622 16513104891928 24471487622 24471487622) (L 28105348749 32267886676 28105348749 28105348749) (L 32273452260 64077428 32273452260 32273452260)) (N (L 4830535840239196676 212349 32810002536 4830535840239196676) (L 15179471401 50364444 15179471401 15179471401) (L 16522794081484 14518904167432 16522794081484 16522794081484) (L 15195230801 31711090696 15195230801 15195230801)) (N (L 28093784713 54101582 28093784713 28093784713) (L 98969 32253730846 98969 98969) (L 17072551995544 14521860114452 17072551995544 17072551995544) (L 13237654830239832 7330050785432590 13237654830239832 13237654830239832)) (N (L 8140299 8736601314180112 8140299 8140299) (L 25954181793 17482429013032 25954181793 25954181793) (L 54885 16795915839526 54885 54885) (L 202005 16379168218162 202005 202005))) (N (N (L 37556871 221525 31720003626 37556871) (L 87595 6768201681630232 87595 87595) (L 8318657665534092 7894517940256822 8318657665534092 8318657665534092) (L 65918635 11291504691208 65918635 65918635)) (N (L 10611334667 13216054804496 10611334667 10611334667) (L 32258742416 14181197181980 32258742416 32258742416) (L 29181184661 14526151952392 29181184661 29181184661) (L 32408720049 15964430192652 32408720049 32408720049)) (N (L 11416121877 13219146793018 11416121877 11416121877) (L 33737762475 7473264323501086 33737762475 33737762475) (L 114379 29974151206 114379 114379) (L 33355323 16789066016788 33355323 33355323)) (N (L 10069198377856014 25002275856 10069198377856014 10069198377856014) (L 14595961226372 32257400876 14595961226372 14595961226372) (L 120483 55402544 120483 120483) (L 217375 16386415975528 217375 217375))) (N (N (L 20573393543 220075 31184703536 20573393543) (L 11818533 8740313239693336 11818533 11818533) (L 8389164117101710 8459667458015290 8389164117101710 8389164117101710) (L 32408705709 8314800089090056 32408705709 32408705709)) (N (L 14177456166022 17584156 14177456166022 14177456166022) (L 8527424342803602 17069842143260 8527424342803602 8527424342803602) (L 6165082517612825622 15346491738124 6165082517612825622 6165082517612825622) (L 8813030826419378 8315212942824460 8813030826419378 8813030826419378)) (N (L 41759383 17482178690124 41759383 41759383) (L 97855 62971944 97855 97855) (L 47701 82003 47701 47701) (L 13449173378055230 13078754262052 13449173378055230 13449173378055230)) (N (L 25946308241 7190825392963600 25946308241 25946308241) (L 27566661 27428165686 27566661 27566661) (L 64346853 14527778299972 64346853 64346853) (L 203051 8315216164049956 203051 203051))))) (N (N (N (N (L 5639 201009 8174890991509540 5639) (L 30249665177 8459661820870672 30249665177 30249665177) (L 11546532114892808 33333768246 11546532114892808 11546532114892808) (L 60132005 16797534316612 60132005 60132005)) (N (L 20437077124 209251 32795322416 20437077124) (L 14641550861 12528165338140 14641550861 14641550861) (L 10892384785 7895343916161088 10892384785 10892384785) (L 16317982808236 8174200038640648 16317982808236 16317982808236)) (N (L 6581132809 26220194844 6581132809 6581132809) (L 64317093 17070110579740 64317093 64317093) (L 111255 14526153000972 111255 111255) (L 31779413 8174887770284044 31779413 31779413)) (N (L 41758343 10464695169040 41758343 41758343) (L 17062723127 14043220831272 17062723127 17062723127) (L 59095765 15346766466084 59095765 59095765) (L 17557085600958 43073572 17557085600958 17557085600958))) (N (N (L 68101 209815 32792176676 68101) (L 84517 21246262296 84517 84517) (L 10354461197 34141699136 10354461197 10354461197) (L 8671741968485542 16798746208360 8671741968485542 8671741968485542)) (N (L 53302923 219505 31189946436 53302923) (L 23801973389 30089957404 23801973389 23801973389) (L 15192072721 8459669873934412 15192072721 15192072721) (L 16524813913294 25537051656 16524813913294 16524813913294)) (N (L 28089589385 26222821416 28089589385 28089589385) (L 48058007 16513910198302 48058007 48058007) (L 31769177 14523737596942 31769177 31769177) (L 65400563 31175266316 65400563 65400563)) (N (L 42283669 13213483677712 42283669 42283669) (L 13219823971486 14594320924712 13219823971486 13219823971486) (L 24202299619408 15348109172774 24202299619408 24202299619408) (L 203021 13080364874800 203021 203021))) (N (N (L 51714693 216397 23935345706 51714693) (L 6587436581 25004373016 6587436581 6587436581) (L 28105345677 34150087776 28105345677 28105345677) (L 29153899 8172413332232200 29153899 29153899)) (N (L 27552717445 211867 27552717445 27552717445) (L 15183667729 62971932 15183667729 15183667729) (L 43603 21510536712 43603 43603) (L 12955629021876272 7328126371634188 12955629021876272 12955629021876272)) (N (L 7330463521249416 63014512 7330463521249416 7330463521249416) (L 95803 7471615056047134 95803 95803) (L 63059 14526155098132 63059 63059) (L 25854794059864 23659569166 25854794059864 25854794059864)) (N (L 49100435 13213483683856 49100435 49100435) (L 101059 17072526508072 101059 101059) (L 118501 15352405205034 118501 118501) (L 214297 49889342 214297 214297))) (N (N (L 43851399 218455 8316592164207664 43851399) (L 25144153739 8457051554477080 25144153739 25144153739) (L 6020121941324106766 7895892329801782 6020121941324106766 6020121941324106766) (L 29678181 13490527963144 29678181 29678181)) (N (L 27821153931 26212317208 27821153931 27821153931) (L 10774259678340642 14044563013660 10774259678340642 10774259678340642) (L 8600134121530516 16246152157192 8600134121530516 8600134121530516) (L 8495820645179568 6907425731921932 8495820645179568 8495820645179568)) (N (L 55913107 16517681700922 55913107 55913107) (L 17205014647962 8459663699918878 17205014647962 17205014647962) (L 108187 28369829950 108187 108187) (L 65918651 23661142036 65918651 65918651)) (N (L 25677872791 30102568976 25677872791 25677872791) (L 40519 8738254339730476 40519 40519) (L 28627557 16246163167282 28627557 28627557) (L 202021 62472302 202021 202021)))) (N (N (N (L 71301 197939 25544391716 71301) (L 15418974878872 39860248 15418974878872 15418974878872) (L 104011 27697650746 104011 104011) (L 27577895 15971293122640 27577895 27577895)) (N (L 3938827 200045 8176268870715454 3938827) (L 28598829 14589757504540 28598829 28598829) (L 15192072783 7895481355115584 15192072783 15192072783) (L 17075330663 6204150064894984 17075330663 17075330663)) (N (L 10876099081 26222821404 10876099081 10876099081) (L 125589 17483234322460 125589 125589) (L 126687 16385202773004 126687 126687) (L 64349909 7331424906542092 64349909 64349909)) (N (L 19244814706696 7188076613873680 19244814706696 19244814706696) (L 17062196767 17066889341992 17062196767 17062196767) (L 49759 14523743364132 49759 49759) (L 197891 15965240741926 197891 197891))) (N (N (L 5511685 219457 25544916006 5511685) (L 10280714512909316 7892177451498520 10280714512909316 10280714512909316) (L 14649952781 33339535436 14649952781 14649952781) (L 29676073 16386969361516 29676073 29676073)) (N (L 10342375949 214393 31193092176 10342375949) (L 12117892221068 45111324 12117892221068 12117892221068) (L 32405562063 8459670142369870 32405562063 32405562063) (L 123505 8177086256685064 123505 123505)) (N (L 21647137417 48842298 21647137417 21647137417) (L 8668436843023510 24469072926 8668436843023510 8668436843023510) (L 31765017 15352397864974 31765017 31765017) (L 66973427 32785885196 66973427 66973427)) (N (L 56967833 17061789054992 56967833 56967833) (L 17480567057566 17480549957672 17480567057566 17480567057566) (L 30255981217 15350793537574 30255981217 30255981217) (L 206095 16241460828208 206095 206095))) (N (N (L 6907426824589445 216399 26351274026 6907426824589445) (L 14105727527 30104666136 14105727527 14105727527) (L 29715958413 6768205708162102 29715958413 29715958413) (L 62773995 19094576136 62773995 62773995)) (N (L 14038137640068 219519 14038137640068 14038137640068) (L 5480322201191206928 14043220831260 5480322201191206928 5480322201191206928) (L 108179 15346759126024 108179 108179) (L 32409246441 8313701114325004 32409246441 32409246441)) (N (L 13380115 13426115510326 13380115 13380115) (L 15492635 8738527338591262 15492635 15492635) (L 63003 16247765915668 63003 63003) (L 65399513 8319473818849294 65399513 65399513)) (N (L 7616013 15412515328016 7616013 7616013) (L 22321733 24472742956 22321733 22321733) (L 117411 55399466 117411 117411) (L 211229 16793901000772 211229 211229))) (N (N (L 6977933276680327 217435 26352846896 6977933276680327) (L 16103487915146 7261195211407384 16103487915146 16103487915146) (L 27836386959 7261199774810170 27836386959 27836386959) (L 28613165 16789062871048 28613165 28613165)) (N (L 27824823947 13216056901656 27824823947 27824823947) (L 48064147 16518473613340 48064147 48064147) (L 61017 55382024 61017 61017) (L 30729779 22048425996 30729779 30729779)) (N (L 55913093 14182024780864 55913093 55913093) (L 15489565 47737896 15489565 15489565) (L 8811378329097370 31193907304 8811378329097370 8811378329097370) (L 59997 31177363476 59997 59997)) (N (L 7824008820896918 6767925729979408 7824008820896918 7824008820896918) (L 54365831 7473266202549292 54365831 54365831) (L 30722629 58549298 30722629 30722629) (L 197927 7329778860313636 197927 197927)))) (N (N (N (L 71303 207155 8388196248887332 71303) (L 18979 14039194286104 18979 18979) (L 54368971 33334816826 54368971 54368971) (L 64869095 16385220598864 64869095 64869095)) (N (L 37558923 197999 31188373566 37558923) (L 14641547789 17475986537500 14641547789 14641547789) (L 29663821 8740318608402496 29663821 29663821) (L 34288819947 6697143594672136 34288819947 34288819947)) (N (L 9575653213215756 32263430172 9575653213215756 9575653213215756) (L 8470160935 41439262 8470160935 8470160935) (L 126615 58529804 126615 126615) (L 64342741 8316999649232908 64342741 64342741)) (N (L 19253271211016 8454714018508816 19253271211016 19253271211016) (L 34276212411 14181197181992 34276212411 34276212411) (L 115423 14527769911332 115423 115423) (L 204035 43597862 204035 204035))) (N (N (L 18098693 213321 31182082086 18098693) (L 10347921624810502 13214557425688 10347921624810502 10347921624810502) (L 5984586550283113484 33340059726 5984586550283113484 5984586550283113484) (L 33483510501 61980268 33483510501 33483510501)) (N (L 4830535838627795972 221561 8390129521055848 4830535838627795972) (L 16241464264844 16515789248540 16241464264844 16241464264844) (L 30253882001 8953351672225876 30253882001 30253882001) (L 15195755089 8389841758244872 15195755089 15195755089)) (N (L 28093784717 50366016 28093784717 28093784717) (L 50687641 27690310686 50687641 50687641) (L 65389273 55385102 65389273 65389273) (L 64868023 15964430716942 64868023 64868023)) (N (L 8141339 6414432739015696 8141339 8141339) (L 42966744112 17482160576552 42966744112 42966744112) (L 15491736379552 16246160021542 15491736379552 15491736379552) (L 218385 13080633310258 218385 218385))) (N (N (L 10231303 214357 8319477576945706 10231303) (L 14103628297 6556820569615384 14103628297 14103628297) (L 7754883078391948 7190830493237302 7754883078391948 7754883078391948) (L 65920747 6202638236395528 65920747 65920747)) (N (L 14041896524420 12801165248016 14041896524420 14041896524420) (L 32397157009 17479207775260 32397157009 32397157009) (L 6128138514200037396 14523736024072 6128138514200037396 6128138514200037396) (L 32409244337 11703822603276 32409244337 32409244337)) (N (L 3898878483 17066900647990 3898878483 3898878483) (L 25684694683 8457464676646942 25684694683 25684694683) (L 113355 58533908 113355 113355) (L 65147 11428946791444 65147 65147)) (N (L 10069194215795726 6415394811697168 10069194215795726 10069194215795726) (L 30789700229 27693980716 30789700229 30789700229) (L 118435 15972895346736 118435 118435) (L 210207 16795511613520 210207 210207))) (N (N (L 6562313 215393 27963465776 6562313) (L 6588487205 8951007156935704 6588487205 6588487205) (L 7825252091006094 8950049647657018 7825252091006094 7825252091006094) (L 31871310509 6203737748031496 31871310509 31871310509)) (N (L 14175577117830 16518886776856 14175577117830 14175577117830) (L 25146779283 14595931543580 25146779283 25146779283) (L 60999 15344344246284 60999 60999) (L 64349875 6696731814679564 64349875 64349875)) (N (L 14430743 17480969944128 14430743 14430743) (L 33309 54041640 33309 33309) (L 49757 32002359406 49757 49757) (L 13449173917031518 11704364717092 13449173917031518 13449173917031518)) (N (L 21650813585 7894100523119632 21650813585 21650813585) (L 27561541 8459665578967084 27561541 27561541) (L 64344805 16385215880254 64344805 64344805) (L 214313 6204153822991396 214313 214313)))) (N (N (N (L 83595 219447 8600951750447140 83595) (L 84643 16513104885784 84643 84643) (L 54367883 28504533056 54367883 54367883) (L 62770887 58564688 62770887 62770887)) (N (L 40705675 213361 8317831799152708 40705675) (L 31856089771 25786601500 31856089771 31856089771) (L 15187876369 8742242753765440 15187876369 15187876369) (L 34288819919 23657996296 34288819919 34288819919)) (N (L 21647138445 83496 21647138445 21647138445) (L 50163379 14039999598622 50163379 50163379) (L 45653 15346492262414 45653 45653) (L 33354359 8388193027661836 33354359 33354359)) (N (L 21649239689 19337852944 21649239689 21649239689) (L 25684700831 17067426214952 25684700831 25684700831) (L 115297 16247770109988 115297 115297) (L 209815 15965777612842 209815 209815))) (N (N (L 43324037 221513 7330466860392490 43324037) (L 30917873314 17062862802968 30917873314 30917873314) (L 31863445189 33341632596 31863445189 31863445189) (L 33347194084 5005819820644360 33347194084 33347194084)) (N (L 23257750155 213919 32005741676 23257750155) (L 15183667757 53516316 15183667757 15183667757) (L 15421268400272 15343537888264 15421268400272 15421268400272) (L 15195230769 31979527176 15195230769 15195230769)) (N (L 28097979017 55617571 28097979017 28097979017) (L 127681 33327476766 127681 127681) (L 47691 14522128550932 47691 47691) (L 25854794590312 8174475721856014 25854794590312 25854794590312)) (N (L 15482395 8947707548285968 15482395 15482395) (L 50684577 15421642156072 50684577 50684577) (L 58981 55397414 58981 58981) (L 205077 46743602 205077 205077))) (N (N (L 39654023 210263 32793749546 39654023) (L 10488934528992266 7190414149841944 10488934528992266 10488934528992266) (L 8318658068973708 8457467897872438 8318658068973708 8318658068973708) (L 61707947 11428943645704 61707947 61707947)) (N (L 10611334663 13426105548816 10611334663 10611334663) (L 16518490708112 14593515615260 16518490708112 16518490708112) (L 29718055573 14527762571272 29718055573 29718055573) (L 32408707761 16239308101644 32408707761 32408707761)) (N (L 11415071237 13426116558906 11415071237 11415071237) (L 13081846043802 7895889108576286 13081846043802 13081846043802) (L 128735 28366159920 128735 128735) (L 66975475 42018836 66975475 66975475)) (N (L 21650814615 25807585296 21650814615 21650814615) (L 15695472854148 33331146796 15695472854148 15695472854148) (L 124611 58548272 124611 124611) (L 218399 16798732839016 218399 218399))) (N (N (L 20573393541 221537 8390122004863024 20573393541) (L 6051088909 8951419473799192 6051088909 6051088909) (L 107089 8741142436823098 107089 107089) (L 31869737645 8385168833792008 31869737645 31869737645)) (N (L 74257 17948 74257 74257) (L 91813 17482160576540 91813 91813) (L 111315 15346760174604 111315 111315) (L 125557 22853735436 125557 125557)) (N (L 40185479 15421668114516 40185479 40185479) (L 8740697655 65073192 8740697655 8740697655) (L 24422941 108192 24422941 24422941) (L 6885977045520137278 14315704852516 6885977045520137278 6885977045520137278)) (N (L 30241275537 7261194137665552 30241275537 30241275537) (L 21269001 27696602166 21269001 21269001) (L 62245573 15971289976900 62245573 62245573) (L 204075 22860026916 204075 204075))))))
set_option maxRecDepth 524288 in
private def branch1part0 : Prog := (q (q (q (q (q (packedGroup 6 0x45f90fa45691924618e7a3bb8d623b9648f8799159922c98e1e789a940dd18e40d64874568e81920e3a645550bf46390be27e647f3978e662f1647b2a7a399418d0664186477466909f452909d91cc2ba383a37591bc0ee0cb646b0ae8325919c15e77063ff2ca87228ff64631cb8781917ca4e2bc8b49916cef28ea8b49915c9762db64532ce874686a49cf0b689cd913ca56912cc563a24b4329289422d064472668add910cd526bb643f25988f590ec9ee20564373aba39990ccb1225a8b6190bc0ee0c864272cea4258ffceae8ffa19990aca4a2518b45287ca1e28ba4271caa1a9908d18e462a39d907caf28e462ff264a2fd906e3920ba90fe0ec8fc34198fc1905cb1225b8b65904c63240ed16240e640f2bc8a528e48326902d0ee901d1623e364033958e4e2f163ff86ea3998d3e34e46263fb2cd873a0f78ada3c363bf8ef8fad8fdcec23af8bc58fcc03a06a63ef2668ebe37e4f832648f818facb363b187463c663e72648b1627363e326489cd8f7cbea34163db26489c58f5d0fa43d63d33e88f89045e1c60c94113044801a045635b31ba3598b2cc2a2faa2c98f3ce1a3898bc58f2c5da1af63c717686c58f0cd2e34d8bc58dbcb268db63bf46390e58eecb3a1cc83120f7636f2d290e64638fae462a36d8e3cb2e8e363b70e181ca0f66377291898e8dd63b343d90fa417637b8de90a98ebceae867a39a8ead0e68e9d18e46263a308083a58e7cb26392870e3bc639b2c98e4a1c88ef18e5c73e0c4a1a98e4ca522d2638f2998b0e2da638b45f91798e1c15e03b9c818e0c81a8dfd0aa41bd17e41b50af45890ad8ded17e464637726c83268dcd0aa45f8f898dbc3b227d8ef18dacec6394a3672cd872e3c3636342a917e3ec635f30a8f098d6ce522cd8c6a2f18ec234b8f093efd0fa3ef4fa345f8fa18d5d0f643e91698d4cfae8d3d18e4144d132cb8d118d2c3860f7445b01c84598d1ca5e0cb634304da2358cfcc4a3118a318ceccb635263373b18e6a3c344871108c4a12163332ee8ba203084818cbc08606a632b2f68ce18c9d16a8c8d0fa3e5631f04d81998c6d01e3f163172fa8c75892e24a3f263033108d4906bc14a2b741a7069801e06b4ff732a84d93f8cc9e15a4fdf326a3012ddc0ae10b8fde11d8b762e084568bda3013f7c42e3f78fe245c91763f18ff61158b7a8c063135b785da5b8630f079a30b0328a31885ca06282a215411d132411630730a8d498c0c12a13162ff2c389cd8bec14213762f73fc8fc58bcc01a07962ef14e813613562eb1dc85c18b9c12605d62e31128ba22ec848a00c85f98b6c44a8b662df0e8a2d18b6c02e00e848a2e985f98b5c42e2f884558b4c11e08181698b3cd5e34062cb3678c79121c0da12162c73278d058b0c3920e380498afc4361a5876a89762bb2ec8d493c7cf1e00562b70e8955d8acc20616462af0e386c58aacc0234162a735c8c658a8ccba2b747c71e388a21f1629f226887e2b7501f45c901d3e6c32e3d1cf463e6629b2b488b58a5cb8a446917244062838a0901d8a4c78e1f1628f0368a318a2cc2a31e628730a8c758a0d1724104f2332584363c8627f0338481892d176403512b11e847e00b8ba21394f23049885e338911a3c8a2493cfcf3e44a4fe745c8fdd3cacf2a3f9510f2e28f3e443627b1e480d22398c3e1f96277340a2733288ca62b7626f3278d4989acfde45c9009899d1763fd626332a84dd40ac29e1724f333cc9029897c3a204985061bd84be3fc9041896cff23d262571e3809a30387bd408c78e0268c0e1f04f8329989d13cecf3a3e04ff345c8ff122fcfe245d902122cc8be2ab88b1894c83622d624f05d91263d5d0e23d5624b3fc84c5891c43e0268c0e11a62434488fcf4548fcd88fcbda01a845d88eccbe05384e1441cf2a4418b8988dccb61374d132c38a622d94d0b3428b92344623310d80ae11d41f74638fad07cc1f200b81f5889e22685e622f24b8c56855622b02a8c1e11d57975e58e0e5e062278608d6286162230518add887c14232a84e5886cc423278d59885cb2e2d78f0a2b488e9884c9f20ca56d34529075321cc865948c565934c873178c625b44c833218b8e320620f2cb89922988a3173dc49e1239cf5882cb2e29b8b69881cb2e254882e23b620304d853a06661ff32d8d4d87eccba13761f71b3a1f33b38eca2f161b786d83ea87bc3860124cb332c8cae2b761eb43aa1e745f90a9878c38605461df2bf89ae0e990ae3e9d1623e961db2bc83a62d18fa245f90e9875c82221950a320f88f93d0cf4242849eb27d89ea3bc61d33b18f11873c82e22a4d5732d84e5354cd562e88d51872c32e871cfae4638f85870cb2a0df8eba0eda1bf3bca1bb3ef90fa46746c332f8add1afc6c22b686bd86dc3060e083e986ccbee31c61af2ca836e86861ab0e283dd869ca5e3a061a31c2a199867cb1e28e8ae62d2619b0bc83b1865cb1e2538a522d461932948b4104ec13204e8add863c42e116618b021819d) (packedGroup 6 0x870cb0e2d861b72428cd273dc8622329092420518f2c8a5b545fc91a94c51772c7a40d10dc43689751732cea1b5458c98e877515f2c7a1d9454c37e929514b161a5353c8c50e3c851371c7a1c144ccb3290f512f2c7a429116cbe6116512b2c7a45d447c44644a4ff71118ff5445c49a73d502b10e9029442c4a288a50fb10ba23d0edcb2a0ed446f10c846d2d4cb1e2d445d310e85d1173c43a17345d710e85d5172c43a172447710c847511cc43211c44c710d84c512fc43612f44cb10d84c9130c436130445710b8455117c42e11748cf2c888cd26cc98e26c49ab26389a92d3cb1e2d34ef32c98ef10ebcb2a0eb43bb2ca83b93bdcb263bd4eef2c98eed3bfcb263bf48d72c888d5232cb2223248d32c888d1114c42e11450c343e90c13dbd0fa3db507b43e90793c9d1523c94f7b4548f793f2d1763f2510345d911d423d14a4234f6b4528f69431d1624314fef4588fed438d16245750cb45f90c9421d17e42150cf46390cd413d04e44d50df41391153d7d0e23d74f7f44c8f7d2e2d1722e24f1f45c8f1d436d17244b4f5b45c8f592e2d1022e250d74428b892a8d0de2a850d34368aa1433d0d22a850cb4358aa127ed0ca27e50c743189f9430d0ce27e4f2f43089f9005cf2e0054f273c98015936ce3e3ae837e9364b432c78b41972c2f20eccb2a0ec65c72948b472c78b45970c2fa0f74efb2c98ef9869ce4686961a32caa1a18d7cb368d764172cba4158d2cb3a8d250b710490b53f7c4363f762fb111a2f989fc44289f6343111a341887c44688765bf310a1fd87ec44687e61d32cda1d1428cb324284d571118d551edc78e1ed47c31e387c137ec99a37e42a726782a511ac43e11a448b1108489135c4461354b6f2cb8b6d2dacb2e2da4b672cb8b652d8cb2e2d84483110848111fc44211f447b1108479275c99227549cb26489c9274c99227448431e588411eec78e1ee65bb04ca1891efc78e1ef48ef2cc88ed2dccb2e2dc47e71e487e5139c44613944db11184d9138c44613844df11184dd23ccb3223c48eb2cc88e923dcb3223d48fb2cc88f93c6cb363c64f0b2cd8f093c4cb363c445fb11285f90f9cb3a0f943db2ce83d986acb3a86a43df2ce83dd0f8cb3a0f84f0f2cd8f0d3c5cb363c564bf1cfa4bd8fbce5e8fb623b111a2390facb3a0fa65b70eb8a9a23365b33428cd27f265af0bba1932948b1e0cba40a86465ab20b88b5969cf9a43f65a39208e81949c27a044635f399a35d271cc6227163b72cea3b593ccb1e93c64330dba3fd907cd9641ce52641c63932cba431459c7ce875880e41bd06e42150f78df880941dcb1e8e48f8f43d90ee43e916245a8f8e94e4f972c7a41d271c99203d8a5e45989f627b832e3e48f9645290fa41d916a2048e8e1e68dfe271659f2978e0e925a59b9238e85965c1ca0748049925ca5e2c2a49594eca5e03d8c6294e65930bea4512d2cb1e2d2658f3918e81929c2ea92951672648a5e318a58a3a289f2459916a45290fa41d8f96204831e1e682aa272658b29780f6318a5870cba3263a265832c4895222a657f0fda39595ecb2a0ba83b195dc942365634f8d3876d95cc2aa8f8506745890713ead0663ea653b94e832d95bc6d65e8656b3a29156462d18e2c9918a3bc50274549025959e3563a265630579c91957ceba2c9871a3928ef1956caf23ae83721c7a36f8db89e2277a1bd94cc0f294c65573918e89954d09241a654f063804926bc98e26b654b2cb8b6a2d8a54725d8415950cafe94fc2ba8dd63532caa35194ec9f63a25ec77b183a27836537316a0f994ce4fe08c90724588f6594bcc5e83e652b1f3881592dcb0692d65274589141939e4925e74faf1c48e3e2ca82ea297a4e63eb4f3700590e23cd65232bc836e906cb2a9066237111a235947cbea2f1651b0ba8325945c0ea0cb619b2ca872286664932cda491944ca2a0d9650f5b48f91942cc827f05d17069815e7864f734198f7173fdd6e73f849674550934639091941c07606662632cb83f629c8b690ccc446898431f0cc89e20c765038e9913993fcc6229580f21f3891a2055147452914593ece5631a8ea593dc7e628c64f30bba40d93bc7ae02764eb2cd8e523c3646b291a469939d18e41491563e1876e3a284b20cb64e33188e89937c2ee18d84a20cb64a73ad8e3e93649cf26489cd45ee4a645e64db1c7a1bf2c9a1bd92aca5e92a64d70c8a4d32c1815e3e9cf8e3e983a5933ca5e2c2898e0ae8e0e26ca4cb9238e81931c2aa0c8649726382ba92564c30b782ce01264bf2ce83120e283e992ecc5620564b705783a592cc82e2b764af2b588b9916cb1e2bb8eae9164faf3eb918a0ec8a9e3bc50ab2be90a992ac3268c98e818cdc7262cba335929d17e45650ab3ab8e3e2638a4238390a9928cafe0ae82ea8dd643b90e8e7986fe1be0ec649f2ac8ab61b1649b263a49738389b18e5cb3a8e564931d0a3358d4c3b28d4876d915cc563349fb5461c8da07c50b72cba45542ac9b242a90b6)) (q (packedGroup 6 0x94f68ef0dba579a3ac96e2db68e729780ee99a68e338fa4cda37c79e7e864cb93289a997cc7ce97c68db0bc8116972671b1f3a719a35cec23c668d31359dc9a33cfce3d368cb157a21e15b68c72838b69772ddca14484fa1499de9772e8c677285067fb68c713c851a77168c3a30965e1c797f1a30c71a1c89661a2fc2ea045a579a2ec0968a4671b03ba719a2dca822d263ab8ea8b4530bcc3230b8a31a2cc4fa144a089a2bce4aa158b45a2ac2ee0c968a771b8eda71e68a31e789ada27c72260065a33aba5a23bc689b38f8e4663568973a0a8938d58b45a23c01e137688b1e7a799a21c95e2db688315283319f7c1369f7687f2a18a8286f687b1348bc59caca423838afa9ca687725a8b6da1cca0e0f7686f920a55da1ac8027e86413392a4124656267899900d798ce469335d877619c960869e61a19c94e2d3684ba1297b1a18ca062d8685f3189d75a16c7225e7685746290e5a14c0ea0c7684b55797a6a129485a13ce0e3a0684b19fa82e5ef68470078105a10c2ea0db8a460ae8afe9c289b242990ba07d8faa8e883ada0fca3e98a683b1e79161871e1c686668370228199a0cc142012682f0aea3758aaccaa8aa682b0baa8270ae9175a08c6e65f1681f9b988d5a06caae2d8681704d84dda04e6be439680f25588f1a02e3d686765d7975a356867680703c8231a00c79a22b67ff43f8f7208c67fb2b98b459fdcd3e23a6683383a6819fcca2e0fa67ef03b8c569a767eb30a8bee2f167e732f814e13767e340f903a3efa47b465a4798dbc37e1c78eba8db67df2e484dd9f6cbfa9f5cc9e2f1619303aa1919f4c5da9f3cec61b167c703aa7c645aa3220cb67cb3ab8e3e3b98e7a3588eed9f1cc5a3a366979a5832d9f0c1b608a67bf06d83ad9eeccd255967b703aa5ad9ece0de2699ecd9ebcd463508bc59eacbfe1ef67a73918e85866c36e86647e71f98a319e8c79e85465ff0bca5fd9e7c1b6998679b2bda1d698989a99e5e59a26a67934388e899e3ce7a43091699cfe73e0eb678b30187b59e1cfc245b678345aa3d62d2677f04b81999decec63c6677743890669736703334a70221867733938df99dbc08e1ee676b2b588b59d9c08e9d8cc061f065371f3a5359d7c1d6012662f98b89b19d6c7c22ff88b59d5c0ce122482b318a555209c82a20990d5873c956873675308f88ed9d3ce523c2674b17c8df99d1ce4a984643b41990e290e6743303a2919cfc9f2233673b1c5837e97267379b38f899cccfa20e966cf057a6cd9cbcc2a35363831e78af68e089ad9cae4ca26c65db03ba5d99c9c08e1ef67232c982ee39290c24678eed9c7c8ca91d8eed9c6c2ea06d83229c5e4069a1671304b81a19c3ca2e0f767071f381b69c1a6859c2e37226c67074198815884c81a20589a688467032a58ee59bfc79a0aa89c999fe67e20366fb2b488b997fc37e97f66db3ab8e3e9b6518f0ba81b646366eb34281a6334a6e99bdc7469bccec63c366ef46582ee43166eb0579e559b9d09e3ee66e33aba6499b7ceae3bb66db3488eed9b5c08201d88b19b4c8aa02387c19b3cb063e890860e98a9a21966cb0218199178ce621788df99b1ca963bb66c32a78ef19afc1f68e9a47b91ea199870ca6287066bb2f1a6b720e8d3223a51130e285da92f86c61af8ece8be510344091119acceae9abce3e3bb66ab1fb8e799a9c6ba2b766a38e6a482869669f99aa326955669b0e283e99a5cf4646861b32fba1b29a4cba638c668f206a37f8df89a9177c30a177668b050a2359a1cfb6426918d9a0e66a8c9a1a5992c722992a39999fc9f20cb65db315a5d999ec9f220365db20688161e689f227b832239e82aa976667738f8ef195ccdfe95c667332c88e2210666f1e7a63999ac2ee0cb666738fa459998c7ce233665f02087b990ece0e315a439996cbfa341665720c8add994ca2a23b664f29b8b71992d19e3ef83b9991ca6e2d866430ba836e0eb663f3ab8ee598ecae6383a19e87ae1ea26a66372bc8b4a0dba63343981f60eb662f87990ea2d2662b1e789ae218a62742390b1988c9ae87990ea2d150f72bd879e43d89ad987c8ca3628f433d0914d41bc80a41b8861982e60a3c6661b0c18049985ce3e984ceae3bc660f0f6838a1d4660b34588d5177c5de0a9660730187bd980e48e26a648720b88e98ddca463838afa26ca37687989f692165ff3ae871686f47f33918a462638e0e2bea1a6455915a42fa1e61fc89a9892e18e892859d97eca9a23365f70c182a597cd0be42965ef31084891a8c6a2433642b2c182ba91a879e90a50d73cd90d597acbf21ef65e735888c9978ca5e0aea4968dce3720c865cf9738e79977ccd236265db37f89d53c7cf1e3dd65d7383a1a5974e3562d465cf27b8809971d0ee2d465b707d90e62d4653720888c994ccaf297164a78f6a3e20b787bd917c0961ef643f20b88ed90ae37226b640f34888c9897cbf21ed4f273c98f4d88fc0ba03188ed88ac07a02089c9877c0c628c61db1e9a3d9) (packedGroup 6 0x5c4c26e08f891269756432cc8b365de93a609b819208f97665db563f2cc8b3a590936609b819208f976658f570f2cc93865c4826e064823e5c397672419a5d4e7d7221d59af62cc8b2e5dc939e09b819208f97662409a5d5c8c7566e88b2e6dc978a0df97221c783b63f091a25e4a55e5c6913638f866a5e357930df871e0ed8fc24689792957837e1c783b607d90e62cc97128eb91355e4c37e1c783b607d90e62cc913638fa3ae5ddc66a5dd57230df8b322cd8b2e5e4977a248a2665c8979a43981f61a583b55e6cb362cb97922d48a4e19a9799899cb362cb97920df87168998a4e294979a1a09481899cb362cb97922cca5b65de623328ea7f95e2cb322b08abe2cd8b2e2a98a0288c97925de974224886ce1b285da182860e1be97228f882f2899978988ccac22af8b2e88c97361b385da5c682f29b862332b08abe88c86fa1b296e188ccb322b08abe88c89f639283ba07d90e68eb972e5c4a85717686cd8ebc9de2488b5188ccb3288c972e2488aee3aba8562d362332b08abe2a98a021b385da182860e8f8a231899ca3a9fea3be0ee62333aba45a2788a3a99297156dccb3a58b47576bd87560979382322cb322ce962e06d96ed2e0cb322ce963606d972d1d5dba204a855a6bd84ea2cc8b361d587668eb81fe89985923228b823258c9a4049c5e3caa2326dcaa833108d598ebdaf61d58b362cb8b3a2a98a021868616198a3e2678820e4d993a64e793868eb93991d5cac22af8b362cb8b3a10785fe19986ce1d5aa82aa1c76a6fd6a8354f86e65c941eb02e81e9a9fcb322cb939e4e589064e46a7b2cd8b2e2ceaa79899e2661645af767d855a6bd6a7b5c0962e5bda55a54c6a772cc8b36a9ccd5e3546a6f310a27d6bddaea1868eda6bd6a6b0188451a99cb322ce8142a98c0ce07e6a5f29c8b69a96c0da03388eda95ccaa14fa2f9890cbdaa94a2423386a53018a18d899e266131626b02b8c1e166a26a11d6a4f29c840a90565b706d892296d83b5a92c7ce24488cda91c07608ea9ad652c92a2449949a7ecc9e340433b02f833aa7e6a431e7892e84f6a3f34e87da23a6a3b2fcaa3702087c19f0c90e9f06a332fa8bfa3a96a2f2928b51a8ac96616a8dcda89c0cea636a230c487320fe83e53a1ce463188e85a87ca56315a77503fca6a03f82d60d96a1b13684e604d856d7f1c08297a5f637f19f6235f9fb9a85c54202281a994fc5fa18952ab139855d48bd3024aa91ee94f922d45fc1b645f6a1345190f17f6c02600f8199742cc565545ce774284aa12784b27395d0b7f684ae1259d09a83ea0ea845fdb7f69ceda84e0161499e19a83c5121469ddd8bce2f2067608382084f21449ff5820e00e13ea081a82ea0a78385127756a0b149851a8036a0734f897e3766a034f4815e61669ff7359f1e1249f01a7ec07a04369f7a7d9ffe1499dfda7dc50613e9ddda7cddc21499f0d776ddda14185267fe5ddb77e84fa7765df31429df1a7bc24209c88ed833c01e00e82e1824c01a00c82e104fc3c204f81e5788e0ce824850678860cf142853277b601b0d28101800e002144851e8066003800852a83369eb3008469825c69a82569e73dc90fda78c3f20f769df0578235a76caf295969d72548b6176bddae13e9da5a74e016777852281169cf7709fca1439f45a72c6a67d16893a248e89a71ccb613669c312b84b27f6c4a27f665672938c5a9598b499d5cc429d569bf3c48f16399a3f5a6cca2a0c1830ea6c88eda6ecaea2d165971cea595a6dc1e2a6cc1de01269af04b819da6ac13606769a7294894603b8b52902a669a68cdda2368dc9a67c092275699b024809a27269972ea8bb635369932e48d4da63c48a3998c423c6687f0bc8e462938722a1fa813a048b493c7c05695e83ba2a4836e0de837602990c60b1878a3c7698b83b826e7866573438a40695c65d32938942974a449a61c43210e8635a5fcfba4278fb62caa97da60ca5e31580ee0cba50e206697f06d87ce431a97b2a288cd9cce7323ec69772978325a5cca622c38b69a5bca5e9fb6573297a5728694a972a588c995ce5720c9696b8e98eeda59cab22ad86c9920ceae3a0a4823bb6963057893208a695f20f8049a56cad60fa69571dd9f69a54c4de32d8caa374694f021808e272694b315a175965e91e965a1efa4783e60f8830e87b694791f8f15a50c12e07b693f2948b498d9cec68d950df4378fd9a4ec3faa4dc72a1e069337d2869a7cc692f2b488a9a4ac38a0f86357869a3563e569271f781d623b6923392a459a47c3820c183dd98bcae698b65f70e0a5f5a46c72a0f869173b18a1e3c369130e08adda43c076067690b20888d198acdfe92a661b0c3a619903c92e20887ce90365e724b8822979a629a3acb12a3a69071e7815e9e669030bb82ea54368ff3918e3e56b68fb9c38b6a8feca0a283a3f99c3cab62ac873a9c3873a3c3540b2c98b2250264cb383a4c9a1dcb12a1d68f7391a59d966ca4296689b1a3ccc567f0653f2bf82ee))) (q (q (packedGroup 6 0x2cc8b3616a828209497663549bee6f89a5623196ed675cb2e6c18b3a5e259d3a338169670dc3e6d29c6e71d885a3598c8e89059b72cb8b3a10859a32cd8b3a1d757532b08abe2cd8b2e2ce975217f86c61d786661079b05607c48200d8bc55ddcf5605a57535dd97262cb97522cd975e2ce963a956953d5ddcb3a5b886d65408b2e2cd954e5dcd55a2bba36d5d9cb362ce9baa2cd8b3a5a6963a1c7975d5a6cb362ce87021c1965558fc7221c696994e5cb362ce902760596661c7984d02ac0aa5dd47571c598ed11cc7be115cb9213940a3030805b3108481003cdde173400b13a981e002800e58f805a1148fca40380a2166aa7671d40a32cc8b3a07f820e5e4400f002981e15c963e1d5800e158855e13a80a26e599d611c84ea1159a662dd9b7601d80c204244572cc8b3a68940a32cc8b3a5dc80a26e499ca1159a2669844575dc8b322cd8b768869b69028cb322cd8bd21158fca40380a2668902665f8b76886999d409cb322cdaa722cc8b3a166898307f81f1028cb322ce90262609a262f484563f2900e028939616549832cc8b2e2258da20998981028cbd21158fca40380a216693973619b8e6978b766d850272cc8b3688640a307f9a91003c00a58f84ea003854a68797726858bd21158fc63f980a24e599fd028cb322ce8c1e11d80a202b99e605081f9003c00a607857258f875613a856e6a78fca403800d3cfcb322ce8c1702e81f9003c4ea00381fe166aa7667584730979aed003c4ea2cc8b2e0038596357aa767178d822619c2d07acb322cd8d51003c76a2ce8b3207c876613a8b366a78fc64098fe61d6875e134862a00393963548d5a3578c161668472670400f2cb8b3a5d99aed002d81e58f84ea2cc8b3a68b9b72002854a00381ea07c8f3d07ac1fe07a859a35a99d15d9c66610950272cb8b3a6b49a8266d4f3f13a963e6079a2e6dc800a152800e2cb8b3a5d981ea4098f3e16587666a78fc63f999766b65a9f10b845a11484568b5806a2f48bda6a75a931d98b2e2ce9a920859adb6a09a356a4cb2e2ce9ada6a0c35610941eb07f826607a8599670cc8a691576765f99d235a8c8a1664f3f13a963e6079a2e6dc800a15290261658f3e16650272cc8b2e357898607a4f3f6079a2e0028c8a1da8b362ce87663cf9a466958fdb191875d3cfcb322ce81f208faa666ae400f1529b7213a8b322ce800e07a859a07f820e089976507acd7635a9c29003c4ea01684523f68f3e1529b72003404f2cc8b3a5e4400f13a8b322cb8b3a0038846064898635785961d984226ba8c8e8ca400f2cc8b2e25f902625e400b58f981e68b9b7215c875613a85620028fc63f98ff22df804e07a87fe0038896670400f2cc8b3a6e38c9a3f784c6697811a0039776a989b61696cc9a13159c32cc8b2e25e9a5a409cd5e07f859907adb7213a99c235d9026225819207a59c313a99c22cc8b2e16681fe69681ea24689466578cfa6515a5b2cc8b2e225897d07acb322ce81e9670cb322cb8b3a211902616681fe25f893207adb8e6708c9a3f784c6697811a07a50272cc8b2e2ce8d5e35d897a6e399c23268fde1319a5e046823a07a404f0138c9a6e24b7f02388a29ea400b114800a115461307f819d013cb322ce9b8a3f784c6696811a0039776a989b5d002cbe22f98b7e2de8bca0138006002806a6a084c63fe90266e69a9270386126f1869a1755b9b22887bd6dcc42e13a90124028fce3fc845a1148456001805a01a8bca2de8bd22f88bda6a7854a1319a836e29a826e688a2270a8b96a7da9e711581f6ef981e14e9a2d65dc0ae5dd581f6ef99766fd963e6078fc63fc8b322cd8b3a5d885a2169877a07ca44213a9ba23f79a715d8cb362ce97621d75a2708e81f1684c0c201259772b08abe1be99761b185da5b78b366dc87225c059ef1c5983165dcb362ce96e25c0871e58b581f10b84ea1168452115805a01a8bd22f88bda6079a9e1559a1265d99ee6e99a256ead72658d87125d05a9f6749a9e7199c066e9c9c2a8e5af702b847561ccb322cd8da6354581f7118556685579b16a979307c9a715e2c666107577ba9e96e15ddcc2211d57732cc8b363678d515d8d7621d6572f2cc8b362ce968261c81b64f657232cea8c15c4cb322ce966260781b64ee570f357a9f9590ccee2f1563f1d59b494e7c0ae30784754e5cb322cd913732daa812e0c14235547571d5854268b475768b8ac22af8b2e1539ba21d58b8217f86ce6e9869a5cd4b8315387566e89af644d85fe2cc8ac22af86ce6e9869a2e0972e4e2826e0649baa241972944dc54e1d59af62cc8b3a692823e07c47576bd8b321d597224e7963e59093965c3971238f91365d8938a09b819208f972a69789065cb57632b08abea1557134e5970e5d8971219a93a15d9c1f269757634e5970e2cc97754e5d64258f8b320bc87220ee8fba07d909e43997725d993965d8826e08f892a69757732cb8b3a064976f106867a10857675c49392a9f8aea2088b4627688cd) (packedGroup 6 0x691d78a6fd59c30028b362ce965a5f0a85a1c799c25e8578b2cd8b2e2ce9b061de978a1d75a376ba852a6ad579311284461b3569b04da8815a2cdfa2f1510b10c9109109d68a109876600285b209a9b055a2da4a6ef968a19a86826919a621099b4a12999e201d80c2040825e5e4568b6919a626979a361d99a66176968a1a2504b4129699699cac22af8b362ce8fda1b15a6368d84260028ac22af808a17f846a9f786cd697c00a5b69bbe1449b49692c00a1ba96d9691c6ea00296da6e09bbe123849a1279b4a678999e7155a371d98b362ce875a68d9bf568fc08aa7a5a371d9972d689c1361355a1f2fd9a170228469680e2f6a9a59fb09481f1130cc9a13059ef30d847d679cdde17559cb1d786c566dd9b6680851267e59b7149851a6c655ef12a85165b64c9701897611d5c02e13744276c187663259bbe1d584266789a2e0028aba2a98a0266d828270f99ca6d28616186a2466ab9c7a8f89c1622b83a2269885657b59cb14996da12b84927159b8266acc36541c64611f47571d98b2e2ce841e1d99bf668b800a2b08abe2ce86660d387566ab86c60e885fe541997f1499b49109cb2e2ce835609d8425325ea8668b800a2a98a0214696da3259b4a185861a8919aae8f89c7a65f9c15325c48e12984aa6e099e2715864632559a36ef9a2e13d9ba1667cbf6665c07e11a5563176875d541d5061c2956165fc3a226995693cfcbe23cf504b41299ca1299b35412c4aa412579b017a2dd5e4dab612384aa6ae8c966b85767018811e5d8d9d2117569b6c699aa12b9bad5a2dbbe6c19b4a0d584a6678563f1e796a91d5cb362ce9a1e5a2963e1d596b55a2da1e2cd8b3a5a298c61c7989d3c8cbd63c84c9730d80c212244c732584c55a0c2060e893414e5c2ea961504b12c99953cfc0621174c8b310847d1a8cf56412400b0029799164cd22560400b1648f3e00286623229699164c00a1a896823cf97922b08abe1989bf61649a46123972268f85fe1b145933cf800a1a896825e486622b08abe5c885921b24f3f2b08abe5d98f3e5d89bf61b2876a4e5581f03384795e4d81e5e49a49607d7926079a6230d866211f581f12c997e19890155e4c0ce19884793cfd79a5d9800aa9985930508f3e16497915cbd9a25cb579b5a09bbd5d8d6820028b362ce875a5d884cea998f3e16497926d399aa1249b195e4d792123849a665579366784a66c357675a086a25d997622ce8b361d796821a89a4a002864669185921239a3d5d9da4a695876a5cbcb362ce984e4e599c25cb56831a896822ce8b325e656831a896821709a720949b055a0cb322ce85a25e446a35d986a26fd566f3238ce11a8d81e5d98b362ce966e67086a25cb9682604870a613572f5c496661c3965d5c4c7121c897f51a8cb32168972e1a887225ff81b64ed46a32cc8b361698d52168972e2ce86a159bcb322cd8b3a668939616885a65c4972e354871e1a8d66e1a89679668cb362ce99a260c871259859a32cd8b3a1c087065a0581f5d999a22b08abe1b2800a679981e5c8cb362ce97225a099ee60459e75d99bf5675c6e660959a35d9800a164981e5a69bbd607c662199866a67099a260759c32b08abe8f159a32cd8b3a1b6966661394924549849607cb362ce981660c966260b8fae52357670028b362ce97661d7976219185926079b826ef848e6d2581f5d997622ce8b361d785921d685da1a3862a13a853ea299b4a1879bde71b9aae43ea31a40a577701783a25dd577b30d981d5dcc0c21205767322800a1dc86621dd9ac26ad848e12a84a66ae847e11e8c3603099c95a6db4a12384a66e099e2405c0c211e4c8b2b08abe2cd8b3a164866217f86ce1d845931518591182c0c2167cc361204593186a8a5013c04e1649b0e12a9b69164c49e1239b35013db1a6eb84966d3400b5a6859e322876613a800a41190161649bbd002d69a1d984ea2cd8b2e2ce800a55395025dc86f5002c59e013800a182862271e859e0138ac22af86e63b69c6e15186ce5b8400b00283a26ab4c8b2cc8b3a07f8c8a5e4459f5d9969a2cc8b3a168877a07c93823229a35013d7665a6876600284ea2cc8b3a01381f207f859e16490123f3aa6a1dd9ab5167c7766b0404f002969a13a815615b804e1d99bbe13aa2b24048fcea9a9b49013c76668f9a4aa9a8fca4038592088859e6979a625de804e699577b2cc8b363688d51167cb322cb81fe0889a5e36d8985013c76635c859e07f804d5d9cabe2b0977a1b185da5a6867e5d94eff86e8efd5d9cb362cb8b3a58b96f65c096dea1f96fd5d4ce4a97f569b5b999a25d4800a055976615799c26fd8b3a5a6962e1c2a311670cb362ce86aa1d6576767097622b08abe1b2976667599e66b459c35d4800a13a8b322cd853e6c199b60a085aa35499c1675d9b66b459a366896e51a8cd2271d469f1a786a1668cac22af99d666886c66855a1f2ce9a1e1c4870e1c19685687cb362ce99fd685cb362ce9bf65c899ff5a0870a60459e7)) (q (packedGroup 6 0x3df879a37f9ab93dfca5e03b8c560cba32627740b302c83760de80163df82c140ed0e2901903a6e2a1a6a5da34618c863a377829ea7569e362185865bd69d717588be44255631b395621b2695f3998f19a45cf363fa4ef30ba8a5e2ca8e3e1c48eae3bca1ba465919e4558f863ef8e828d183263838f1d86ec1f68e9a1b9a42c0f60cb663b2e3a63939ccbaa2ef8e7281568fb2e68baa31c5a5f2ea87922ed87966974baf2e78bae31d68a304b947302e81e54c9d47203c9325a20e882a2868db3169fc19d0c09a9d068d731880f275d68bb1e794c5a28d3a603b9ce1a20cc6203d9d75a1bc11273850d320887ce43190d19b0ce8245581f68e9a6c295e539703a9395a16c12e07968572e48b963b467fb37c8e719f7c47a11f80d68cf67d388a87bd9e9c14e139675f144a0459b8ccaa138487310f8446157486b21a8a7e21c669f1cba2f62da667303a8c5a6eb666f290a49999acbfe3298d01992ccaa340663f2fa8c7298ecba2340662332a84e5987ceda85c660337a8ed197fc1b623365e702e8101956ceae95665b72e48bb238c6587302854e68562838a086f5960c65617e6483920a441956dada98565131558d09280ca022b7623b2cda23a04d8ade3b084e1920cb962ec8d01899c722899647b39182f292a41a304d81a191cc1ce9d7644b13386c9910cbfa38c640b3eda4798ebe08a1449ffd8e6e4066f163831f788f98dfcc622bd879e717636f1cba1d18caccea2f1631b2fcaa0637263133838cde98f62f7282a6f1212e38a8798b022908e0e26a884a71e61eb24a879e87a8b458bbe9faa358d01212c84a3b962df946a40aa4f62d73839c6589ac01a00781e5886c1f68e9a219899c2ee0c9a8da3e18a9e8e9a399890ce6e1f6a20d462ce3e1c4876e8d490522a79189886c71286ee6762a7a57986dca5e3a25397297939545ece7a45e8ee5819e01213ea085631ce4638f98c5716dbb27108d7271660571e4899628c5d0b3189d09806caea2d05fe705f818a0125c5f2909c5d785c5e675b5d9b78589a67665fe32e48ba231f5d6f0bd82a5743c2fe0375cff753a12e12ba01d73dca069445c7b2638af6432520b483920a0125c77a428f423654e7f8df8809277ce7e2778e8d71bcd223bea476a425c672bd8a42315879e717e6023a343e70f883e62ada8c5711ccd2315892e20887ce9875c3f2c0879e9325c2f0f983e22838ab62d95c2b2818b652a3cb268e990be2a3a675705c9622d98a0628388ee2b583d9703caf6a28577b1109779701c49e89a5bef2bca8116f8ce469595bdf38fa4816f1ca5e9455bbf292a66d6edca4a9125baf297a69d051caae0515bab0bca6496e9ca3e8e050f728f90f56e8ca5e9e9594b25099496e6c07a8065b971d1a9156e4ca3a98e5b8f1d0a7d16e2ca5e9555b87297a669270cc062705b833aba39d6ddcb12a755b730bea9e16dac136a85445b05084d510bc42e1165b63111a2ed42acb2642a4ae728e8ae69885b130be9b1164bca6264b5b5f100a8f96d3ceba1c1a6756cfc5ea8fb5b372c2a4716c9c8f623c87dea575b1b2d0894243c91463665b130fca4256c3ce66397a3f68f08f116c1cade051c14699c5aef2089cf56bac8222c0a1b56b8c38a0f65adb464a38a3b95ac31e387969605abb2988b0e8f65a631e58bb61e48baa2589a616adc78e1e58b1225b88a9672d9ca73f84a212b9fe56abca6e6a7cb122da5a931e39a8329a82da2725a73855a0e235aa159698cd4a23a5a5f35288f9695d28e3489295672dd6e819849280e511773999ca4459fe21299d0d0ecc9f60ec5a4b113852a7765a471ab8add68bea1a15852f324a89124bc5a0b25999f71e587929fd59cb7399d32803849281559c329d89961e48e5a0c08a3141cd07236659b7073883e23b597fa7e8d023288f0964cc7ce2c18a5a1e782ba26b90f64299092979592f2c389c9270c9c21f058e73358d915cbd72e5eb578b2d3a3be0ed572f06d93a95c8ca822a7a419412ca5ea1ba5552a9caa6144852a6ed4aa76c6851e6cf47c767b9049109c08e2ff87c5002d72200284265e98aa666d972e6c684fa14a9b865a69bb55cbd72200284265e98aa666d972e13c851e6c4969a6cf572f002842614497a52a9c00a1868aa611a8c02a294aa7280800a8918aa618589ca17f84265e997222cb8b3a022972e1078682199978a2cb8b3a10786661a0800a10997a62b08abe2cd98e664b95e61b799ca63b592f2b98a3a2ce992e5aca81263058e72cb8b3a107866600284265e98ac22af8b3657686de67298e564bca4238f8b3a86790ee4388e8a64ba87e318970964bcc6258e578b2cd8b2e2ce993264996aa62da87e64b572f6b0851a67d57232b08abe5e29a461be86ca5cb86625c85873006801e07e578b002978a692aa5632a84de0078136a7a997e6c99a56682852661c9bee2cc8b365eb97c22318d226f88dbe5ee597f692978a670800a32a84de007a9ea04d997e68b5a4b71b978a69199c214aa8a61869b49) (packedGroup 6 0x159491457e49e8f84e831bc97a5390c05655e47432bb80561d08e423a082ea41da8265d34e835369bbe5384e435739bbe575474329380561d082aa4f9942a536836e24a915e0558e822938e411d0c0561d08e81493ce469744e8339d8c827f08c5631897551d0c05639da2de1d08689390eae243ba40643981f69c094911d0caee29385da8c2892a2d190e643b81f68e990e2419a4069738742390a41a37f8e2e38789de3a086be3188e3638f8446493975e8f0a779390c36e9c0946e3188e8a27d89ee0eb8e4220567030db82ea0cb83ae390c0e206c8e411d0c6fa1d0a52298594e5973d53e41d9429390c28a0a18dbe16a8e425e9641b1bc86261af85425e963471c593e98b7caee8b7a30a8d18c621b9953d8d1ca4e2bb892a2d190ee41990e23a289ee1b9881654f80f650a630b53690765d162df5c9907652e61b32e88d057e9d196785d0e239e5dbf391a895717e6168dea66d70fcbba34158f30baa1ca0eb54ef034a30950ece1e17853eb2bba4194f9caee8b753372c0a7014b1ca5670f482b295882947dc9720a651b7383a58d46bcd1670a50d7057a839418c36e4584f7fa2da6753bcc38e7854e039d688ad22feaa27f246333df8fb501bc96e34440571d983aa01b80563ba87127e386ee1d78666aa1919e8f5aaf618c85da7df843a3bc943918cea86467a3d6abd86da4b18ef2532447725c88b1015c6ee43580561bb84750ddc6da293aae243f906243b90e2439903607d837511dc6da293aae243f906243b90e2439903607d95720ddce461c282f218caaee868863a3a2876e0ee8e020dd80ae307849e17588be11d405719980553c7c6eeac440571bb806e562941e0158a4eab890ee43981f640d957229382ea901832e9468b2a391870a9758f1d3dfc2eaaaf40573df86eeac486da29782ea18a85da435aae243b90e2901a51a0cb80567df829e40a902e3ce82c63839b9220089dd435c06e56250c33e1a3453dfcf7e4d54faf1b9948d3dfe4921bb94453c7e9863c74f432f4845d38ed616161954906fca72ab1406f06f831a38e86ee01b866655c40b32c4896a2d9406f3838afa290898e2ca8e461c282f2963a4ca9ca91561e1806e07d903642fa1a20eea98602c4eb31e69c5d390ccde0599dbd38ee972332c6ee56141bf06faa864678fbe1c48cca3bc8fae95e836e47d4ccb06f8ccaa5c87a1332ea8646590e238f87f3290a84d1e8c6ee50d41bfaa7a876aa78b1206fa8ea2db89521e88e760448c82a2047a30ea933653b81b607c9e7106fcf4229587f2a3aa1b21b6a9ea4fa8e0e2be82ea7e9a3760ac82be3838afa26386da0ba8b2a23f89523158f7e9738e8e46b91b64f987a2456916a43887ce8e290c29a18e4238e81be06e90d63ac8cca3b953eb39d93ea315894a63c61b31fc93571b6948d1fcc6ee3d08a56507a1b2a81a9d64d58e0e0ba8b2a9fb87f24d167ef0ba8f7d4d5d3569fb95a5a81e1b20ba896ea75aa062be8e0e7e9ce763159c5e3a3916a8c8a3461ff9fa5a81c2ea5698c561c2ab066eb915645b80e207d90620ee876e06c85720a569d71a38e7618a85da7428c827dc95862be8e0e8ddaac271782be40a861a4079f023f186ea8c9cbe611761b30ba96163839d0a5548e8e03da32563cea16a98895263c5fa77eba1b27e94f433d086ee344896e211aa060ba88fea754f43344895225b88fe1bb8f421b694253d0d43250f930e06d87ce1638c56ab68f425088d16aa96a9faa7a97252a95960ba9b366206a9faa7ab171bb957daa7c6eeabe86daa5caa9ea5c8a5e55c8e4670f9585aa7e49256faa9e54e6b131b69575ac3c90a5606b0b1c29571ac1ce469136b0303381e5abfe94e06769d7a759341abec6ee50762178858d3e2578aae2ac88ea2898f0994dc90294d6ae7439aae686f6af7293aae199bcafa99b6af321d8add70acb122549c2a9216aeb29c8b6540fc7a66ae463339182f218c903e8f58fbeaba6aef963915645a81f68f5aaeb868aae72a18b49ab8caee2d26adf2bba897293a8953d0cd963d088d5ab6c1b62958e461c282f2a5f83b9a85c2eaa856ad72c4aa5da81c2ea23f95f64d6895203baa065826ad37da9ce21299f0dab3d5321609341ab2c9ee9136ac725d8b71ab0ce763209d0a7ef56233349621aafce461c29039aaec5821db6ab738fa565aabc79eaab6ab33dc90b9aabca422bd89a97a3de1a74f82027a36a7f06d8822a9f6aab15081a1aa9ce6a1d0a779aa8cbfe1ed65cf295a5cdaa7ce0e8df6a9b1d38f0d525c1b65256a97257a1c19e5ca429e56a933ca8f4daa3ccda76f6a7f0eea6e6a9f65cf26a90b287996d2456a5cd210ccbe2106a8b243a1d5aa1c7129856a831e68809956ce0e9566a7f24388cd9e7c932208a79da9ecc566e26a773919c3d1fcc7f29a062ff298a2fda9cc79a64b6a67455a44da98cc827e95057415876da85c0eea81c1b61f3a7168d163278c9a3459b0ca5e38f87129b069eb1b69829885cd3e257a8868858b61a75e982)))) (q (q (q (packedGroup 6 0xa782c1ae7c492129a059ae6c03200e81edae5e63e15b66330dba6322d36893293a891743e7de74347c71f1a7dd5e2c36e5e26b93a2eab8fa79822dae2c7460e2a6f28748a2e9a283e9ae1eb8683e8d6e83b6b8735d8d728576b8391d88d5adfc3560406b7b05084e5adde4c28bf69d302e8106a60c01e07b67f3a60a9d1278db069fc481727889f22056b7303cab6b24c9d65a89db8a12c9b85a63e98ea89830e0fa49cf29a89cd97edb5e10097c297eab6a5ee65fba5c97b242aa5fa5ec6b6f1c69bbdadae8769e46b6719897a58bdd7b65e797be8bd9659ad8ccba1386b5f2938b51ad6d0928e988d1ad5ce0e9b06b5323a88f21f781e5ad3e236ad2c02e1206b4701783a205a6b3f030810dac0c3a25596983144852a1499e111f9e33e1f9463b3928639a5fccba13668bb2ba893a2d366c7251a8b93c6ce6a3c648d323588d227ba6c5705c1da70583fe2ab8ab623b8a2a0f65b4f439a3a66d390ee38f82ee1c39039a01cec63c267c71aa8d559e9d166057955d9e4e7924ea97aa55781a691967935ea897634497b23839fd255782ba1e79ebe2709fa19d2c976993673b32aa2f98bde87e5f0a3be5e8872e8bd955eabd90ea879867a521a4965ec90ee90182f24389b8a8ef97a2a1f97c21cb90e640d8a4e391a57292785c693796d98efe73a8efaaf59bacaf22d2666b357a66aa3aa5b396c97a999acd5e4ea8a725578b6a2c4a6ea5ea65fb0ae955d27ac7128e981f627a61db160a8050edc92297e90e60ed4e233888a668765c170ff9c153a1ca563a141472b581458b8ce629d2487f21fa669703ca3e7034cbf32fa7a58b6c6561aaa2da8b884e59ddca569e464f793ea4f5884ca5a884670b252a9819c0ca5e9f1643b28fa4399a3c91aa5f6683290a68197fca569dd642b28fa68d74eca4690a5933291a709459c9024594a87242993129fe70222b49db3b69d390edc1b6248ab3e2d48a8629f89da0eda6e697f4a9f050ab0127ac3b60ee8a9e27a6b43251aa2dacfc9222d3a5fa43943b307da3a63bd8efa2a783b16c6cc5e6c6539b03b93997a1c7961e388b9763dd8e0869e85acec0ee4e86b371f688ed8e0c82e8e06813253a7b55c8ca520ba8722392a8125c88a8686f6b33299a3e54f9ca524f965af03da5adacbc036010879207988ed97ed09207d81b60ee83b627ca5f9acaca52ab86ae75c882ea2938e3e86eaae5aaac08aaaa6b270809d4dac8c8360546b1f34fa80dac6ccfa22d6aef2538b51ab6cc563626ac325189124ff6abf256aa9f20b88f1aa0c2eaa5d6a77267899a17e6a6320b895622d680f20ba80d92ccb3292c6a171ea89c98e6e39a43b6a07044a9eb320911598ac2aa98a69d720c84dda61ce0e39e68bb03b8231a2dcb32a8fa4472f1a1f2911473739a87363c5673f20881b69cf67f7259a7f5818c26e09a8dd944cc7da44c45ef17b82a5757dd5e809849281868973159b19a20c7da28c684f19997f5a0ec6de5e942f7316a5550b2c2f60b2836526cc2ba26c54b305594b1902e572902413b04e81a99fbc2ba60f5c7b2139c799e3e2562755b0f6c38f0d8a4cbfe8a467877d1850a7f267837c3848e7cb49c302589c1886ce3e886aa6595ac94295a66ab569879e56766072508b5195dca0623b656b439aa2d926ce4686ba786913641b315a575868c9ca981a3e12a0ce3e6ef8e8a2a0a7816efce3e95a59270aea8bd62ee8ba52f505f7389f0e1249f2d3bcc2ca3bc4f7f2938f7d1c2c2f21c283b93dfd052417a3a68f58f7d52cc2860a681b223f88cd3a3ea1236540ab12680a9390c44a11186bd18cc63286847eb2ac8f0d1d0c0562ca8e8e52c898e3838a421d0aa4e6498e4264d9bbe62e82f239187ea256991e1f38c569e347eb2908e0e2be898e3158e7a9e5915642f87ea7ec4e433a38e4252c8a422be805690659270158e8e52c8e426498742a939841649c972649641bab890ea879a41a926a43f0e89dc1649db921e6a41a22c8cfa3a054b30158e8e1d0aa4e52c9926293aae243b90e26ef98b620a974d719d0e296354b30158e8ea938b1629a82da8f8984237f8a56015aae243b94b243889dd642ccfa62fc5aa15b4e8f01598360158e8e6ef990a3838a42719aa7662f590b015990a60f61eb1b998e13a3ce8e06f8741203c7ce240880d642e9723a3e43e2938e8e0158b2a6efa1ea62b990a0bc8e462638e0e6e4aae243990ee42f90e29aa61eb2938aee60f8e0e87a5bbf19987415c2cbfe2fea3d91d0c7426ef4e8f01598421d0a7ee0158a4eab890ee4388e8e3918e8a52ccc625b94e8f293aae243b9066438874201594b262b8a6a0b6970a24a8c623a38e8a37f89eeaa089d19fbc05619994910cac32a9d6e50e94a672b02182e11d0ce420ba9b36015983ea5c87419c0cbfe341517b3ab8e3e45e65d32acaa99973cb162b7643f01598411d0c0561d0984145dc95a90f47430158e421d0a41a0ba9dc20e89175906c1923a047430c687418c2dfca98f9fc18b7c6e66055bbf) (packedGroup 6 0xb08670703ba7059aecb3e16f628f2898e4e9ae47e78a387e539fca3e1e789021f38e7da77c2ba03b9c0eaaca9ddb18e1c28bf9aba2fc809697a896a31e6913267a911b17ce5a28c46c31b086d1b16c12e86263d38f4a469b15c036011831681551671e79165b14cb36322a7de2b2a74db13deea12a9f1db12c4a67ba6c4716b8781b10c6463226c3f02587b9b0ec40a9d259270db8a466496c37294a5170bba515b0cc47e3228c463c56c2f11f981e11e8baa006a1ed6e9c0f60ae9ba5b0acbee38ca48f2e98c7d90ac0f290a4e873a1a48eaab67b724ea7b590acaf690a6c27100a395b08c40a6b46c1b25aa1c1a2fc36ea2f6547a5ca5468706c17ad481f19c9c88e97a5f3b23b8d59436cbf29c94d2b4368d297bbc50ab059eee33184ea7ce9f3e687a9cd7ceec1a730ac167bb84ea89188027ce699f2c5a99db06ec1a1479f31b06ec167bb84ea01f8cc6a738262b066c1f02f83460406c1ba118199679c29e6796c171409f45b04deee1429f05b03c9a67e86c0b14a84fa7d06c0714185267bb6c031419f45affd1a2afeddc27da84f67d165732ec8d0d468c4ea0694fc30bba5713eec7120ec48d33f091a23ee909e06d8d222346b8fae39c0da67c09aa676bf710a84220bea699875e61a28c54b31f3882252ca1d5235c7ce24688d5a79e9e68766bf3290a5a33838e3e9685c4b35a8d7e7126bef0ae89adafac41e1d06be7383a62dae3d0a6424a535ae2ce529bc67c3104a209929cb0e2988e2a6aea21a929673f168a9399a9c6b69a949b32bf89b13d8c15e9cf8f629f0695f38aab31a41c076041a88b00b819d0e9cafe0ae83a59e9c91a9986793394a6f599ae4c28f8665b0e282fa0fb83dd97ec2fa0fb9ae196cca56383a88995bce2a27364e730b8c79935eb8e2d34f9f9cf8f9d462c2ea462649b43887f1415e406415621b2fc8ea586cc8da3545fdf18386bd757ce521faa209745c6e654c5a9f6a79fde1289d5d6a7c44e12b9d5d63cc36e06d98f165dc7120baaa7d3bece3e3be57c33188e3ea2457bf11f8c8aa57434fa5c834e8bf57b72ff888a1ef413304c819d5ecc2fa0f657ab16393d55d8ddb20809cc5596c52e2f69761463cb8e86c46a796da65918cc6a618b97f116fd7b616f9486463955e103863116fc5be5ed5397316939516fd55e16f86331bb97a516fc5be5ef97b20c6918e1d9a84a870955e100965a0db82ea10493aa29680ee18c895293597a95ecc31a1d9a84a0aa972f38aa2fd18cd3aa03b8a5a5cb98f116fc31a16f8766a12a1c218cab665e7463346384124ea80ee5578402596836e29798f25cb895ea5b97b916fd7a6557a56e16f97c218c97afae297a31d1838a3b186c916fd18e18c83fe4ea955e16f8a5e38fa4ce5eca1c22c38a6225a895e5ea81a65eb8b0605780ee724916665d879a1b5c61e6ae463355785be5e98a5e0c6918e59684161b5836e25d97a218ca1c25e797b292482ba5f08712a2f45bf6a797a65ee918e55785be0ffa21916fd55e5ea97ba5e993aa16f858e7455a9f5e997ba39d8b123159a9e2d8896e4ea85be1638c8283e5a9f5e997ba4638b5e6a783fe557a21b596a21a1b5a49a5f0a4e65e85a9f5ee97a64ea85be252858e83b518f6a7948696c8b12296a66a5eea8ea2da8b6e4ea8a6e23f895203b97be5eb8c561f3a52a41a81f6424918e596a5fa5e985be1639f6999ae87696ce5b25ea9a9e521a9725ec8a462bd879e99a97be9d2a64e4ea895e03ba7a65eb666b96c9a9e9e4948596ce5b25ee5a9fa4197be6a7a74a99a5a9f29c93aa6a7a9065ef97aa2c0a66a993895ea5c97ae55797b21e7815e28f916603c96d9a41e66a29c8b6a29c8b0e5ec8e0e290955e02c97aa6b488fe25789765eba9064ea666b99a97b9af8cc2e1f08a663206bdf1b99589af6c3860f6661f987a179af5c1124176bd31bc9589912c04a8b0a44990ac9321e7a429af3c3ee9646bcb29d8e520be8b3a0fdaa5e2aa8ab22ad8a329d3a27a0f66bc70fd9ad19dccbc631da1f238685ea9dc59fb0f499f90d7c35e0d08a3101ec35201e824a979691b100a919ae0c2fa0fd9ae19b6cd22ae0a6d9916ca529166bc33188912a246667293a665aefe6562f1622b0368481868ccf22f1597788aa1a13c6cf1a39aaa6e197501316590123ca9975a0ec6d6a0e6bbb3948f154e6cc3689f53274c980f64e66bb72fc87c16b4ca722dc5acf6b49ace28c50fb14a90f9aebcc36aeb6bb333e88b1aebc48612280d628c631736ea315983e60e1d76bab14090f9a11c02e00781097aac5466675ddb7769eb27aa848e7ab5ddb77683a27695ddb0e89db21239da9771c02ea114df377685321429dc5379cde637c8625a1bc3620444f5f04a8fde0718f5e400646f2fc8c7d425ca5a91b49e707f80eea1b486f0e083d90e7ccd22088b0a3488eae2c987ce903a71e42589e642190ca0e7886dae9c40ea97673f42481f60dba73d705c9627056ba30bf83ee07483d971bc90a71b69cb7e3a9ca7df42c3)) (q (packedGroup 6 0x6d9e996bac972064abb16a4cb166a45a4b1e3802a1e580422c4a39225a8a6238088aa33e8199663c1ee0fa59871b9920537cda4a37c58970fdaad5617cd2221a585b4b6841247058275b4880d606ca6e8e457ffa1a9fc15bbe4929bdac555baca4eaf956832c39a91502ca6a9f853c31008b6947fcb2e29ba055458ec0ab0450c72b28abe28c506b2c48b6127eccf68ca49e729b8ea521ac7ce1e79ae9209ded60e89e311f5c3d251c47d314d999504cc77604c97fd1ccc67e60b469f3b9a49a4604373334957d04cc37227e873a21a869e4f68132626a20a5658b1261891621a194a904cc73a04c869e625886a1cca2d661847331ce869e2c48732ae994a91ccc7321ce869e604813262589faa5b93d91a7c3721ccac8a04c869e0dc86e6563469f0dca55e46590e2464a38a87990863928eba2c9886a28f898e41a82ee91390c61e287d61f48afa1a7a64e23f89e6334879e70386e63b988620af82b247f8e0638488251a7c69e0dc506b0dc86e6404c67a50749e71b995926ab957d21ae9720dc86e6561469f1b995910dcc72a1cc97f21ce9832392813260a89fa4ee86faa5c98220dc8b722da957623f8b12984981a4648cd205790861e788690dcca7229b948ea5b982d04cc1321ca96e261689fa1ca81324ee982610080f2a5c9822a1d981a1cc97f20bb83720f5ca3e8dc9c0d0dcc2ba55d41336098402a1d8b3e27e872a1cc877219e811204ca8862578aae2ad8b72a8fac8e2818a0e11f88ee23a81de0788d56aff85be0dc83d61a7843e17f846261782a6012986a46a469f1588d9e44543d727993810dcc616862855d04cd82610089fa19e81121dca972a1d8d5e1cc873a1be869e2ad83860f58b6a5028a360dc81327319c9696e8b770819c8104cd40a2ada20a044ac8e41a9cc604c801a022847a72e901272f848e0bb96dd1a7d82610089fa19e81121dca972a1d8d5e1cc873a1be8b3a8e383da28382e628683062daa7de5028ae21a7901200787ba0449cc672f9c3672581a604d84ea6179cc217f9cba1238b751a7c2aab0f82e2180867e021ac8e4f09c82661998e0c79cce7328f86213869d404d40a04490127209cc672896827255013069819e13a808a4048a5619fac8e291987d404d40a0448766b239cc672f9c960cb9cba3e1848e42496ea5bb901294d638f609840227e867a044a972a1d87321ce940a903a38e007812e1ee9c358e3e38e07b640fae6a092a6082e18e3e97200687ba044a092067940a70ddcce7209ca20e8986f55f879e561506b7209ca20e8906a564585f730869a732540b61a93264c48a460dc53c7006a9814f0d8626179c5e61448cf1f3879e208880e95488cd434d08e21943734ed93da4d093124f293c250293c60bb8eba39283722638afe43451630dc8a5a1e7815e0ae916161ac0f203b9465609c7765ffc72a1ce86fa19f97fe60c9826999982d616c67a52357ff19e867e1cc873aaf786fa5ff94aa99994a55ffca521be97fea48a66660357ff60495966268772a8997015fece4a916941d52cc6e660849fbb2189fa1ca90cbaf798253cbebd216f49fbb2483fa1cc873a7058f2e43294b20bb89fa625989261a8b26392a38e61e958ea3a898e29182ba616a5f270349fb16ba74a25da876626986ea5c8b726178b26392987e28d89f952cd80a9d2980d432cf2e705ac920fe872a1cc873a1be97fe43297f2604980a3ae83722c9a676a1d9192a5c97fa2129801432ca5e1bea97252c8976a3aa9723918b0a933982261998826148eba0dca55e2c88822240919270d90c95ffec9229783fa1ce86faa5c906952cd896968987941ad59696895853cbdc16b2483fa1ca87321ce86fa3cb97f260497fe3ae8d223bd919646690e2427867e903980d3cbec920fe872a1ce86fa3cb906a19f86e660b509719f987d41ace46933906aa5c988141aca5e1be8eae4254f2f5658e4a9d19196438867e913959127ec9021f3898e2bd879e3cb90be27e908641a909e52c640fa3aac96903aa7a5fe6c97a9e97fdb24c67a1ca948eb23c6e65076c87b21867a1ce86fa19fac8e529989a294a921b23ec8e19e872a1bea616467a3d6b248f963eb6c9329386fab238eae6ef8c6254c6c8fb21873a1dc867a0fe94aa5c09596a89cf9643b9f6a438a406a896c871ccac8619f980db22c6e655c6c8719e8732522873a604872a5fc8eba1bea676467a3d63e59571521c67a5b694860bb955e16f8a523e590ee901a909b20c07e043680ba02919d425cc566ef50570bb90552a3c70e0bb90962a38f859abc2e69a6505703b8a5a415832d2a5c7ce2458d222a5a6adb1fc79e8376a830aaaa81b1ecad622a67e30b689d1902c2ea902463b0bca7e218e4f632438f618fcc0868fc82e1b1dc95e2dc54b320380e252c6c730ffa749a07c7ce34881b6a07a7bdb1be68e4318a929ef6c6b2a490c592dc36e3e7cf9e92d642f296a42d65dc7ce65d671706d891a1f382ea9c5909574ec2ea74e6c672c4aba5aacc962) (packedGroup 6 0x8aa49e739489e54f0c23aa2849b329189b14c2c07eacf52531e592514c0da5e24152ff6988905051cac605152fb1539a1d4bdc55a68f48430538841388cb1638852f367d89054bbda0a24152e76b089054b2e27e2e8a2f94b0c90693d432b29683294afcb028c452a72429c754a8ca42932529f2bda83d49ec1926425253acb89053bbca4a98148d73bba476235523324eab9148be9e644b52273b2a2e1487e17281184ae75e521724c894a33847631d481321d8520f2c5aa1547ce7b284351eb2ada871479c4460078042050a1ed472c45a47251e37ea885e7e451db7d891da35a8d727ed51db7d78d627d651cb0f8838613551c7790a16614ba03118cdf867dd9f4218c9f21470d6aa38396b1469caf25e24f9f9148a2e8fa49f31ca81daa4a41bf10281bd241e5ba49c867aa48890648189f20db8f9e1988e724a9a3fe4c24f9fa1aa492a1aa922241920627c91d21cb8f9e1e3a366282928a4698dfe86951a78d592593e7d1a61988f9e47451a738392853e7e4a248992fd27ce92239d8bbe2e691e238ca45a2ef8b9aa488e76478878e38c992e0aaa86a5a08b0e2988dfe241920649e8f9e8ee8b6248189060dba92249e88fe27c91c64728a563158a9638f9e1527cd1a623489f247b51a747c89f329591d9234c1b69b688d227ca7bd3e7c78e64b82aa692a1c223f8f9e29791c292d91a93e7c36e4698f9e47951e3481927aa48890619e878e6ae91e248391ea692abe547aca564be8c562458e0e4bd91ea0ba92169c193c9485cbb62e69ab5483c766485921e692920d487c02a1e39aba01182e247982baa10985a7ae520f00a878e6ae80460b88e76a3e920e47b82ea0aea5e27b488027b652171e39aba39d92f66929302a3e920f315a179478c7ce1e39aba2958b2224091e248391ea8e384121989af27eb92a225d8e4629eaa6648b520f240802a1e39aba01182e21e7a79a7e79ed205784120ae91a5478ce0e240884639d8bb62e691ea8e384124788d024bea8fa91551e310489767ec51c347091e6476c91a9c651d729c841539cd25aa1f9295241ce72661a92247592164768e7600a8bbe0118b9a24192c238c82e238382ba7b949076618e7248d89064b292162988b0e1bb93c24af4e734bc9236010803639ca396483a4bd473c0ee724503b3839bdd39cd03a49e9986a4892364758e724738a2ea65a3ea6958e76a3e92527ee503b661a92248d91d639c91ce283aac6a489236475838a39c8a0e66191ce40e80b2010803647881eea4651e300a8036041804206791e24b6921e8e191bd40ed986a4892364758e720b991ce4a78e761e3802a2ef80462e69fa2a5c82e248c8e327af9fd2269903a47a52b736f8b714a7d23639c920b28ba6f5473ca2e0b983ce4a7a6f248286ee473520b1e3903a48c92b664b9aba391a62940ec02a011804200d920a38f870e6e0903a465529f100878e478929e4878e466cd92e664ba62a6ae4e7348d804200d8e721d1a4529a6920f0ff81ed39cd2364758b3aa488e7639c8a36298a5ba483a42686a92e64bb86fa968520f0ff840246f91e24a792e648780ee0bba5e1475d2362cea92239d82fa475920e4bc8a7295f8e714bcc9064a2520f48d998e475d23624199864b29986a4891d6a6092bd2a5d09a4658a95475cb3a29c83f639d9cce2adaba5241d236af799862419b12498490766189064984a7b39182ee42f4907a488a4e2cf8b3a39d927a01080361ca89060fe92f229e89122d490e607ba4be9a691d60b98a2e483a9225bba371483c7ce2938b2238f90be2639285475d2f224183faa4891d648392254bcc9060fe872a1e3804200d81ee9a68a0e91949cb8f6862227249071ca804200da92a07b872aa4aa62e287a3961e387962ed80422e6a6f61e0824216885ae1378d06241a96622e4907a488a4e2cf927a4bc89068158e3e43b90e23a28c62490662f9098a0e98b6be738392f5a12c9a6768662f1ca878e919e46618789ca181a49d919c78e869c9d28f68602927520fa488a4e926a19e43ba466438a1a648352274a8a35648951d7a4891ce2bc927a0fe91a6248a4664755dbf1bca849475ddbe475649b0aea62d482c6ee482530792690ed48cd30648ca82e47c6bdf96e9271954ebf6a4a598f1d1838a01080360beabce66363bb2ed8baa353a36d692cb1242d9a496addab68eea5519d2c4129d24eff1c88e4a3bfa199af4deee7d76bb319a9259ae6c6864746ad7394a805a89d0fe3dc8229a6ec79e49d69831bb9215a48e5f24a4686b66192619f8cc5e94a66771e38a662c58e2a8f665f396e867e49c65bb1bb9205954c78e1e5896e2c488ad94dc38aa466467010803607ba4bd916c412a5c640f22a88ae8eec1923415ccf733873a6dc5ccf8ee9ccd8e3d2264f280ee3d846d71b5992d494cc5631892518dcce0e4c152fb3839301241d2b64c292fa4c18e462418e0eab7607f81f85127fc632b163876d815e9ba88c92f57b5c19e9195ccf0be8e71730c3fea3a5c37))) (q (q (packedGroup 6 0x2d3caae23a49eb27a9e32851885a85448df2cc8a122378add27ac9ea859885679549eb214885e790478f05081e51c0c3d21de82521c084151c2d0e2901a5391c0c3d21de86661d74633352a33a3f8448b2b28a162aa877a09483d2105842229c8f0a4618b610fccb7a13243b33968e521d742e31ac9a450a8c2a20b8422f7669e05041c38a9f340471eda78a886402b08b928a97c929212288fe2bb802a4a597c2490402b011802a49c40471e489061e5804634f88fa06c848a97c929208b928a29388fe2bb8b4643f8f7225991aa876924100ac046241848a25991aa0ec895649d802a0108036481819e0579dc20fc91d204191cd0ece5f24a4822e4a28906011848a25592762ba896646a87961e4804200d923607988fa44b8d1634f8db2439929639c8fba0ec92721be878219b8419122c22e4a2848a251863246a448b01192f24a5822e4a2848a49c89061e4879623a8d161c09292a8b90e68e99b82aec47032bb8a4e8eaa6b1122c48a18cc9061e5879223b81da48d80464bc929623a8d1606c822e4a28eae29292069baa63643989f6a5a448b46a822e4a2848a2519fb1122d2520fc822e4a291d246a802a00d894603b8106759422f0118906257822e96e927210484024944337383aaad08bc9061e48796011895e23a8d1688592969938d124a492863aba6b22908e0e2be9192879a38a26a8ee633192e6a6e404724180460cd92762548b122db8906011833649d89521e387962c488ae1e4a20608b823e4949b5eaf7433718c928e3348b9a2ed8846340848a08b8046241878e00a803639491fe1c09286870992e258833646a91d204180ee75e47034a38cd22e68bb62118d021e3a7a1122c48a18cd2924a38cd22e68bb62118d02011890600a80422ea9206695896246a819e31c815e3159e45122d28e3348b9a2ed88463408046241878e00a8042a5ca64e4a18962481819e46a815e1e79e2d08bc90601187921e58bb62ea8d4a23a92fe46a803600a822e474810603b8906254927646a802a0109206067a56108bc0464bf89061e487962ed8baa35288ea254927646a80360109302079802a0fd9ed648140474a389064a2822e011927212293024a581b2076923627aa569122c04649c822e2e68bb64a3928a24187961e4848a48d81da23e88ee34588fe2569a4a292aa2e49d8d0243b90f290191461b68d8a498838a97e87462d383ea47488020b9832d122c04649c822e4a3928a24187961e4894212292762569a5e23b920649881b21c091a5122cb9a2ed928e4a2822e0119272250aa2e43c914643981f624187961e488461b68cd2340926218c870a23e8d161224b4f334878e854470b24181b2236870aaa9925918cc9061e387961e488ee23a9faa84f8d160918d8a2009d61011d28a4a38942011923608b89061e5879218c895a23b920606c998e0ba82f2474866e496463308b8b9a2ed928e24187961e49276340863233488ea23e82567f24633345928e4a2927680690f24518942334848b3628c5e490404708b89061e58bb62ef80461e480422ea8b9a00d81da0feaa2204c88fa23b9302a4a848a17e895a139a9fa692863108bd28e24187961e4822e49d898a69888e908bebde2d38baa2ed928e4a291aa3bb90f245190ee438894e38c81b208b8d4a4a58d924a48e3e9134d934a291aa3bb90fe3dc920643ba40641990ea87990e68e9894e00a804600d8d9249591d2041a67603b92860b882ba26c9cb235ca211495c9062cc99c26c4925a9579261364e6c6ae6422faf7822e6ad929108bcb4eaf78baa2e6928e46a928a2538eee43b90f24518e3239d8c72481928a2bb91aa08b9a3ea25422f06c81324a291aa3bb90fe3dc894e241878e1e58cc636488daa528d6a08ba6c605591d222e8ab66dc4d933318d924954e334a389061e5879223e93023459ab64a48e32ab652571b9926138cc792241879623e8d1623ba40641990e24a38baa2e68e7638c4b4f2ea8b9a4a3928a46aabde3bb90f245190ee9019066438894e24187961e4804200d81e649488fa4c0898a3458b4e6ad929238ccc723158d9638c92566a491d138cd2923158bbe2e6928638c8e0e90e820e7a85ab78daa8692d3c792241879600d80420798b4e23e5a633348b4d697c9061e5879223b81da48d8baa2e68bb64a288ea35281b21e3a40e4818ab62c5928628ea6360bc9b8e4965a574a4928e24187921e588ea2ea8b9aa7e927631ca22d692c9061e587929fd895a4a38cd249d525723f8a5e33492762c5a5d9364d28a2bb89061e387961e488ee4bc81b24a38cd2335927649588aa22c81924818ab62c5815646a92524a1894e1d1aa2e93590ea682a1e68da9b724a4a4964744b4f34591aa4a2894e2bb8b4e43c91463649a3f16292412d3cb4e4a25a0b49c928e16391a9596c06259659f70fea595663caf298c5987290a9852a0ca4e2a0590b2be92a1616ca3a926578b297a8a91f5c1421f54e7f2bd8e7d5bbcaea9ed56b3291abed5a0c546) (packedGroup 6 0x71344bf11b84366e784be14683a218699da16585463b699cd165c992891956a26999b912fc4366e78b8e01f846a265899e11180c201284ce44786664c2446f10d9b9e11b85962e38c366a584b2660861a01f9aa611a854612f459710d9b9e11b844626689965dc998212c9a961868bf66a98bc632a84bf3b69a9911bc446266899626491ce69e851612a84a66a599824e68c36a8e9a326a3811e0818be61178fd63d5816e1318caa94740af6aa84366e7844616580ae9a28572055856ea9b8bbe0e89b7e54c81c312391a902bc59614683a202b81c211b9a3a69084a6310977265e446f16591ce10d9b9e15c815604782068b48f4e3f3846e15b86a26c2965a6db446f1118bbe11b904e3109b0a12a9b6511bc6263fe9b0a071c64232241c302b851a16591ce10d9b9e32d844615c81562668996070a2d23d38f523f39046a9a9b0a31086a24068bc615b868e2fe86f6189876a8b69b21070ccb61118572266899668e9a421148c421a8901a3f48bc615b868e4118bfa1bd86261daa2da69440af10d9b9e16591ce146844632d80ae1469a3a8b48f4e3ca81c26cc849e4e741c32ef84be6ce8eda6d040af345848e1148fc63f58fca3f98f5a3d5900e69b811e08180ae6bda2d205b859a8ac846e07081c6309a1ae208890a9b988c9406cc42ad28d551a8cc42ad3459710d9b9e1659aaa146861a1118cb647483a21a8955e1519532127900b3b69c411a8dc4e1279531165c596b1084366e7861a17f9b7a69f900a1a8a689402c3a2146900a1a3805e6de9b5269099e68b48f5640b500b47fa9c66de86a31518eda6db459717f84366e7844632d91d22b38aca2858a1a1b18b8247f865e14685966d59a7e6d49a421da805e0e886921a8a2d1165c51a2b28ace1b1900a40685966a185461a4862e5f1500b6949be6402849eaa4939d406c3a24069a4e1a4862e566501b1da83a2017851a8b48f523d5904640686f68ac86921279bc947fccb6111899a2658c422f18466a7151d3266899630a8bf62f1459768c9a961659a99402da8a5e69a513cfc3a21bd45970818d7e70144c76a6885e6a344bf26689969fa4437165900a165843613d812601884c63cf91d218191fe6a98be21178fc63f58ff23d584be05a51d3018844a13d812618191d22ef91fead18f4e3f3abaa1178be271851ff16296d9474d5ee7144ffb3d0845e2f89c4d3cfc44e12e8572055855d131c4c61138f3e165843613d84ba15c81562b38aca15791d248d8ffa3f3aa6a12392061a386cab1091fe69f520755b899a26785fa48197d548dc4f655b84bf16584f6049899a26784be1a385fa481c662a0e51d33689c69131c06213d81262f684c611751cf018805e69e512f264aaa13cfdaaa0e884f60558aaa12e85723cf85662b188b6559859644b85fe01784f604989924738222215885aad19b3a7009c423d3aa3a3f399ce1298451473c9927079c266cb965a217821a6feaa3a66f512f13d81562aa84ba15c8f3e1598ac622d956616585fe181912e7098eda70c512f01784f60498222216ab466ce8f4e3f38f413cfdc3a16584360e88126017822213d816a3d38fce3cf8f42402c5fe6d14f3f1128bbe71445974749bd9131c4c63f14437165843647484f60498f3e6f49a866d49a5a01783a23fe90023ca8f5602aab468b499ae6b181fe69380ba44b4f3f17f859713d84ba15c815615785968ad9a79165c57205584ba10d91d23cf855e13d89921818596402848e12a84a66de9b6666683a2a8e956a2699b59402c4f65b64f3f13d81266f49b526c79a5a1239a0110dd1d213d812610d87661da859601783a23cf9bd26f09ac669690023d5ab468b4821a69399ae0d591cd3cfc3a213d84ba15c815617f855e557459747484f60499a866a89a5a17f86063fe9a7a6a98fce3cf443747484f6049923630d84366a19aa26a59a5a35c8ff2402859612a85fe69e443713d8126017a2be0e884361a3924269692064009bc23d5a2d26939253191981d490c99a267925148dd1d248d92421a38435494dbd29609be9490c4f604992066f49a5a4008f56ad1821a5dc99ad48dd2364749a86176847d48dd1d26a19207266899e19085f91a8c6a21bd51ff13d812612f843640085825dd51d32b28ace12e85c61b3869a13d812612f90023d59aaa0e88436ad1858254e51cf0f48246105504f26689969f650070f4841d349cdca5e54c9b3269a5a35c8c1a401904e34951ab1279b313ffd9e63cc8ffe12f44c73fc84c5469c1fe081810a02e9a3144bc07eadf4fe38a090293eec2469794f07020a29139ccbea36d8c792efcc2a2ef4e331919015364c2822d84bbf26689962faa7d52edcda62eacc9e3534b9b2b189922aa8e021ee4a0327f8a012decb7a14c850a77a4b7b7848506821470381da17a1289d8100dc03601081e50d7c35e0f4877a67e8252108895e170448b28fa4890d7c7020f4825267e8b321de8416108848a29c8b622ab8ab22de8f0a239835d2deca263c188e9)) (q (packedGroup 6 0x1b992195c9d92e223a1c144ccd3a44c568b24aaa2d59bcab61b35657843a04e1299d8155ae07e13e956957bcb9692355a313e9d1d196c796196528f2ab8ab6054528b4a2928e822556b81f84f280255678eba8b213ca0154e7c7921e588ea24153934e4939e13c851e7fe539f804850a7fb5393144852a819530b179a2ad49dc13649d52ff04d84e14bcc8ea4bbe68a9f988ed4b9d59e5688e7e569529fa238469122caf612252973748c2a376465b1e4865a24152930db82ea8f483a54a3c506786528b13c851a77f4b7b2de84f2147851a77e528700e802206a527701d81a949cd6f65c096fe519aae658b52632fd8c02a68525b9e09f69196c96623b4657196865637e9779495deee7d0524305283d948fca4e2d1523720baa3d481cc9e367a30547fcc2e31f419b00e802206651fb023abb5478c8224a751d315c82260839d8d442cb8e9a44c778da872e31da286399a779411e36a5bf4feb72e849672f4fd3253a7fe8654f3f2c4aae93cdd65659390aa5914f332e9a2b918bd6de5b8871a5c044531dc866218b84527e380af02b96dd114c62e198877213a87667e3923e5b79702b0b871a114462f19e94661dc9f8e16985a219896fa19f84ea1d996de3cc962e1c596e28db8c8a114df2e18b9f7e18085fe1819ebe7c39fd201a84523b68fd27f290461558f3e7704f337459b5e6e5a70e8fe97365cf938a865a5d643b8fc25cc468719e811118dc5ea37e42af2c58a668f640a758b86865b84017391a3566e282ae6e180a60058f363cc8fea679910a18d46871a186e655346875b786868ef86e655546875b786865b849b387989b11a1c6e6474953a55385161a19419474d1ce54e86da54f51cf1b986ee5c951ab1ef89d1469c2ba934a469449c5ae47d480bab28809443c93697751071c3a8ad440ea2688c504f9b7a502362503329b9b75406cec61b444db137a7e613683922b749e328589e1403db060fa500b38d89ee9824ffb6aea45e8bf4fe7257a64d3f8ca5a419a40699f41071d181053f2cd6259b4f5b05081ed3d4df56734821a76d4f2b7ec9fa22159dc13c9ca661f04ebf111a7c65a24de32c5a4b135acb1696a4d2727a957d338d1e276d4c4fa5b93c9308ce2e8f84bd73af8ec28f0a9452efe77e006a94129fe68e9ef48cb33e819222d47873349935197e33e19740371e489064bb803634f88f9174cab22da45971ce83fab1145170dfa345131e6520fa44bf008810911bc3ce1d3432b03d8c5e0ca443729f8d09070c95220ba6d296a416f5f897de34897e902bd7021c8962d014c1c2014816e15c815602b856e5b640af02b81c201491ce05b846e10d9b9e2b28a163c284523f58f563f490463f1901e6aa83a28b49a6e12f86f61a3a21d12fc7661da9afe6fc83d2887875e1a386aa18a902a6f6446f0149b4510ccba289f416f01485166d1405301481c202b84366e7851a5b6854605b9a9671083a2712843105bc0ae070805205b84366e7851a5b6854611b84320e89aa26a684c63068bce12f91028a9443315c8431131c9924089a8d11bc57235f9c5905bc51a01481c202b84366e785725b6854605b9a9a71683a210ccdca554416f10d9b9e07096da151805202b85722649c4a17f861a05b843271c9c4e6f58c1a2f383a20a7954a55491fa37388fe11b8de2ab7990a553885e25a954111bc43a3239106443912240c84be1748e46642443339d8992349416f3b69aa502ada9a71889a67004053014843216681c202a84c60e89c12264879e55240ab66784ea01f81562aa84322b1859a22e81c202b95420e89aa26a69a8e69d8bd612f80664498f56469939205b82460479a31014c1562aa84322b1859a22e81c2014998266e99ce0e8885e550405310c859a0149c122179c69014c51a0558aaa10c8ac616688ba07080ae55083a26a89a9a0149a8e2f584bd014c052086911a4498fe63d580aa05b9a7e0478c3689f9a3110cc4366e78546070851a5b641c302b84366e78a12285846e232849a07084321658546313999e6774433232848e6d141c314688ca126848e15c81562b189922aa843269e81c26649b3aa8e88ba6ca885e15bab0110cc51a23280ae17f861a0558aaa2b1859a22e9c6a10c8bbe6a89a8e6a19aa63088c8e1e18bd612f8dde8a54bbf0e88eda2ef9c09232c46e6df44bf35a8c8e2178ce111bc4be11b851a2328c360e88996405862a3ca86421919b1e3c99b213cac62a12a86421919bca6f98f271a4876a3f8499726584aa12999c5265d99212c9b31232c4be11b977211f83a2265864623249971da866255e48cb6c884a666c44bf10d9b9e12f846e232861a2654bbf217957d265c596111ab4a26599ce3b699d9265c996267807e68448cb16584b218683a2146805e2329c4e17f939a1669bd669a9c0a10e829e04780a68b487863c948cb3b69c69166c9924084597111899a2658caa3008bc512fc46e10d9b9e2648c3612f84b21869c4e14683a21658546891956a2699bfd165d00a) (packedGroup 6 0x7ec8f2a21688bd05bcd527f3816e16887820e886faa2f96710e7c90a0e751af06e84121cb8ec69a7a3668db8ab62828e662dc896287f86c9412cd2261e503361493ca05780ee770a9067384a9734281a6aa3a6b9249ce52a8c997d235c76676f41bb06e95851c7c15e48c41bb526867e61d8662249871e23581ba60048d719b871e249866261d98523e586f243ba4062c188d69cf93ca24e99be2a596ee5bc4a975c58a9627da1912a5d99260248d723597c9249d49a198892661d99826204a7f2b48ad61b149271c79876924a36a3b1872e3e590ee90190e239089268db97be34f89062f586f2600987e8bd96f26e29b861698466a7049271c7866e61da4928da98522c199b260048d75f997e26f896d91c7c67e1c748d32e48cf61199a2d1c7d58661d866e6148b021b994c663d90765cc471704c878119bda122c48716249a69ea1d866e2348a726c48b661c796c25b289523158e3e5e596b9234c66e68489261c588d21c7e8766ab8b129a7996a65c96c63aba396909a5366348a0e06c8e4a9058b664f289521c79955234c66e6848926a1d87162c4a69e23488d6909a53628382e606ca4162d993ca2548a7ea268eae2a594f696297812a5c71e53aa96e6324a7f65b903253f48d7a2696c25b2a44e45590e28e98a969ac91ae5ae48d319b9a121c5ac2659c466f6848926a1d9aae1c58b129a7904aa938a724f28b66254866e585961a587960247e8eae38f81b6235466f4f2866e516836e29f836e90c980a23498c929fca56a2698d665682f229f504b6848926a1d9aae1c58b129a7904a50d9616586961e31591fa9ac91964389b8a19895a547ecd163489c2a580504b68489266ab987e68489261c58b129a7866247e866268489261c58b129a7a89a0baa58a620a4325c549275618766684840e2c48716249896a41a8a0a8d9904a76f51fb53c94b5412ccfa1698ebb4a58dd23ae882e6715033a5b98d5249da1210493ca103884667e89264129436584961a40ca716580504b2499a12100871641296c265aa36a65ba4321989809412da1210096722499a121c5904a10391fa53e94b68da94f390c94fd47ec36e10493ca2c482ea47e945a40ca64623f988290ca81e632545b65ca43263451fb0ba84124f2a36a1cb8ec63c38a0a38d9b762968a7e655504b2499a121c5840e526836e10493ca2c482ea47e987e40ca646412986547ee336620492768484124f2840e198892650d9616a5b95a5249da12100967221199fa68487161988926313c36e620a3fe600492739d8412100840e1cb8ec63c38a0a41a9b762498c4e5b049272958e764f2a5264c98c8275d8c5653d98f265448d324988d11c5c716608504b23fa81d1c5da122c4aba6684904aa1d871661e504b6848716100904a47e981a1b99a3147ed4f65b082ea5d4a4da602867265a504b620871621199fa6848b126d7aba641284124f286e6584961625aa21658081f22469c35412cb122dba8eaa1d89524f294f65b0a7166544ebb37688aa47e88b52f5cbd66c34c4f516968e31396c51c7cd2223547171c5ac6668447171c7866219f9a126d78716a3a86864c99ce11c5cd5e32084121dd86864c99d4e75d8c863158716634471f620867e1988d5e21199fa412871e53c8eba53e94b63158a56adb54f33578c82a3c98d25e182ee9578a5a03da6951c7d6be10087761a193263209d76753871e321504b53c9962633904a316977d5afc4120fe94f2658996645496bd68cd43654791525865a1321199fa61d5a03104a8e9516d4f21009459584d612100951d67ec016561597b2939979676caf2a1959cf2ac8ad222b59c720c8d59670c97233e9aeaa8e8dd966fd8d2b0d978566ec2ee6f140171b9801566cd87e61e9be25bc59af0fe8781005c016561599b0fba395005c0160ad598f339a1a1591ea0e5a69565005c67a00552833668eda39e527f4089279005d58600582b53c6c5da3b18f1940ddbc627da565171c91ead64017198985200582b656142f7060a54d0adc6ee60f40176089802561949a00582b606e8f9643ba40643890e640d8a5249f987e3919b8a5bc82f693785c665b527f8da9881425c88e15b42b73e590ee4388e4a06e987a913909506ec72a3908f9643ba406438867e61f9b8a6e196f2b0d84b212893ca0fe85aeb0b9f15005d49a3e590ee438998e005987a620a36aac1987d005cf9643ba40643890e640d82ee294964698d81b2620927e4a0ab1e8da986661f81baa5d82b6005564790190e25b2a36a5b1a53a59149f30fe89f1171c5c6041598366399825a359939599715663d72259c5983a27a52165eeaee8eca329482d20a91449e33b189e164de1c66e149e30e28b3a1d1a6f6278a1d15fae34e8e757df5f7852a14c9dd55f7de46149a0355f5c56e157970a99257c721082e15f0da269fc579b89589c95e5e7762a547e7194864e1f94a8b9c78a8a9c8577b29680f69f8577729c83f60be8365486cb1292c521348692121bb92b9486c6da))))) (q (q (q (packedGroup 6 0x69ddb1e8db9b61437db6e8c34c678938bcd307d86a69d93112f4cc1e2f48c66437aa516f6cf0aa01a97d6f4ca0a9f75bcb09b8ab22d85bc332da72d6e6ca625e65b9796d910a3565b7b2c4a1cd6a1c0ee51154b725894b5551da865634dfb10fa4028f385fe37e550355195016dceace55e5b6f2cea1d56d9e61a0fa5b5b30e8d596d5cd3e2418d3634ba47e3af8bd56d4cc2a2fd8c7d6d0cb8232d8cbe7ce56f31ae8df617e417b697950905cd6f22819b75001c17200181796ccca162b28f096cbc0c26ad5b2b07f81e56c3c44687cab6113fc4fe6c35b2714d85b96c8c53632d929d6c7ccb66c25b0f018a2e56c2c53aa0557ef04997ee05d5af3150a3416b0c65228c5ab701d82660425aaf30085526655aab14da6896a8c5fe1af59ff4cf80ee506535b4d680ee50f565f59799fd6a7e1e612248db236a1fd6a5e9e26105a9355f89025605a6369894356a3c0f25065a8b55e870755d87065655a8755e858e4d045931649595651c91624b994569fc7425105a7b03d93894c6d31a03c946d69dc0f64e05a6bafc9555698d442afc94454cac0f24ca55474cf941a9c59545697d34206d9581696c79e57f5a5732a8cbe06b84e555bd5e238395d5337da5655b8cde57d5a57335a7b90dcc3725635a4f32fa2a1588d62257c57ef8969a591e1c78664357db69397ee33497d93b4cb962ec8d0532eccba3b4563f58f96a168ec0ee29690669019a39694c3fa1c55a4f3358cde6535a4b1269fe9691cb9695c5a430dba3fe6015a3f1bb98394e3c0ee03d938d611d846348983965be1f265b5a3b99ea42d2a2c9162968e4a34887ce2a25a333e2a42d68bcfc24655a131bb984567ec6ee61259c71bb984d66fc6ee524500f2ce900d4c0c906076865a4c059b39ea856d65fc01e65f45c734885c547dc5aa06491f5664cafe2c19851663e1469db9e41660e0926e6597f20d8e0165cd98e22a596fa1e86c965ac0ee634c0f251a522f251922d18ec72218e56bf5af98494e7d39e6c94fcb06098d12f3cbce3f246d33b186d118dceca18d47d709187d55accafe5ac55d705995d50b5ca6a0b54abb023a725051caba051596734d8d2e34f89062f159632e3abe1395ce568a3595b110ac2d655c0e26a75763240a5b12dddd865d8820e2dd543b2c38a6215b856204daafd39bc38a2c38a622cb899217683121cf8e421978a8f3b294391b0ca5e2a3465f1b08e6e19759530819c9d63dc6e660a48670aaaa7221958d738b903d483c5e697d42df0b7920d634c972894483b34c84d220e58cf2cc8e6ea20587b2089879502ce2e1ec9409632e6f6587967239981da87f97a146aeb3246a5883192a4e51b0e1f21b08bc561fcb0e95b41bb06e9b81232c972232587b240a6610b5c2d6483501b8b0804a133901961dca6638aa669619cd3e9d3582387cabbd600ce56900a1f299557eb92c8ece87ca402a2057e78f9861649e570b264970a89d57e324aa5ad5f2c8ee24152ab33b92a95eae272341579706481ca20d84ce878578753c8b65233ca3e24088cd49fd27e6ba51af2c491ad5e0c932a77577f3958e4e27e577b90c94891bfc6fe60457532aa8ac622e487b00a8049069c87a0695733076a5f9597c7661c3971259757171c397e9070cb1207056f3254a4855bbca328cfa2290c8c32206ca6ad5b2c3a208d46ff1bf98315b1c70e52250d728f90d5590ccfe59056c30fda5915afd7aa6244f1b1f3890243d474b1d28f195aee6f65ae96713c6c3123c6a4bd5aece6687f568f0379fe559cc746874561f9bd874628ba6991b4c7460e286d1584df167d684a273154ff01da84606752433558b8249052c321e88922b743170c592c100dc79600d549b2e9949953ee3f69d354f78cfa27d53ccab60f654eb8d78aca30b54b7a648c79526cbb2353545b076aabd45dc1da45d5327245977948ccb1a6c151fb25b906946bc96aac64a7b2c88a5ea39891a1f38f86424a97a29e50571c39055412ce4a71b50331b698213e6c7469544f2b0ff9209330c3aa1058055313cc5a6f189f686d4a971bb88d7059983d22fd77a03d885b3e6907d20ec83a330472712ca55519be9aa15841bb467a3d6a2e416719e958652681ba05994b219b98521c9838a1ca840294d83de283830e2dc897625793ca057a942a74932672047271c9885a19b90311c9c16621694b222f872616ba462313967122fc166b11885b06e841219b885a05981ba19b9326044895e4f2ab6a614485b10493ca614932659c8f62619485317f856105bc01aa22416761e866e614816e4f2815e05994b206e84021caa1aa28388522da8782a59853a77048534f298520578a9505bc1ba52c8166100872a86a8a0e94d8b72096a939059d49a19f866e614816661e88d64f280ee0578cd205b811275e8556724416f4f281123209d3e75d858a3159785059c1ba52c866e46b84126148166770a76e7e8816e258a64e7ec87fa214a30905bcd527f398824129865059ca5a1049852055816605b8962) (packedGroup 6 0x198aaf643b90e2522882a519422b057893a293871e1c98229212c6f2abd90ee43890ea8e28a4e2bc8b1e38396ea3b98e7a0e6884a2f34faf0c88fae165866219f86e65238f9643ba40640d51ef12ba01540dca1e4ee4faf198867e3eb86e660c982e3e590ee999870a18b4f8f1c99b85287d82e5b899ba5fc473b1b993b90c8c3224a0873a287838a6e3980a5288f9643ba406b0d96f9287c32263d473b0c892823e3838a6e3980a0418ec61ce8e42a638a1e40d93d20bb97a213384d213a8106179873a39083fa52189f23e7a452a4a85fe241a1fe28380ca986a8262e39fe6059856e0b78d0140dc4ea4cb91ee0fe948667d93b251e4a1f0c892823e3873a2879b993e3c32219f8f8e1989282528980a0bb8a523e590ee438a4060cb80e24f484ea602873a0fe948665686e664092d24b3973a6e299f61189ce53e3c3225ee4a1f0fe93d10c8c6625c08a1e253aa2e43f8f7243ba40619f92821ce8f8e0c896fea5b96dd0c8c0ea16283213e3cf8e5bf86e6a5b97053e3c94ea8b90ee9018af21b990350c8ca5225382363f483a20c84a1f4a097024eb8a1e3e590ee438867e1b98f8e4f5aa7a3e590ee1c293853e3c74a4ee4a1f3e590ee90190e21b992aea9e8f9643ba4061ce85a219883fa1b992aea4790ea879a4962a58a1e3e397054abc73a0fe867e198995aa4785a24ab82ee91a8a9660b8a1f39097a204189f23e7a452a4a8a1e13385fe241a1fe28380ca9868b8e0b79fe68bb856d4abc3fa19f866216892ae629971e4ac810667d93b317f86020629dd94ebd70219f92822bc9e1219893ae4ec9d626f893b54ecd7ae4fd53af2bc93b24eb9be25b653af1b893ad5b6c6e25b653b31b893b1784c67e4a0873a0fe9b9a1b9982e3e39d631bc96d93e3cf8e3e55b9b3e79d625e85aef07f9ed5611cd5e6114bd31258bd1694c836a7557ef13d97ed670e7d299758931bbab0921bc9026bb47971e5886d3b3cb0e6e6483b3b38839600c16678457eb2cc97e949fca166004ebf32d8ebd22fca5a22f465719599ed01bc06e49f4cc31d98cc1604c5aa6705037b0d903662957bb5ee86de60a57cf19f94a55c0c67e5298af2198948a6f894654a0d7024a094a2198980a0bb8a5219f8f9662490ee5be90e290187260cb57034a08af219897ce604970252a581369486622bc867e6045a534c499db16294655f3c57269452834a097ce5288f9643ba406294866260293d294596f95f3d2821bc83fa198980a7da948716894854a0c6625f3928219f8af25c098136048af2a69980eaad96dd604d3d638fa5664e0570360493daa0497014a0d7ce19f931252a94a625399da2938e3e51990ee43c8c5a43891464a057d3607847a0c3a6995f3c6f22bc866219f9f9e9cf94865f397d17e7c3fa1989f6a1689486a085f93255aa9e369aa615adca5ea42552f54b86ee5ad5f7f0948dd17d4cab692b57cf5b6aab65f35ecb7b2a0da269a1014aec9a67d446d311284461b492b97d8c446a0c917124ac92a00558e788caa1263955db38a8a663a9552357680565485f570eaabe97d0cc5e39f486339188615a9c6ee51596ae7848a865a95f3b1bb97f56bbc79e2bd9aed7b9c0f2233516761b9fa1434e1c20594a9b42c8a9a43450bf03c99fd420e25eaa88dd9218c8221f3890242f9082218480f1e780f6203485b28f9165203ca5a216880d654d9527245edb1259d197b5c31a03a99fd6bbc7ce6bb5ed361b89a9466debeb039fd1427c7ce9e7aa7e42789f6466a611790daba8bf879a0aa9e422035ebb1bb93bd7a8c7ce2958b2a0bc8e46b1ba685586ca965864a8b3ab8a89790e50e0c75e17985a7466305c772be9c754b5c6ee55d52234b586ee4885e135aa86ee54753e34f886ee4d25dfb295a4b977ae8025ac5dbf065a4ed766cc5e9079325611d84661343d703d83d5762c21a0899e1d761dcc67d684ae7bc5d639a2a929531e2d653147071bb870574bd14236641fb48681f9061c83606191ad459caf64595d1f2c98e4a9bb9b81733e0c6780821e74b5cb31bb950971fdfae7d982267375c772c0985171cc6ee5655c6f085822271f5c6b0879d891fbc7ee42f5c6303b9491716c6ee5645c4f1c49509712c8f623c8a062ab8b656b0c0f203d9331140e14a8088502826595face947d653c6ee54c475732a853e1d58d055f8c2ea294a6352bacaea5f8594b327a301651c64e6b057cb300855a3434b9b32a8546300929d21bd94a6538902657414b2cd8f02052479725099450c1c30621b47931e487965f2433b0208c7a2e6833a6585bdf08f9c491cddbde8db87364475c4b03383d2a165137a9b9bde0a3896644d5c4330d8c7970ecc426f7a3391d5cb8e2e487561205c3713a84dd70cc25ea435c2704d8542a0d414b2b782e20528d55707d3be704c6ee4d05a13684958d701c0be8775c032adac796ffc77e1705bfb2aca2996fccab29be5beb2ada769554d7561bb95516f9d8421bb95896f7cc42322848200ba4923555b632fda289)) (q (packedGroup 6 0x2c7cb1e519493b7378eda7364913198836e0298912198893a19f8af2038893624a8b1f529948a6f894a128ece42912493b198867e0e680a6198867e390822a2bc85a224e884a3b1930a5ef8c8224a9116185861a17f84621afa49e15096829e3a3e27a18a062838a3640680de06ca63652989f60bca566602493b16880a6198867e2bc8b3e5f893e624d81b2320892a1e083a22c7828e064893a1218c8a28e4b1f23f826ea6284b27934a3b23d879685784b283b493b44585fe6da86bd24dca520baa5a6a4f49131be872e244492b2bc9466a4f90ee43896fe5b7aa7a5be4923157856e1348d01244d3ea212d77a52a481f3879b3d1ccc8aa5a688ad029c67a1b9948e19880a61cc471f24d910ea84aa2d197c97233e9aea1978dda4a5a46d12fd25e2f540a70058af22cf9076029403300c84bd0b5c8d22f5422b19f82d6059822a86790ee438871e8d9867a38da82a1fc94a51c7c67a1c7822a059a19e43aa1e6198881e92594a9207e19e43aa1e628e9bee92594891c7c22a0598a3a198989a6fb980d08ac67a08a81660058e0e616944d1b4c67a106439b0058b3e1bca2f50b5c67e05986e60b5866219e816686790ea879839a0bca826523439b52ba49662942d7005867e5a78e0e616867a514422b59f80170c880161b992ae2cf86ee03f86d251e8ef2af38f9a5e881b2050822a078839a4ea912a43f8f720b5422b4ab80160c880fe2cf947aaf38f9a06c8ec6199838a1bb8b3a2bc822a4ea912a439909252189929e9987a207a5ce4f4422b4ab80160c880fe2cf947aaf38f9a06c8ec60e286ee4cb8b3a50093fe44a90e64248849005c9124ab947a2cf832203fabce3e681b21bb86664ea912a43b90fe4388f721c7801662d822a5d3471f51e80fe248871e34fa3ea4ea912a43b90e238d87f1248d2ae1bb983e4ab947a2cf832203fabce3e689224ea912a43b90e24399092293866606c8ec61d186ee24a900a1fc49230c893aa44a90ee4388a4e19989124ab86ee24e8922005892b46d98b1244d2ae51e832203fabce4cb86ee50093ca293912a1998e0e43b9c664f7471f244839a4ab80fe2cf832251eabce3e681b23b1838a1b986ee1b48ef204197a217a96725ae8de21c7a7ae502a9b5244c3221bb92ae4cb8a962448af228e8b4a43b90e264f86666028e461fc471f1bb9a0a1c792d9244c0fe51e839a2538a9628e8af22d190ee43889129bd8e366ed49134ab80fe2cf832251eabce3e6932e2a586ee06c839a2538a3a2bc8b4643f8f725af823203c9759212c992a92987a207a5ce4fe439b0c880fe51eabce4eb42b733fa6d676f40ff4ab86ee49a92ae671947a0ad80fe4cb93b20e692ae2cf81fe99986fa95481de07881b2abd90fe3dc83223bc82d71bb802a01282d660d96e603ca9610e6d2ae1bbaaf643b906660ea4fe5b942b74cb80fe2bc8b3e4ab8a4a2d290ee43890ea8e290e68e9891207f8b1e3ab93b238fa6669ac86fa95481b224a88c20ad898e5ba8e0e212839a3b98e7a9f2911a4338c923068d2924acaf21bb8a4a2d28e3e43b90e207f983eab09b925ba8e0e0e88e7a2009101244d2ae1b986ee63a98e238f911103fc6ee4ab91be0c8891251e93be0e282fa0fba3b603faba23bc8049244d2ae4cb86e60c88af21bb892a63b994250194ba666992263189124fd492b1bb92ae1b998160c896da467a80a8f5892aa8b56db4efa65a66686fa78554bb63b973250154874ab9a3d51ec6ee4aba2dd4fde892318975d4f4d8ae5d19906391abc14ecd2ae67e53af4ab9eb919bc66e15b53ab4ab86ee612932f1a083213a3cb422508c5e3a353036299c5e62a52d3358a0e91c5c5a21c552cf90f9ebd4abc67a0c852837389f6a0869dc13f4c0ea1628fd149fc94668e4de32648de1444d30644a4faf1bb86e652e4e831bba1e9388c6ee1b998d92bac6ee1b9989d197ca6638a97e50c8c65e0c892829e4874a1a2465f4a08b3e0c8865e10a8fae2ba8f9643ba4061bb9c1eb0d96e52bae3967ce465f0c88aea1a293022ba8fae4a0838a3a083222ce873e0c4a4be8e585da39081ca074824608fa49e1b18aca3b28e222a5a4c2177804a11886260278e2e26d865d388cf9643aa1e61bba4966124aeb3a0928219a8fae0c892ae1bb91124c0926a5b98e222ba9835444c66a5fd4e232998e2a264838a2ce9796acc8e222c582de444a4c249f87e26db52b389599b14abc6ee9fb86ee93c97f54a0c3221bba2dd46fd30246f511338a89922c58e2249f863660850371cf91113ebc32266f4e830c886ee3a0472700aa4c11c2e406b0d43231c983221c285a63eb9d621698f9643ba40616bac361bc93a93ebc3221c285a619890353e3c72a3908ec604197a28d9a1d218186021338a0a6d5a3e62748cf68c64bcf6e19b8a3e384a2816470b2f38726abd90ee9018fae198a93a4a0aaf643b870a5b752833079b8540dc6f25e74bcf3eb867e1c98a52ab890ee901a93a2f3867e198980d2f3d6feb0d93d51c9d7ce) (packedGroup 6 0x50e83925c2485322290951e4c2ba29187929468f8607d93da86693b51e4c7924dd465b17f902229f865a1af40430e689221038776390877e3b1a6f25ef80424c28a0a3998e5e24d885200da2168e48bd627e846615b943a055a72aa4381662bc94664a4965279896312bcdce6445ac2a2bc8b460ae80ea7299cae1239ca92d1d4a638396552bccaf24a4936ea3d93792bcd3224c797624cc485324d89221dda6f23998e362828ec60108f120e6840e1df88526dd8af24e094662d181662c38ece2d24b472d1a4ce5944b470ba836e469a4ce5da4af39bc8a0a3b18f123998a2628b930a01097be3908b46461811232080de44585fe118802a406493724887769bc8e5e3998a0a0e6840e3b180425ef8f12390877e2bc8036885a3922f589fa119943a15b8166a4395024458daa4d0893603a9a927594af354c89221dd877e0e6840e3b18f129bc8e665ef941ea40934238d8a2628280425649bc63d1916e2bc8b462d681123208bce445979a059485387f8d4e1af8c9e2144bcf74299852d1cb622aba49ea5985fe87f88ee51ca9e92bcdb760448c8287f9aa2445492319f892124dd41650b94326979ee5248c39a2488616186a9720599022466492319e839a24887721a1a972059872e1be8af2ab489352bcc6faab4892927cc92a24dd62e649946506dc1b67a8492b69a9559248c39a19e8782114892a2488486af5492b17f85361af49230e6a972059892211e801aa5c847e4428b8e1f09199248c6861e0905e11447c791fa6f1121c47e11e8486311a092035a20d1e4d37e42a9379196c54615088b9101d5fe3349629013c406445804eb07a1de040439b19f86621e498061e496f6196839a1e48e4a1f1988a0bba5891f1db12527439b1e4839a62347931e4865a19c872a0059b121f185a61df85a2114a92a06c941e248980a3f49345248caee4d0a81256347c700595326c4872a00586725079572294aae243ba406005ac3666b93411e4c65a005872a6c48792169877e1688452a4a81b21f1941d241d5aa589a8124d747c74d08fd256347931968016564865a00586621e48a52ab890ee90190e21ca97d254c8bce55c47930059b12507469f38f8eae383869d1b4c2f21c8a41290d465b0e6865a1e4958a196c67e19e839a1f186d22bc867a196944e41d967d1b4c67a0e686d219c950a56595725c8941d1b4c39a19e86d11e4c6621e446d3198950a56586d2510972256a47c719880ae49c479359d9a4262346d3a1f9571165d35e54a8936510440740587c50e6c72e3b1a36a0e6a492101838a041892227ca73ea6385fe1658f8e34a8905101c72e9bc8e5e3998a262828ec63c4a4920e68e428da97be16586d216887821018b4634a8d3e1e491165e3892a5554793091825e09e855e15b879287f964223b8aae5f54d3f185861a17f915d1b4c72e34f85a61b4878134fc39a924867a10690461cb87828da8d2a3b197be5649fc27cb84967c3861615392cd27cd78e0059555165c39a8da8596622404301089f131dc49e72f49f300b801e00e8a39165c22a564439b1cb8e423b18b3616581660e69b120e281065e88922133860617f8f129bc961e2858e3648c8c766d58cfa15b8d3e31489f2562a59e5274d3f376888e3044c770e6838a1cba6f22858ec63c485962cd961e48c8e6638da73e041874a6c485fe180930aa6389225e881665ae88da0788d3e31d86864459476933954d31de36a3b1872ea3e8c760ad8a3934fd3068674c9376184aa1299cd527cc16686790ee4388e0e27745971cb8ec60e681064c2860618085fe16589229bc8a0a2748f8e5e884ce3b1838a5ae8de224449231df9209241c68644545975e884d21cb8e420fe859616889f29098f9e2418d4e283830e2e3a3e67f989210e6e4920e649372bb80ea24d439b19e83992c7dfc21dfa0f90e6cb4639e841a34a839a2c7980aa3696312c7ce4634f8b1e0bb96ce5499376593a39a3e54b1f3918d3e493964a99c93710e6c41a0e6980aa368ee50e6cc923918b1e0e696f64e593cd0e6ce460e695324e5934139ec72e2d1a6f238d8e7a3dc950e5a4980aa7696313dcd67a493967539ece7a601839a55c4ee75c6839a54d4e7b1cb8ec65ef8c921688ee634a8e7a5bd8c5a83e9bae126a06d39ec39a39e95313b9d4a2527865a2bb9be25064e7b2bb9be134fd45e5059462a76944934ae36a3204c93621865a5634b1f8da949e2c78af25074c1f2c08ee5306e7365e24b4babf97d5244c9121ec808e2484913067866e2ff8921196c67a0e6c66219f839a196891219880a60058b3e2128b47169872e3b180365efa6f28db8e424c2878228b8a263998e5e659841a27e846615b823e097968d196c66219f839a244866202985a60db80162cf93ea1be865a1068781196c22a0db93ea1be97e206c8e424f982aa169865a2d18ec62f58f0e197878238b8cf61198a0a274856e436a0612d1caf224d836e4fa801603d80ad244c6622bc891219f8b4630789352d1caf2))) (q (q (packedGroup 5 0xa92022f5441b1b994ca4fb98fa628a67263f440f010840e1dd841a1c09f69106c0a61a79f69103c67e010867a3208686103988a1c08b1e74f8c5a4ca80ee503440f19f841a005840e74285972bb8595103c01619f86863208b1e1039d75165c906510441b1068c821a187f217f85961c09cc67d69f4e7d2932a03b86924fc8c5a6b0459732080a61659d0a7d69cd6103c40e4d649232b58ab622b855a22a4913316986e853484b79683a27b847f37618c9272e84b27c0479323b88f21f6a3391c0d3ce16298851a7c40e563465b7ab849e7ad445324a865aae79a49103c58a4d0439b27a93510dcca4240e4043010839a100872a0dc84521e04373010839a100a4260b98a0e94d872ab0997d26d79b1210385a6168a9722da8b720598b12927a96686c860614f811219f8c821a783726b09ce10dcc1660dc8e0e889a54258a469f5298e763838c821c0440f010839a100a9350dcc16671da8e20dc869d0e4c66202b404319f86620e6804291681660e485a2104a46210387921fca8e259f47f30ba99266cd872260347931e4969679896d51e4c2ea6cd9899103d596542a45a05995923ab8e0e9a895710e4c6620e4867a51343930e680421688412918901219e8849013d15a8799ed1010c66219f839a248840e1df8776010839201380ae27c81662988b0e1b58d3e8e4943a0448b7e51987928349d4e0869e251e4d3a24e993669029385013c3920e68922103877e1dd8b2e01381662648a628708d3e9f7a39250e811236d9115013c392010839a248840e1df89a212187920138616186a74204487f203a9d8275689a672d404f1e4839a248877e0e4840e1a187f203a892a11f8c8a67b847a3118dd6244801a2d7804d24ac65a740848e74647f34d0936a0ba9b364f547930e689221038042513884a507465b74fab9e805448725a8cfa2c48eb90e4c0420e689221038392059848602b892a19682ba6498f36594465b51fabf25204487248839a103839205980421df87761e487f224d80ea0ae84861969d3e6609ecd196c58a59eaa024a444872c48112320865a445848672d49370e6840e0e481661df89362658b462bc901611e981e05b9e8d2d1c616186a74247c4af3816a016ae7849674fa0fa771a90eae54997103877e1dd8b120448c821969d3e47b8b1d24dd9da52847f31e4941ea4080ea291832e3d1916e564a8fe1fc491326599a51e4d3121e493410e4c77e1dd839a2cb8a622c3a1c21b58d3e2148912) (packedGroup 2 0x55c440f010840e169859619f958a19e8662106459710385a6010867e029867a198934255c85962bbaaf66f890ee1c2943d103c66201090ca010840e04c80a655c867a55d941e145c516542440f01080a610395721c6867a5fe9595103c0420298702103471b55d871a56547032348687)) (q (packedGroup 1 0xa3045971a7866219e840e0109b5e1658702a55a0d11c0c67a1a58692822a0c21cd85fea81459757194264d2959a57095123919395106c71a) (packedGroup 0 0x597198840e010869e16587621e0a0d25658402)))))
set_option maxRecDepth 524288 in
private def branch1tab0 : List (Nat × Nat) := [(1,9434640312967181),(2,114368),(3,21043878587443),(5,41730589),(10,195),(12,38609033),(13,34288797342),(16,50689709),(17,8777842688104645),(19,3481037495973997226524),(20,28358763021),(21,21506589215),(22,62738054),(27,8494923115741329),(30,23795670665),(40,62738057),(41,25952829981),(42,4403831274281687125),(43,17479216168488),(44,16591649610400),(63,34133033501),(65,34274632863),(68,39919753),(69,19734307548180),(76,50691743),(78,2309849960703174187652),(79,11084677324422),(81,32131618447),(82,4602095831370792619),(89,55673428),(91,27418237575),(92,32002907853),(94,14177456371727),(97,16591646710411),(102,23124058253),(104,7189454645172868),(105,14389661999245),(107,4511425704497862283),(109,4262817198521873),(110,4475091396357649),(111,32405533329),(112,8319210108329677),(113,62744231),(122,63037151),(124,27690344591),(125,211743),(126,1182670669673065281819782),(138,28504801821),(139,2254039801739206746124),(168,14592593963652),(169,12252775786643),(171,17143954774724),(173,4132629718821316741),(176,9714395154229764),(178,14864921994888),(181,2356308178288649525922),(183,29046971013),(184,4006951489216804523),(189,3699788614818142854),(193,21516592782),(197,80961343525898519270269498914055302),(199,37587527688),(200,21380514333),(202,2038447215686724628),(204,31854777994),(205,45665790541),(206,1135521116681412910848137),(211,32808217241),(215,25682068111),(220,17077427285),(221,8328092872223),(228,17480692563496),(230,2180469986687986972688),(231,8742560897565),(233,9998206727893516),(235,19657937923086),(236,17144351915678),(237,6676408712721),(238,19662099983374),(245,2995968536751124),(246,11016497343630),(247,13078217176214),(248,13078217176206),(249,15487425658510),(250,13078081645710),(252,10491891345806858),(257,8953350598482460),(259,15419112235049),(262,17479759330844),(265,31865277069),(267,20075359784997),(268,61689487),(269,2217886949581217421452),(276,12116951109673),(277,30784706186),(278,25009673871),(279,20079520532996),(282,30646815364),(283,6768549873402519),(284,7191174652433540),(285,8495679036007052),(286,47795846),(287,60386471),(288,60378758),(289,4584152145472086189),(290,45664479821),(303,4602166747720152122),(304,20493317462059),(305,3754291961872069774),(306,10492234943190538),(309,25009673866),(310,4511848055746156715),(311,31452124810),(312,16105367230090),(313,31455794826),(319,9434640181114893),(320,2180902048993206372397),(325,5565804512557081),(356,17482425622044),(357,2291726523483958563356),(358,55413413),(359,61165190),(367,45137964),(369,14539888238304782),(370,21035958691346),(371,21043475934259),(372,33747742880),(373,21043475932690),(375,24602290323),(376,33618519735),(379,6592073953781907),(382,16655125669522),(386,61165193),(388,14037734197265),(395,17479759330856),(396,4584117925580195980),(397,33081648827),(398,17060088863),(405,4512200725850324647),(406,4185192074959933972),(407,8494098482813585),(411,4258587778034507908),(417,17555872906268),(424,32123213479),(425,8742592824322220),(431,25550480554),(432,1173552147475212284433),(436,17060095007),(437,59091652),(447,8949636793926207),(449,34140095039),(453,13286120701585),(455,7780092133965),(457,14659030946950),(460,7754883078391979),(462,25002261008),(464,13215652442655),(466,34274635423),(469,16524530505383),(472,34141467830),(481,4331350986195255360),(483,11772274744966),(484,4584115792197015182),(485,16522793293905),(488,14588952216088),(493,30657321157),(494,28507736708),(495,30655220356),(496,30657317508),(497,4601920457115530914),(500,15691842144905),(501,13148413566601),(505,7825802250514087),(506,34290121406),(507,3811382051075674114582),(508,8174891006234665),(514,3473900873656811167812),(515,2996110811738646),(517,22553967996424),(519,34289330875),(521,13488918399005),(522,50497613353),(526,8495683065444013),(528,27702433451),(530,16375136443421),(532,7367647746415268),(534,5851778914312),(536,150052317483155547928357006870),(537,1569904771330367199652364),(538,7780087144013),(539,7573660278349),(540,23667754636),(542,11152187264132),(543,32274486981),(556,16245767637132),(559,3981342218138134),(562,8494579525966481),(563,5851778915336),(564,16592178602157),(565,55617600),(566,8460704181212815),(567,8811239142405263),(570,16383207118022),(571,14321487285390),(572,16383207117966),(573,16383207115918),(574,16383071587470),(580,2143648556131511718428),(584,7332463239318171),(585,8989158306853068),(590,16799269720072),(608,27690343953),(618,11970670340647492),(619,11969020535539732),(620,28671613352473),(624,64326293),(625,7755433886634521),(626,15147331848357),(627,32806906521),(628,16796599290004),(629,16797136160916),(630,8597099699789832),(631,50497644648),(632,17553048041119),(633,17556950864097),(634,16245765249101),(638,4367980190405057186),(640,17209454072986),(647,5052770113198502417),(654,2309344500429030493316),(670,4262745249948174),(671,27296102066),(672,8743641203262),(673,3981685824961049),(674,8742560886297),(675,32670840503),(677,55617565),(678,6146152361876272652),(679,11773486375055),(680,7642403933415576602),(681,16247773284397),(686,31327619725),(697,6677218756628),(698,13219151768605),(720,47274312284),(723,16384952213190),(724,47270113360),(728,30256771280),(729,15491466895520),(730,30256771232),(731,30256767136),(732,30255718560),(733,6203463699599377),(734,16241463466029),(735,62229133),(736,32126883471),(738,7011619336587609122),(742,62215845),(746,16524814699726),(747,33349030563),(749,16455824940209),(751,14179335478925),(756,2165675692272667149),(757,8988606929140898),(773,14177456166025),(774,572145603695181455173649),(775,26129806186573),(776,15766344805012),(779,8213862748890262),(787,6783273793984147985),(793,525189921339430982128644),(797,2996029012062786056),(800,65134825),(801,17074683957790),(802,62745767),(805,1802990509703043594),(806,2273726899629872650),(812,8425243860378778),(814,17488499274923),(815,53310635),(816,10464719569439),(818,55617601),(823,16520099977756),(824,4258729888161243213),(834,32274487468),(836,30254932128),(841,8317832895993884),(852,34154340046),(853,32126883466),(858,8318177033165452),(868,7931631042380433),(889,33215563924),(892,16240656586797),(894,2310337160356260054181),(896,3970641080187689092),(904,14044591855645),(908,50155145),(910,8458829121741340),(912,49903267),(917,2301077688738366981282),(923,4115214007217778335),(924,31870799057),(927,7985440267853),(928,14594347673629),(929,4265291910770217),(931,3983406231740457),(940,6939651954751573),(943,605626866778426856116672138),(947,30254930085),(948,32677943980),(955,92332641),(956,49099411),(957,26267917802558),(958,26267917540414),(959,4476813809827357),(961,16315023723145),(962,34291182830),(963,34291182782),(964,34291178686),(965,34290130110),(966,7158254836244),(967,95297),(968,7711229236749),(969,17141808335492),(970,17553714658961),(971,58808416),(972,34155127023),(974,207637),(975,15489853374617),(976,20080191621636),(977,221977),(980,3753198353402339345),(981,207629),(982,14179201261190),(983,2002345645007969798),(984,2784860963086856),(986,217873),(987,219921),(990,203541),(991,22076029452862),(992,17143954770068),(997,47270083097),(998,4601566138545807502),(999,17555459489951),(1000,213789),(1001,9893134647961612),(1002,221981),(1003,13219143891480),(1006,11084274406020),(1007,219935),(1008,7591817206378556953),(1010,8495681051632267),(1011,203557),(1014,17480567049886),(1015,20493313791503),(1016,28941654962696),(1017,17143555268256),(1018,2996171402994012680),(1019,215849),(1020,199467),(1021,31858448555),(1022,16798213057228),(1023,2109728829800720906),(1025,7894519165300879),(1027,1182799977204654135915670),(1029,47795849),(1031,199475),(1032,55675557),(1033,8950049656045631),(1034,21035958691349),(1036,28502960193),(1037,25146775711),(1039,16798347274957),(1042,2291809883939958286),(1043,2291988146703880272),(1045,4472889415840273),(1047,11429486858281),(1048,1588262417554745356),(1050,30255718605),(1051,510976471268150108261444),(1052,11583438240915504),(1054,219977),(1056,8494030173342384),(1057,213837),(1059,217933),(1060,211791),(1063,4473854444977681),(1064,16383070510219),(1067,215893),(1069,16591650652817),(1071,10464695165449),(1072,28328671325192),(1073,17281662946454),(1074,58815584),(1076,30253613652),(1077,2995966926399505),(1078,31326309005),(1079,305071034699754558386605986948),(1080,215929),(1085,3665026610400276),(1086,39220169237),(1089,1173569424516829970999),(1090,33350340308),(1093,8174891275718697),(1095,25012295335),(1097,4348696121435297928),(1099,31865018565),(1100,16592452526734),(1101,2227144306348737763464),(1105,217969),(1106,8174885222515241),(1108,8743629372953),(1112,16240656597037),(1113,14595960946716),(1116,1792762621681473227908),(1117,14252498304657),(1118,2292093905709086808),(1119,4262744314625553),(1122,4476739048717849),(1123,32274501292),(1126,16793901017173),(1128,27418237485),(1130,4494185912738326660),(1131,8494923123350156),(1136,4475043132611002398),(1137,8317827512573997),(1138,6697835649908895),(1139,25818583069),(1140,7328126363509257),(1141,7931421658528912),(1142,8390129538383985),(1144,3805764099283476),(1145,13079693835915),(1146,15216179495071),(1148,8598479468276272),(1149,8493544427823752),(1150,30255717009),(1151,4475784486941992086),(1153,34154076905),(1155,25140471955),(1156,50427043),(1157,6561083451716687889),(1158,8811583144565402),(1159,8319476778981417),(1160,27430831692),(1161,32812922551),(1163,3419215019385358),(1165,16592452820685),(1167,24205521631312),(1168,8421869745159830),(1172,50155151),(1173,16240655489578),(1174,12116951121961),(1176,8495198262872719),(1181,14041903602313),(1182,16588953962641),(1183,14819295572011025),(1184,12116139511825),(1185,27425580685),(1186,23666956333),(1187,15209858668683),(1188,5845323887116),(1191,16111004374693),(1192,8330918537796),(1193,2039504469950226446),(1194,2189638680840124831882),(1196,7191173310781572),(1197,8495750445097632),(1198,3537025568188162069),(1199,13378805029968429),(1200,4511425017169654925),(1201,16271321677),(1202,23130361487),(1203,21513705501),(1204,2198915739890854699056),(1205,48792122),(1209,1959073028040613194780),(1211,8423386415454379),(1212,7332601490135211),(1213,62212749),(1214,31319214733),(1215,16105367230093),(1216,1201771840001557844749332),(1218,33604335251),(1222,6765864145661961),(1225,22555175703065),(1229,6857160631783561796),(1237,25004376600),(1251,13213483676169),(1252,16241463478317),(1254,61165199),(1255,4294759441364491396),(1264,21243959945),(1265,27686674053),(1272,13219141809168),(1294,2180776548676056467600),(1302,16383072353937),(1308,10877042234505),(1317,7258430177813007),(1318,32677945038),(1324,28502960157),(1325,4331880749772153489),(1329,1958710906290777125912),(1338,8988057583333526),(1339,8670640303840903),(1340,15208520952974),(1341,7825802240273551),(1342,4602448914733434018),(1343,27418237577),(1345,60391079),(1352,4041991681919467548),(1355,17480558378014),(1361,16518481994268),(1364,32262643752),(1368,4584466533713525914),(1369,23666968621),(1370,7330466882428973),(1371,8740318607605788),(1384,3176524833227033096),(1397,28476211228),(1398,33484820693),(1403,65136361),(1412,4185544332631105577),(1414,33341632596),(1416,8459669873147932),(1423,3826243311280357406),(1424,4367838968524921506),(1425,31855822893),(1430,3837642940619274),(1431,17479216169535),(1435,17209580414122),(1440,32274470565),(1442,92324429),(1446,62215821),(1449,1135327028492898556722205),(1452,23376048437785),(1453,19257704591894),(1456,17553714658969),(1457,6414018143354392),(1458,4902734446778917384),(1460,217929),(1467,8670640303853206),(1468,17273063298706),(1474,2217886527369828997274),(1475,16455824414833),(1476,13218600484383),(1477,8743765175856),(1481,15490524457101),(1483,33479305876),(1492,16246170290316),(1496,8326485940748),(1497,1802990509703044621),(1499,30107057296),(1500,60378761),(1501,15483263068296),(1503,4494292362021395106),(1504,2995969477325329),(1505,4060853804172389518),(1508,33603536538),(1512,34274628767),(1514,2217886738614036551834),(1515,34274629791),(1516,11016497345166),(1517,31864490628),(1520,4257954459204536365),(1521,2051559162755627710123),(1522,16317976496781),(1524,13081847090847),(1526,8459669889669728),(1527,8319476780027949),(1530,158105283006704062260080749917334),(1531,2002275619864320516),(1535,31189975049),(1536,28495620126),(1540,8494029762536073),(1542,33483506381),(1543,47795855),(1544,300138674135202012910626620570),(1545,14959416075126792),(1553,8951012522253888),(1559,8742562471501),(1561,17557086397135),(1562,39854601),(1563,28507671068),(1564,27690344069),(1565,4493340454049879174),(1566,44849469966),(1567,33479305881),(1568,2217814681019461762743),(1572,24444698143),(1573,30252809881),(1582,3826242898158187544),(1583,8495674732651148),(1585,8950049109503552),(1586,17555727924881),(1587,8142461599575702),(1588,6554746359915017),(1589,30794951373),(1593,2039503989719982125),(1596,1588048768432087560),(1602,16271321668),(1609,5849485163033),(1611,30254925972),(1612,2092913033848825864),(1613,2292089703466545672),(1617,7825802248416935),(1618,17487022119591),(1619,33320),(1620,5005819829821960),(1621,4186670233060135433),(1622,13081172066463),(1623,8736188997324809),(1624,2217814786571769293956),(1626,12802238980617),(1627,1144938178544640932005018),(1628,586260312361920717789430946),(1629,2290613476231229969),(1630,4265087359810577),(1631,7755158359709835),(1635,7473407935416332),(1636,28507683357),(1637,30646815369),(1639,31317904009),(1640,15348110268461),(1642,61177511),(1645,14321486209675),(1648,8037184165743241),(1650,4295601049061874729),(1651,17276559788172),(1652,5279768801946375172),(1653,30113579037),(1657,21043878585877),(1663,10464698316809),(1664,30252827281),(1668,63012976),(1669,30646815373),(1671,31317904013),(1673,25009673869),(1675,6907270063018241561),(1676,28590663542801),(1677,16247770136621),(1681,32677140652),(1683,4241209726851438234),(1684,27567937707),(1685,4511953608862430379),(1686,8950866217568796),(1687,14175547701263),(1688,4584397534632884248),(1689,15350262228135),(1692,2199422119911302156368),(1693,17549417076365),(1694,6554196604362761),(1695,2290860669618169329688),(1696,29583837337),(1697,8947292789809673),(1698,17480565685788),(1699,10449124860425),(1700,27702370844),(1701,16522789568561),(1703,55999244877),(1706,16447756389007),(1707,31856085641),(1709,28088537734),(1710,32808217284),(1712,8736188997325321),(1715,4439155489703537726),(1716,30253596825),(1718,26335964616796),(1720,12872058743950),(1722,16588959996561),(1723,3764658697),(1724,32122948237),(1725,20217226874383),(1729,2310156276534588028047),(1730,31453435533),(1731,4529722125584520842),(1734,3983268792786985),(1735,32124524173),(1736,16454603069093),(1737,16516475865744),(1738,10876906703889),(1739,28095355529),(1740,66968787),(1741,8326472806934),(1744,4584082119786591403),(1747,12428826978315801),(1748,33348768421),(1750,17487961642190),(1751,34284602015),(1752,32275026597),(1753,1792762621682010100868),(1754,27425327757),(1756,25807577628),(1757,30255718093),(1758,8495681723275972),(1760,51304497719),(1765,8953905886898382),(1768,13237654558633497),(1769,1876493624517343769),(1770,8743762542094),(1775,4476815299096638),(1776,16524813638827),(1777,9859944751049745),(1778,8846768309871245),(1780,17003562232999),(1782,17556546607275),(1783,13147876695693),(1785,58818656),(1786,16245767616140),(1788,17280317884556),(1790,17280318675596),(1791,32258736784),(1792,16245767637147),(1793,8670640303837831),(1795,45656349204),(1796,37782032),(1797,30253334161),(1799,50405392),(1801,22994559117),(1802,16385488820896),(1803,7930802914541198),(1804,14040419341449),(1805,31451845677),(1806,32274994855),(1807,16524543875235),(1808,32273451175),(1809,8330252164685),(1810,8389370411040910),(1811,10874740047388),(1814,65073217),(1815,8743636204564),(1816,13214557413897),(1818,1625876454459603950601),(1819,2562979757172204040),(1820,66649153),(1821,55679069),(1822,3848347209169083053069),(1823,4402843701846534161),(1836,41452062),(1840,30252809873),(1843,1921890321471079211025),(1853,13696690890888),(1855,8175853072579625),(1858,32244027932),(1859,1050361397559742051192967),(1861,30248),(1863,2290930479857430041),(1867,14785216100999216),(1870,5851498428953),(1879,17556945861792),(1883,12252776573075),(1890,3753689549730226697),(1891,1921636923615767436297),(1894,2039502820675179033),(1899,5992634760845836),(1905,20438914697),(1906,12117487982637),(1914,1607637500245373820877337),(1916,3752985868604824076),(1918,11548804289432584),(1928,8316591367289901),(1936,2254563516986391015944),(1944,8326479624729),(1955,6202226479489041),(1962,16317833628297),(1969,4185543092987781149),(1970,2254761083292252940848),(1974,5849965719210504),(1979,22859012653),(2000,4089163892431401),(2004,16245362603660),(2005,7894513926599199),(2008,1792762938340823075972),(2015,4349860167098376847),(2020,4349224855137492108),(2025,13483945434861656),(2033,31326309001),(2038,23128252557),(2039,16861822276773),(2040,65132265),(2041,3500891359399975558),(2048,8316592178887725),(2080,8174891812573229),(2084,28494080647),(2085,13079533876787),(2099,28494080651),(2146,14038809516682),(2147,10280714513697284),(2154,13081841319574),(2157,25854794584089),(2158,14539889302847001),(2159,2292129221326943254),(2160,59091664),(2162,19734307548168),(2164,34288008379),(2169,213845),(2171,3501489495608204420),(2172,8847113526539938),(2173,2125489689979423114394),(2174,33733826186),(2175,16524812852395),(2176,12186336434820),(2177,15489719176334),(2178,33479309472),(2179,16935246204054),(2181,34288812751),(2183,31858448015),(2184,4511425704485265035),(2187,4259575132483541069),(2188,47270111824),(2189,32123213450),(2190,2355930438593145549965),(2191,14321487254151),(2192,8143080477519510),(2193,51730597),(2194,529828537933653616107524),(2197,53578405),(2198,153357),(2199,31328409797),(2200,30256742041),(2201,4474469959348756),(2202,21244223109),(2203,17487022119654),(2204,8354875116201114),(2206,62754447),(2207,60378767),(2210,32275026660),(2215,4511953607518947994),(2224,6838640511356036),(2225,16524814698668),(2226,62773993),(2227,16317982808177),(2229,16270010957),(2231,25818595357),(2234,32262414992),(2236,7188488948357770),(2237,4475465417031236652),(2238,31452124815),(2239,32808217236),(2245,17074301029553),(2247,11842739051140),(2248,219929),(2249,20075359783428),(2251,14041897835146),(2252,61689481),(2255,8142874722520726),(2256,32123213453),(2258,13078217174155),(2260,2291251243922454),(2262,4602449191089046690),(2263,34291176167),(2264,174879),(2265,34290107067),(2266,34290893499),(2267,34288009915),(2269,16262640148),(2270,196437),(2271,8330648263209),(2272,16383072345223),(2274,213885),(2276,32405565645),(2277,25146769567),(2280,2621096005265814461961),(2281,211839),(2285,11016496292491),(2289,17205419667098),(2290,25550483114),(2291,8777776389260450),(2293,220001),(2295,16524545479340),(2296,16797136956052),(2297,16796599294612),(2299,34289608370),(2300,7473128781458061),(2303,17060085274),(2304,8777913827689634),(2305,215833),(2310,12956179180864048),(2312,28398221558327),(2313,13287999749782),(2314,4088545416598033),(2315,19244814706705),(2316,17060085277),(2318,14820950895009800),(2320,17075377134292),(2321,566865534806481813436712090),(2324,17548607307414),(2326,30254924433),(2328,17549419700384),(2332,3735817411837107844),(2334,4265287872164372),(2335,8989020060222626),(2336,8742592824322252),(2337,16383207119558),(2340,66942647),(2341,23380884732441),(2343,29712021170),(2345,17144226360012),(2346,4265433496824852),(2348,8811239547181722),(2351,25146769038),(2353,9861875204631560),(2360,25854794575913),(2361,4331669298866136214),(2362,34291184318),(2366,17143962128088),(2369,11839114384521),(2370,33348993128),(2372,16524537586317),(2376,6674118883865),(2378,11547632702889480),(2379,15966570569769),(2380,24202295917081),(2383,4404040660652468370),(2385,8494924194462872),(2386,4349401671831469208),(2388,4041993747406069902),(2389,25854790905911),(2390,4476744831642174),(2391,51304494647),(2397,14940098106510),(2398,19662099985433),(2399,15487029034649),(2401,32929827469),(2403,25854794051639),(2406,2183901960995908116),(2408,8743637002814),(2410,8318658069502604),(2413,33350342356),(2415,16524806543015),(2416,13078217176217),(2417,56396918864),(2418,19662106279450),(2420,4602342188274773150),(2424,4263154077150216),(2426,31326308996),(2427,32125832838),(2429,23932512403),(2431,14820951302643780),(2432,17488500085946),(2435,4582425770739182734),(2437,51304526398),(2438,6836922120737924),(2439,32811110504),(2440,31858448010),(2441,174925),(2446,32274501324),(2447,17074704732876),(2448,19657938711054),(2449,33479309520),(2450,16524543891627),(2451,33479303328),(2459,45665790484),(2460,4265081716355601),(2464,8326479622664),(2466,32123213455),(2469,26331377314824),(2470,13081841052814),(2471,8987506343507616),(2472,2292129434739424793),(2473,4006951489215751851),(2474,7473130101828636),(2476,51304526446),(2477,16592989691590),(2478,59070508),(2479,55465242143),(2480,4476745898278425),(2482,11839786261130),(2483,7514824228755220497),(2485,16245767606917),(2487,51304524910),(2488,16311525660298),(2492,34290105531),(2493,34290103967),(2495,15147331783189),(2496,2183831377619987473),(2498,4265083456990225),(2500,7189451021032068),(2501,10611339793),(2504,1173569881637981285913),(2506,14588969297037),(2508,10104240880494604),(2510,31854777999),(2512,28507736741),(2514,17143555261073),(2515,34291184366),(2516,3754291962946331277),(2517,32125832847),(2518,9893967214714376),(2519,16239836553773),(2520,32939018884),(2521,32939018893),(2523,28507736717),(2524,2217832871891193919138),(2526,17556546616507),(2527,11839114910340),(2529,31720030253),(2531,8600133716494996),(2532,34290890399),(2533,2183901960995908164),(2537,22962927837710),(2538,31863179908),(2539,4602202692574348450),(2544,17141406466705),(2545,16449637537418),(2551,15284770008231),(2553,53303467),(2556,16241461893165),(2558,8953906152959155),(2561,34290130107),(2563,16593392081550),(2565,31452124813),(2566,30255718603),(2571,16262642201),(2572,3500820990655270020),(2573,11841933744778),(2576,4087232486191633),(2578,5216923521681932),(2579,25809944630),(2580,19246962976785),(2581,34157218490),(2583,15961203954184),(2584,30256767175),(2587,56959113),(2589,32405559968),(2590,2236207379969595496098),(2593,16591650660000),(2601,64084191),(2605,298910405483810527054027113626),(2606,47270107665),(2609,30256742551),(2610,6556411099160204),(2611,150285),(2612,3356882414049760301),(2613,15961203954193),(2615,26348661325),(2616,8743636187673),(2617,19257708261905),(2618,30252810385),(2619,19662099986969),(2620,31180518001),(2621,4264467271268889),(2623,17479206497820),(2624,12528158519831),(2625,14039212169865),(2626,19253275406870),(2627,14038137640073),(2628,8811378326978195),(2629,5316572067735800836),(2631,25543392915),(2633,14321487258247),(2634,13081841319566),(2635,8847524773337796),(2636,6274935718704688),(2642,16386405753454),(2643,15147331820165),(2644,8493750992066186),(2646,13975596903566),(2647,33476156052),(2648,9575444504648712),(2649,29712021162),(2651,8330237719057),(2652,59091616),(2655,33737496747),(2660,16524812864206),(2662,15147331832453),(2663,16796194523781),(2664,8495682662785167),(2665,13033550353),(2667,14038138165892),(2668,1922197484753781599876),(2669,3735817413582200452),(2671,8988400770710690),(2673,32126884011),(2674,13080635981883),(2675,16240655538221),(2683,7297072978272909),(2684,22053722157),(2685,22860077101),(2687,4185192351471292457),(2690,8174891000975405),(2691,23665383469),(2692,189281),(2694,8319617181243044),(2695,14820951305003076),(2698,4349860170331675281),(2699,92324432),(2700,17144229513944),(2701,30657317513),(2702,31328406153),(2703,16592452820682),(2704,4258729881844623949),(2705,27417975433),(2707,30252806801),(2709,31856088719),(2710,14321487269511),(2711,30256742553),(2712,8495681052187276),(2715,62738063),(2717,28368792755),(2720,19261483662873),(2721,26267917517343),(2722,5984022706571452940),(2725,32405564111),(2726,4602484643750046878),(2727,16383207119502),(2728,31865280709),(2729,34288006839),(2730,14041767813261),(2732,30253331089),(2734,21998972981777),(2737,16591649587345),(2740,12116681625641),(2741,34290916539),(2746,15491464773785),(2748,2309849960703853955738),(2749,92336737),(2750,39879192),(2755,14171400083996),(2756,48792092),(2757,53516353),(2760,7224499296082059),(2761,6694384871677453),(2762,92324377),(2764,17143954774676),(2765,15902170780814),(2768,92324369),(2769,9432438199556618),(2772,4294759446736347274),(2773,4476741737528857),(2775,47276409424),(2777,24606965804),(2778,14311924965896),(2780,14311924978193),(2781,4403444383362913414),(2782,31455794831),(2784,15487022740110),(2785,15970882085487),(2786,34290891963),(2787,7570571696660),(2793,30256759449),(2795,4439755276799274151),(2798,34290916542),(2801,30253596313),(2802,17556945845913),(2804,8315629299851309),(2806,11016496290955),(2812,17077414462),(2814,12117486934061),(2816,22858979853),(2817,11704364718605),(2821,4294759097229713034),(2822,32405564109),(2824,30253593233),(2826,33350341332),(2828,34275421351),(2829,9858297366852113),(2830,17143555240593),(2832,62750375),(2834,2996171391300291593),(2835,4185192351448453670),(2836,17556943498407),(2838,14038809517709),(2839,4493411031109430934),(2840,16798885462741),(2841,30252827289),(2842,7588219999858734614),(2844,17143555243665),(2845,16591649611424),(2847,13492662082096),(2848,22185841286)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check0 : fits4 (runProg 6 (evenMask 217) (s33586,get4 s33586 0) branch1part0).1 branch1tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after0 : Store4 := carry4 6 s33586 branch1tab0
set_option maxRecDepth 524288 in
private def branch1part1 : Prog := (q (q (q (q (q (packedGroup 6 0xaa619457c02a9dc515300aab7544ac02a911511b00aa8b5444c02a7f9510f00aa2c1440c02aa6c50ff00aa1ed43ac02a9eb50cf00aa3cd42ac02a8d650a300aa47d41cc02a87c4cdf00a9171336c02a87d4bc700a8bc5206cfb642885ae1048036680881a258a64e3208cde342959255fa22e563481b42885ae680881a9168166560957e617958d206e45a059867a5118a4642885ae58a955a15c803616f80f63179a0257f9a5a24b8cda41c8819428cfb6565867e3eda45a05984121e086faafc9591145c2ba14550972bea55941dc03659185bd419ccd2a9050472e79c3d40edd6a14c850a7239b0a749501b406a03613ea0ad406c52a1429ff5404d012144852a83c501380d851e803500b13c9ce93f4c036a054fb700d86f216f4fa300daa0e16f471b00d871a16f44df0ac98be1374f7388d82b1288d6a21bb95191e1d7da58880361bb8785012c02a2888a1a032a2c2888804913dd1f23dc84f63e3de5ea129e313dce0be7b089a68274f376e79bba13d9a293b9d19a0594bbb00a918e3418bba32794f93a1ce8677785328114e8714a8e853aedf0e13e9f453acc03614b85bd3a1c5267954e7b3948e5a1d44e5f1bb920137ccdbe0ac4de306782b121cc44610f887277285bd158c5624e485bd361cb8ea644d832aca92d35ec02a111a83135ce6b2324e37a0cd43a70e98fb1309c7fa7524b7b3ab97151c8c52a805456b1caa965159cb7a15985bd0decc92822850a84142bf22590690acc56a37c85bd02dceae291898e18e9d1e899a3fe6ea80b630982b20af837aa459af516fd55e1bb97a619f955e16f955e35ca6ba1bba2f65e9404f0bc87220134d7355786eead94d67104a46116fc01616f4d3faa1a6c24658dfe901aa828bf4d2b68b9b81265c57226589c9324c4f2147a0b9311cc46811850a7ff4c4713e852a82e4bcf64386ee57c4b5f1bb95e92d2d2ea1bb92292d1c0da6514b1f111a8792bcdd76124a06d290db4a71584ae6784a1fae1a10a85d8d8685a4a0365396e527cc9f2838a0f2359a0f527cc9f235e8d6e83f49f34b4a0e5272da7235d8d8285b499735c8d8685849376559d6524aebd213c9255244c5328414907141a079234ddb21449da5218e3a698595911cec6b69f98a011cde7f28c793911c6d7c24e4471789189c91c2c6e255d4703b019dad14bdf0e7f2852e77043a78798fa20e99c7a5ac469f0dba732a3b462f24b8c5e6e945f74aa856d029c0a64f6421ba66a94e15b420f7a39952083821a76545a769384e5168ca7e1cc86bd165e1f28b0804a1b185f665b42d70bb9931029c0a64da413304c8a2a1f7917104cd0a223e8ad66d940a71c893b5013c36e38f8eae86f404338f8e0e7e9a61500dc67e0139d160138036029a45a0598412168804254e867a51aa8ea1e0972a74e813258d404f0b586e601345170bb83d5013d592198867a00d80a6916816610485a2165851668087821be804e383abf256b8e8657f404f42d8ae2680a45a059a2163838c6229092e60139ba1145c5969168166104a8ea3209d0a38385a660295f61459ba1169ce0e2be8eb2244459791681665088e0e6808e8650b45176a791590b5c036029a45a059804255d82d6010982d0b5c66219e841216880420b587821be869e0ae85964c042d72908afe198867a263841291685a20109b5ea3a87821be82d642d8976885aac62348ab22828f0a34d8c7e3768cc614599265a18597318a8f5145d45252b94be62e94c22ca82f221842d731882d6649a8f65a142d753394c652f40a701082d602999d50b5c0360b583fa1c542d70b5958a198867a507851655c42d7010957500dc2d600d86625b742d70b586e616942d718a85a6165803601082d65d087020bb867e5cf9b360598a622c38fc2465862e98542d719f804200d85961699b5e58d938a1c082f249292465cf9b3605986d6a5c879a1dd877e1c282d65ce470b0bca7091c0c67a51a45a700d9531165c03616585a61989719169c70216580361989535165c04200d859616985961c0c0420294597562859600da9a64cf459700d804216545a71b99735165c67a50680a651d440f825a11100dc59610380361dfa972059804219e866219f86e64ee948e03a85a60bba5e260b403719f80351a1c2ba0f540371988036165840e010867a1ce86e61d886851a7d4d6afc94d11a1c78210097f252380ea60c982e64d966100dc66219e840e16580421a188d21b9803512fc03e009843e11188720678cfa15840376d796626d780360db84be1c08776a5c81664ee99261a794ad1c0cbd64a6869e46c44bf1be84bd1a1c67a1b986851a7e5ca3eda406287948d1a1d3ba5fc982e60aa67252345a7629a82e52b459719f840e0108596169877e5648686a5c8166198841aafc95951a1d5926d7a972059867a198958e3839342507a9029c045971038042165866219e876255d8782100959250795964549509165c5961038042234959219886861dda876a5c816655c8e4661b9909) (packedGroup 6 0x1cd91a20239b793bbccaa2fa8d0d2e1e12a84887fe75345cf72f9cc61239cb9172d3fa57544cb23d88f2281a819004cff240785ca17380122e184c935fd10e1b34d4b35291d275945237709fca1489f69352d1d271b4d2330a8f2d32bc90285148b74da88b50cecbf20ce4bd376d85267bf4b4300d9849294d84e5fda4325994997807899684b49f3428a805272e0de1fea0ed265e05e2f49e25171e0e283587fe74c442f08880622f9885610ba24a3f586ee3d58005085c2160829c85084c2121714227763822671a491f4458a01232d9d2863486f2cd863e192a3ee53a91b1212cd1621b46233eb9429171d1d27638202782432332d84e10a5cc023414183005957503fc29603f832225681da20b9176a498a2a1f6879235281823278cae4fb8ab62c583da40888b2064826a0de432303f829635440ff0c89cc20a592ae17186ee03f993a23286f2064884a188a1863b6a17e6a5855284248cb3458d22516991d171c2964ab85c6345945a164465f30093dd171d5960c8957a3ab82964ab9cc20c8865e1718a2a0be831245d958a2bb941e5609572294891e441465f730958a3ab838a6a28ef6467a3d63bb92ad171d2ae1978aee17190e62d045c73aba3a63bd86fa0fa81b207685c6560465f73095890c8c2961978d520fe867a4ab8b1e0c885927f3465f0fe829625681da20b9176a4987920c181824fa8a2a53c4477366aa122d4438727c899635f89c90a5c29616a937619790210a5c29616b88a50b3c6f24ff42970b3897210f88a60fe83060a4829623289720b384760f692da5069c01060c1820e1ab21232c0be0bd48a71bc86ea55e4477022807e0a342cf072847633e83320b388a609493f1229c2ce11d88a633e8c0250693b2024912650344770b38b16232823e4088475232c2ce2c5902225c88ca22c8242374932a24a48cb07281d210f937602693e50b3d40a008941a50885aa23281922b48832159ab7a4c2920e0f482ce4e291f5508d40a008941a25c92da11a88b22fd8242376541b300846a33e540b07281d210f887a0bd8092026937650285ae094940f1ba92ce55e540b25c843e07482f6072887a026937622c81ca0cc92894ffc6ea1b895b14fed5e242595e54fdc622183a5f54fcc8a64a253ef2cea9124fac43e21e82f602688ad4f9c87a4bfc61617fa5f54abd2ae68444eb13a92fd3dcc4ea3dc53df13aa2c54f6c4ea6914bbb13a8bb9411c4ea411471713aa8d116fc4ea1c5421b08685bd1cec4ea1ce402b00a85bd17dc5f616f473713a8735165c59616f492324885bd12fc4be16f53d7a3285bd0adc2b616f448712185bd232c8ca16f465f19785bd19bc66e16f485321485bd28eca3a16f403700d85bd4acd2b216f503713a90354f4c4ea9c4518f13a918d4f3c4ea941418706185bd1a8c4ea1a8527713a92754eec4ea7f653b713a9bd94ecc4ea66553af13a9a154eac4ea69441a713a81a53b4c4ea3b453a713aa6c948ac4ea48a53a313aa3f120ec83a16f51f747d85bd4e5d43a16f51b746d85bd46cd1b216f539313a97a901bc06e16f433313a83314a7c4ea4a751af46b85bd04ec4ea04e528713a92854e2d81216f52ef13a92ed4bcc4ea4bc538713aa835136c4ea136419b13a8199472c4ea472538313aa3dd4dfc4ea689463318c85bd10dc4ea10d4bbf13a8bbd4b2c4ea4b249fb27e85bd4dec4ea9ce53776ba85bd4dcc4ea5eb46a713a86a54dbc4eaa5f536b13aa7e549ed27a16f4ff713a8ff5068c4ea068536713aa239444d11216f535b13a999d4ccc4ea687532f13aa9c54cac4ea9a2532313aa2354c7ea2a16f531713aa77d4c1c4eaa54445b13a84594c0c4ea8be52eb13aa32d4b9c4ea8d052db13aa2454b4c4ea87e4cef33b85bd156c55a16f455315485bd118c46216f454315085bd153c54e16f455715585bd152c54a16f419706585bd151c54616f453714d85bd14fc53e16f453b14e85bd134c4d216f446b13a846916cc4ea16c45b713a85b516ec4ea16e44d713a84d533accea16f45ab16a85bd33eccfa16f4d0b13a8d09343c4ea34341ab13a81a9138c4ea138456f15b85bd33fccfe16f4cf733d85bd119c46616f455f15785bd341c4ea341417f05f85bd062c18a16f44cf13385bd4aad6161bb99293e1e1e677a40b70ba8eae291a6be18e971602d8f864aa419306485bd4abcfb656352ab126832d4a6ebda21e5297634931549cddc214c9fc9497c03616fa6e24a252576b0995d209c82676889a6797524f059822f08b851a1479e2e79489a6767422f7b2853208b4f2f32d8bc52c7c81a00d8f2d00ac02a2c7459700a859504cc02a04c524b00aa9b51f1c02a1f14a3b00a8a39491c02a7d850df00a90dd37ec02a37e523300aa9bd48ac02a6c3520b00a9b65480c02a53e51ef00a982146fc02a65c4e6f00a8e6d46dc02a5df51b300a9641469c02a61d519b00a97e90bdc02a0bd518700aa4013afc02a3af4bd700a8bd527ec02a27e4e5700a8e5545cc02a91c516f)) (q (packedGroup 6 0x2c4217056882502cd1a23768d0e300aa0d00cc95e00c80364da92f21f7878e23c8cb636b80b22fd929d00cc95e00c8dae132864a0508aaeb054033257a21600c80b2085814289a866e48188e1085c95e08588de23b4217015a216613805600c80b20ad9396599983e0158e6e345895e2818b72105957a0dc8eae0158efe199821663042b7257a21648184c902cceee3cb4033015895eaaa80324da935a4bc87de1e381e61bc934d00cc0b225784460ad807e0859b5200c939d0adeaaa015895e07993bd085cfe6084c68210541e70849d66352821502cc95e05081e6034a6b6ade85462fd844602c8d2237440b32fd8ba63b28dfa57b405725787660ad842e0ee864a015845a168895e0ad814210b83ba07980d29adab7a70da26a51c80b28858d3e1d984462abab5236b866e2fda256348839a17182271d7861a489405711685a225782b6050842e0ee81e6034a6b670da26a51c80b28858d3e2cb84460898aaa2ab8b0ea8f87ba0158a6ea6890de14d8e564338c11015c39a2c386ee257a216218805629795f9015c6ee1d9805654b8a225478c929854a5f24c8ce1218c95ea68835e2e1439b1bb895e0e6422716881420ad842e0ee947225781e6034a6b670da26a02ca21699188624ac8225171c6ee7339d8aada957d089cd3e1bb87666dc85c66538226318ab7257e4863257a6460ada21621842271bb8225218c57234f8861116c5a2050895e0ad842e0ee81e6034a6b670d8a9e1d9947214f854611688e3b0588df2ab864b2d891d62db445b1bb8766257a216481911687090826dc9542b1f954910bc0b216881422578b1220b91ae0cca5a90eec42e16a83baaa585a2257844606f845a31b8c6a395864a32aa21e27e87334338635192c95e9918ab231b844631a80b215b8dd232d8dfa348445b88582b634a442f168895e4da92f2281842e0948b7110bc95e16881424c143bbaa585a2050895e0ee932a0cc8dc50eec95e16a83ba1518dd90eec5aa02c82b6168895e11193d613483ba2dc85aa15b895e885840a34a91b63758ea634e90cd0eec0b216a85a24f5845a88582b634f81b22578b2e35789fe28d8a6e29c83ba0918b5637588e20b8a0d2807a12a7899cfe10ba1210eec6ee1d9829a33280e272c82ea87283b9116c0b2168895e895864a16a93d6116856e298aaa1192e2560509c360cca7f22e4825234487b5116e25602ca2160ad8766257844616a856e33daaa244b8ffa1168e1e27e864a1818a7d192c75e19298cd116ea3e38789f902cc5a20ad8766257845a2c4882e1cc808e237a20202c841629c8b6102cc5a225781420ad882ead48b822c4a21634f86ee1d98b2e02c89fe0b89b727d348df08f81924ca9c29116c5a20ad969a8858d3e05081b225784468bc823e0758fe634482429db845a3738b824ca91123bc9c7638b445b436895e16882b6050a2f208f8d123f99b6a4f0969a8858d3e06c8a5e06280864da845a4b4a0024bc86ae73d88de2b88e2d297d0da25785a20ad81428bc823e3448fe607593c25a6a21634f81b235e8a5e2b88e2e29c82c938bc6ee1d98cca72c82ea1d083ba57e961a3ec8a5a1e7a1e67e68eda26a4a5f16882b6050a2f208fa2163f9895e3448e2e2d945a31ba85a11c3c6ee1c3957e4d0aa4e50745a31bba2161689595265c2ea297ac6a95e42170859c99168e2160ad8d3e16889961bb895e564a616464a1e68708486561833655f4d3f1bb9c4e56545a325784ca3458d3e2658fe62898a060ada21616886ee56587663ab8ef6465a40628086ee507950a29682eaa4245a3870981a42086ee1d9840a6dc85a24d4ac7e4f2499734f8a2a2818a262cb8a125bb853a14d85aa0ad8766257a2163578e6e36ba1c22dc841640c8e7619d875e597899540ccd161bb958656483725654e6f25784c9218dc721bb876e218905134fc95e23b8aae39b8b611c3c6ee54295965648d3e1c34e6f25788ee2aba6460ada2162988e2f29c8d2b1bb870e5074ccb69f9415263c2ea0f5470f1bb95925659586ad595090addc161bba2160ad8fe60fd898e0f49c123329c721c3866a55c4ccb1bb81123329a8e7534ccb0449aee753498f25782b69918aae8708fe60fd981a29b9c161bba21623c88ee3458a261f285a24c393624f28eae2638a469c8866a4d145a301186ee55f986e24ca1450adc6ee257a2160ad8a720fd98962d98d122ada5c21be9c5a1689032afc86da57245a31be86ee95f95861bba8feafc9a5a64242b71bb95921bbab1288582b616886ee561959655c870eafc45a31bb8b0e29895965078d2a55c42b7257a216111a4be05081e20ad915238b8e6d0adc73e1bb8cca0ad8e3e642879a176a49e168986d0adce0e92f81e21cf838a1bb8446511a3760aa9036176920e134a49e29f8d7a556911a11882b68df9861089d33e4d793622958c623ab9bbd084c21208951271768689441d106147852a73b510774d851273e4fd724c9745234cfd614688d13f5c8d21499ef13cbe7f2) (packedGroup 6 0x16847f708fac5901cc0728c9478f1118d211e2ccea20e47133598819112c44a37b8bc51c3cb0e60046d32969e411b0cb9637e459344d9c3915bc916766443b24588bd081c5924ab41871bb941e0708a6e0ec806e06181fe1bb80ee415986e55c8e5a01181127564187061843a0ec86ee560958603b820510ec6ee01b957e01b86ee0ec895e015856e10e41c30ec86ee01b81c225780561b0843b50d942e1e78932663a146055aaa210e46c307086ee01b957e0ec895e15bc1fe03b89320449d65100d28a15741c30ec86ee01b856e100957e3ba80ee65d9cb21b0961a23381b207046c31bb8e3e4b19585100d43650b94421e78a3e100833515bc6ee01b960257a960e38f92c510ee7420ac440342c982642c908e42990921e78af6aa2820261e43b31bb83b24d040b729184021b4878a10e80b5137c79e32b43b306f87661378a6eb1ca54a0ec80562ad8ab23ba86ee1d986da55895750ecceeab1c8d3e25da1c229b86ee1d9806e6a4986e84aa1460ec8045137c6ee01b856e70489768709cb20ff8b72283a3b6137986e1b044dfaa8a7429db87b62e484dd1b0c3fe7e8456f1b09c5a15b871225da1c206f86ee3ba9a611b0dc5a15b86ee4c38712aa1919643886c20d38dfe1998a5696393451b0ebf24f2456f0c68cc238f871286e915686d8c5215b918a15c8b2625d8dd63458efa465919e3ef87f626542072338206216456f0ba871286e90c1100e3fe2a49d1d0eae7f215b437f2ac966d061c6ee55f806f1b08186606878e01b94023ed935d01bc78e01b86c20ea818625a8eae0df934e4348402383933a9a886624d1437f061878e25a83aa1b0806ea3890d24ef406f1b081860df8b12606806e50490b6650406f1b083aa061837e2c4870e00d95e6501806e0ff952e0ba975e6cd88d629889c51c3c6c20df8b121c381860df86f24d8470f42d86f257946c31ba8186704837e606806e0ff8186211870d0eac6c220d83a91b0c1862c48036680aba61bc930d0eac186524aa4e7074187061a875070c6ee56095921b686c1061c1860ea84022294187061896a87083aa606840262581fe33e8dc6044873a218418725aa1c206181c220c83aa606837e100989607f8da66e581121ce842d20ce206281a3911b0d576565941e92f87ce38f86c255c48271b998dd070c1c260683aa100989606182ce121e4be1a241df5689ced070e3920df8a6212141870ea81fe25a981a0df840262581de33e8826061819620ca2020f483c22c48b2e8708b6227f873a22a8dc632c88de92c81c2a158b9e1af85e649248df356910a10b48ab0ea840260698961ce896a8708863b0a842d20cc37e077896a8708485209e6d63ee418707783aa0f4818633e896a22cac1a408418746b883233e981a0ea840262581860ac84e64498a7d1cec1fe17186ee42f41df07f83aa07793160f083d2b068b1225a88262d88e022b48a7e1ce86c9209c3aa10082cd077c3aa0f081de07f93c5077c96a87083aa077896a20baa3e07f8b12209802621893864e9808e46f899a92c8df637a8625218c82e2c4896a96a88ae0cc90227728da605c482720b8b1225a8861100c402a1d43ab07f8b1225a83aa20b882600da3928708a06881a26a218482707f8825218d31638043ab07f88aa2c4896a2d88a7207c88620ea9e9a24686f250c48ab2c4896a2d88a72a1d803610548631bc950a9c595810dfe392a1d8a721e3837e1d984168e48a0a9bd8f1e0df48378e48a72abe43ab525944d0dfc37e6068b420df981a1bc95910dfc37e1bca39225a837e1e38a0a2c48036192a6f68b7437f8e48a72507837e55ea39228280368d99b5e1b895110dfc78e8e48a36282a21625a82ea0ea90d28d98afa3839a5e20d879a26a90a642e81f63d183ae0df96b654e48378e48b121e38a0a8d9896aa1d803621893ba237803622a8d8220d8f0e4e1877a1c648df33c87762f548638708b1265f88b222b8ad23c3877a49743ab0ea878e209e39229c8416a1d478f2c490b6209957a25aa1c21bc878d209c96a87086ea1e3d376408927919bc27604445c74e39319168c6ba32e445b1169b161479b39116c51214a9bb110bdd823b69d790e6c932645404f2578036100936a013ac7500cc95e00c8b12192882e25780368e4804f28192f100cc05602c804e60f805602c957a01580b25998b0e885805602c803229c984e90c86e65fd98161bc830289082da2a38c2200a404f02c805660d804e00c80b2015a2160e68682650439b02c80564ef80b2015966601389a200c80b2015895e885984a55e815e24c879e19d875e5c4a11a9db9e1d013c03202c8056885984e599957a013a84d0dcc0ba35e403302c80561058fe6612837201580b2105895e00c839a1928b720eecaae95d439b1058d1223593be050a26a2a7a2f251c87ba383839a14f8a5e5a895cea1094d90e6cf5271f8fd618691150dcc95e02c84164da92f20adca062dc40b300c895e00d936a4bc8a061f7ac761e388f232d877e))) (q (q (packedGroup 6 0x3c0a7c62698d4e1d1a492aac89629938b6218987f670c8aae2b882aa23b87ca1d986ee217898e1b8a9020c9886d263c6ee114954121bc0ae55243271bb8a460c98f8a879986e26b485f52895264aa955226395f51d9c7665ab95de1a794a11d9c7662889802515963a18b95151d9c76661494da4a495cd1d9c6e20ba869e57583d654f46e3109892e43d446f32d8c9e15843cf1b889e60848a6e0f3a4ea9d3a35e269a28a8b29b622e483aa1588d4e04d86aa6dda18a18943cf1b889e60848ec63b0876629b8ab22d8a20a3b08ec62b68aca1b889e60af82122cd8f021dd846e0f3885d11bc7762cd89262fa939239c886e11b8c2d269c2129d3a28a8b29b622e48839217c83a1d38bf662043cf2cd83ce20e8c2e2fd92011d9ebba8b29b6220e46e308486df1b78ab26ffa2091b7e2ea93a44bf65a9a790afc44610f821229b84be21c85620af892512fc4be6d7a79248444bf0848a6e19f8e5e1b786e26dd84bd1b8c44610f802600f892637844bf1a084bd1b7ca6e084867e3978b4a111843e0098b9e39491fa24987be92992220ac92e2334892e1e7827284f44bf46e92de48ea71647742133948a6e08486de12f866a19f86e21b993e11b8ce5225dac72974a6451b7ce5229b86de084e7923b1a36aab58d3634b82121cc81be9528ab65e490ce42a89e51b7c4be3948a6e1b781beb1ca74a9528ab219aaa99137d5d257384de57546df4d286da1b880364d344bf07f84be1d986ee1b68212145e79255d44bf01b86de12f9b5e9e4abca19a8622217957a3a08aea14591cd217ce2257344bf07f867e084ca6e084a74e2ac8682952421334d8d2e12f885e36a8212993485f01b885e27944bf34b8d3601b8e5229b8d9e369aa3234389e612f8e1a27e485f18690ce00f80261118de11b7c06e394a4a5142d4021bb935d12ec03621795ce1b695b502ac4ba15385fe022846a2e486de4bda5861858992408850a02a81660b3450b12e854e022846a2e485fe1b784ea1429b9d1b7cace2b29b0a1b344bb26490222b38aca18585fe1868a9e1548b9a6e786ce12e8a3e1bb899214186de68399ea269816663844bb2b389924088aca12e86ce264850668399ea6889a062698cb92a7caaa2b389924088aca2b188ba2a785366e786ce32b8c923b68a3e6f5869a56d4caf2648cae6f380aa32ec69a56f4cb317f86cd32bda1a0e89a99324cc922178eda7024c933b69a212a7c6f232480aa2a785326884c9326486ea5754a9f02a853267a89a66834a3f6a983a268847a3563858655e44f338e95d5109c1661e894e10c4c9920c49c262a79b9e1099ad613c9abe4be9aae6b788026624313324831228f4c932448a9f7099eee6b94a3f5a69b9d241ca3e2414a931de9289265ca9e1df80362a489964a24b8728f9e01265cb8632a899600d4b872a7877e2e14ba76d19b4a2b74b872a48fa12d0c5268024a9f2a7803632a8d0e3008a92a7c4b271449dcd2bdc46a00d4a9f00d8a92b009dc12a4d69a00d8a9246885ae4bd95652a4cd0a00d4a5f198a53d077c1de144900a73b4a3f14684f277b496b4688035244dae614a9ab1238de8279f8d6e79e47eba738035174e1aa479916d15adf021499db913dc4f6142852a7fc44f782984fa80a441b73a850a73e43e778e8506829431313e9ab1024cc020248469085c21677d853282b4217142850679141f32dc8b6e28287e9056cf163c48a0a17440b300d87123428719029d36a0b881ad013ca5ea5c806e00d8a92013897620690b606f85ae2dc86629188ab22828f0a4cb8d2e13d92864e880a618985fa4f68561029d7ca4cc8dd9013c04e3ed9341013ca92297806e00d81fe46880a602c8772013a88647aac75013ca5e02981fe2a4806e00d91a219e80b21dc804e05683e66d7a972059821628383120c392b607b8a9e788a0ce9d081f1085ca5e02981fe2a4806e00d91a219e80b21dc804e05683e66d7a972059a34a0f781ee2ad801a8248b6e1ee8dbe788866207cc216106415b15aa8c6909404f013891102cc06e1e0896a1ca8a3e23840a719e806e00d81fe4688a92297a972044815a02c895e885a886b1d84f62ab8a061dca6b623a8da636b9e2219880a5056ca5e07f811201b8036468986a07c817a0569c8107cc1fe07c9c9d02bc0f610b40a702b80a603c8c6240e4a93297a97201b861a39d803696d8a922a78fd214b4a9f00d82b215885ae4684a934f6a4412a3cdf21004a5f01b803610491a21df8a5e186aa0d297c41201b8036468877e25aaa0e28fc0361d985be235a742185822e26accaa265cc0234345bf00d8a622c385bd25ac06e1008566300861a3fe84f710080361d988d69d0861613d44d71429e5506bd36a4db81ae135491300d83e6472a4260328f59238c0363fd8719237c91278648bf3708db60ea43a70db83a6a3b48ab7f2852a7c348a707f91a11cccbc21cc486329991a905ec1fe05e485b34f957906dc91a06d483ba86856120dc90247848334ea8035168cdf6) (packedGroup 6 0x135c50613546df75c86de80f47a31e89531237d16e6b848cb30ea7f913bdf467c384ee7da489701888c903fc41e03f842921be8ce11741a3223808e068486b01b9285217c13601b81a9209cb122db480f32a8d051fdc6362f1456f15b88dd0f9c3e614c9df11fac5aa376476733c8bd51cec73a751a11a200a1251cec73a7508806847473b1ff8c251c6c5e621e47132e493ad1c2c0361bfc6f21c246e32418b851b7c49281a4213a7f99ca35882127c1450f748850e72246a752496c61bf468708f817e0629209198c0365b9462309aa785171d84216fc01655e456f146851e795455f0ec936114ac15e2c190d6703879e2a644fb98996b1036c55e69583a9035c0da035ac5e9f744df10f844615844bf2d09e09128c06e278448b3769b52374443b1ce85c64c486ee03d99fd106c08a4f44413106852a13e9d290f5de720829dc10f3de4e7778496779432b1289fd50c9d0a23c242e70b9a0521249d250b9c4ae1259d05084c4ae1259d1107cc61e3a9418f1289ee9056c52668a40b38109fea1289d0102bcb7209a91a1029c03602c87721df815a0638db2029827216e40a700d80b21df877205680a607c80ae32da9cd07cc03602c877e1dc815a0638db216e40af02b803606380b21df877205685ae2588d864a780a602c877e1fa418f02c877e1dc81f102cc03602b85be18580b29d0861a029924e02b80b202982be2e4896a10480361c4832502bc0b202980ae0ea896a1c4871902bc0a600d87721df815a0ca82b202b8a0a3998b7236ca1fe25885b902cc0a66d7804608480b20af83ce06382e50f3c21202c82be0cac0a600d877e69d91610b9da0208480b20af80a61cd8035063c15601bac6600d818e01d808644197260598c8249590127428c864a48c5652842bf0228af5084cb1202982120ea856616f902220c88b9084cb1202980361dc877e0568b6a9a7932e28282b23c392da6fc40b3084896e2c480a600d82be1dc877e69da69e458ac66044861a10b85fea7280b10afc21202982e60af432713a89290b9c03625b9c260de42bf2e480a600d856213a81364c8a36d084cb12029803641a8b6e27f8a0a1df87768d98f0e2b68d826fe8c0e4d98561029c036265ac6601b8b120b98ed202984121df87760af86622ff8c0240f821241a8a0a8d98f0e2b488ae06685fa9ca8625084c0362658896a8340a7265806e00d8b122daa69e2db89fe28288960848c020298f164cb8701029c0362cd877202984010b9c99601b80360118bfa0afa9721a942bf00d877641193de48c421334193de3b08f0902be36600d932e4ed404708480461b780ad02cc4be4a540af1a08a6e02b82be02c80460448e9a19aac5224742bf18680ad02cc2123948a6e00d80b2a8c8bb902ce36a02b861a1c6404702b821229b91fa0b982be011861a02c42bf38a80ad011ca6e08491fa24982e602b80469e483fe8828ab29d3861a11b8839011ca6e02b82be01189622d88ab29d38d4635090cd011c6820118a6e08491fa0c996a628843271bb83261be87f6524432729b821247e89260b980ae93aab8a3b0861a20e404729b821247e8046249957e6848cd2ac3a165011ca6e47e8e52011916629b821247e89260b980ae09b861a0ea42e729b91fa084892629b832a2d88ab29d3a64e09a857202b82be0b9861a0f542e7394a1c229b91fa0118b622aca74e93a86fa2aaa64e0ff8412b0882122cd8c3e3518a320b9832610e86ee0f3862110ec76613743d7993826a0ac8cb643343cf1bb83ce1b8892e53643cf24b98510cac0ae08489620a0a20a2aca74ea5c8aaa757827223f85723948a6e2cd877218682b287f8c3e28c82e60c9c0ae08486823458a6e47e8dfe0c986ee0ca94a24aa955257d880e582432b1bb832a50b954215b95e90cac6ee0ca9436580856e552432b1e7848a42c90ae42391824cd432729b91fa084832657395de575886a574432708480ae37f8a6e47e83260ca99124aa86865d5432b08480ae37f8a6e47e83260f398525d199060ae83290f3d83e0ae8a860f597490c9d4a2109946e5369f4253740af0848a6e27983ce10e8ab29d3a35e02b94b62dc40af10e8ab20c9a4ea1dc86fa2798b0e0f38a6e08491fa2498276102828209a83fe02b47f7649983d1d9c6ee34940af89780ae1bb876627a942d1d9c6ee10b80f627a954102bc76650a80ae54f47671888766109906653647671b880ae5d346e36498a2218b963910ec3260f38a6e364a2090c9c9e60f38a6e08491fa2498e522cd83263c5a8069d39b321be8ab23aa86828828b629f0a4a60ff826e25883aa2fd8c7a30b82e61b88766209843a188d6ae52899264aa443b1888b2210e974658e83a65d34767577942a54f843a57446e31bb86e21b695c11b8c6ee4d586da54e843a56e432727983ce29b821247e89260c99b62158432727982126d88a6e08483ce47e89260ea83267579bca93a43272798a6e08483ce47e89260ea813605580b232d9c3a30aac6231486fa)) (q (packedGroup 6 0x29446237f09fb21fe9fa1171dc5a16b45bf0e2873e8f145bb94b837916dc0361d0418306086e600d957a1b6818115adc9679a880279b45173c782f5128c5aa374418300d818260592d6060c56a060816616d9c12924803615a818205985b614586ee5b0941e55c80ee9a0a96e5619a122c384a116de6f600d93be5b080461d1838a28b8a1639aa69a06c85ae55e80363b197f67189492a398a7a3e4983a3da921aa58983516bc03661245a303c837915ac18214c80363ca9be514cc0364b59815060c01614c81826329575060c03614c8016060957a00d80161d1a1d25518d16145aaf643c91469069a1114cc53200d85bd14cc51614c8f1e29587469de8e36abd90ee438855f938837914cc6da14586ee34d95761d18e421bb86ea5e8810617a802a11987461d28ec64c28aee2cf89fa14c81b2157aaf643b837a438922e20a9345157c5aa07491120ea453300d87460e28f9aa4a85aa1a183a914bcc02340452b00d87a1145dc5a1bb86da145443700d9c1d10acb2aa3b83a63ec8ed626c43fba49910d0e4c03610a438f0ae85290dec03628043237d992ba7ac42f700d85c5077d56a820880607742bf00d97f508bc03616d422b142a26eaa7416700d9be5029c03655e40931d3803702482be00d899608b877215b409302985fe1c280922b48ad620c86cd024c22e02982be00d816602496820c89289024c09225c81661c280a60af85fe00d92da2e6837e22b41670af803615b822e16880a60af809200d857216b92da4ab837a22c88ba23f895a2c5816608a8206639422f08b870a02982be17f8a7e1afa49e00d82f65a092da22e42f71c2822e02982be17f8a7e927809200d89724b688ad08bc0a600d92da17f870a927822e185861a9e38ee508bc77e26580a60af85fe1c28782186822d0afc0a600d82f604d9c362e482bd0decb1e02442f702480360bd862215782f74bd80a7029870a02480360de85ae0e4872e3b1a6f2874a492b0c8e4228b8a2639983fa69d826209c82421b280de2b5838ea7b82f62ea879613d43fb02485ae1c280360fe82b21b2a9662658c9e2ed8ad625684350fec09216b80364c8a1fe66d8282256899614b4393024837a1c280360e4872a0fea92a09081ca1c0833214b4393024837a16b803619f87721df88aa7c39f8e3ae839246385261d5969a8c583cd029c09202988190ded0760de8035144d6460de409314c877e0248036a8385321df809200d837a5a6851114cc53219c809200d85ba2344533144803614c833219c80922348dbe36e8bd215a867a7718806738453314c8673144809200d969a22a45330248eb1144c09200d8512559451f149a0410dec37a147a75d0dec51e841409302485320de85fe19c968200d9b2615b46731c280362a486bd0dec0364bd9c2619c8379024c53200d92da1ad89964bd80925068712a67877e05991f21468f8d1c4c6b64bd80361c285322e68a927f746b700d86720de9c2615b422f00d92da1dd8616927822e275816519cc77e14cc67214c80364b6abfaa7389961c285fe0df85ba36f88ae6738ad61b3467314c870a17f8b9a00d92da185861a19ca49e2758ee519cc0361dc852114cc0364eb8b923f485321dc85fe1af870914cc036141d2f624a43231de803677085321419fca0c89f45168c72e1c243233008caa0c842970a596823288ca66688f362b744eb1c484e9157c37a00d451f1478721144c77e3ae450b20bab35138c70640944df2a58afe96644bfa8e9fc6a578c81013c04e12f84de19f935d137c04e3ed84bf12f804614244bf4ef86ee157404f704804e4ef446f15b9af20de444b1d19209082c16e97b40033f790023d5811e231820a05a80023d743234a785350c5d33215043132fb84490abc9aa01b9681069c4be144851a77441a31f9a7dd066cc463a181364e9862606684e2468806e068937e4da92d21ad81a622489562efa552108831268d8add069ce864b981a216c8dd1068ce86068873631181a6021802213a8bb229741a7311813606880861898aa611691a21ae86b64b09305068cc4606981a27f89b09069cc46069877e22a41a74b98dc9068c1a211b81a615882ae4b98dcd0abc1364e98c6e0c58ea2274808e21841a711b83a9068ce8611b82ae15881a230481361168aa613793a6468819a069862622484e22f585a22b786b619a83210abcdc20c58aba3a885620ab89d204da1890c5d3320c5846e18fc26a22a446f19f85b10c5d33215881360c593ce441846e19c867610e446f4cc856204d890618983160668c6e4688c6a48a845a2a98e960c886b64b08dd211b87321e344e318f86aa0c8c5fa2ec84e10c5d33215881361168aa63a58ea22478322217ac3ab1c886a19a801a0c543234cc856204d891e241862631a8c6e48a845a2a9832237489722c688422b786b64df43234cc856204d8c6a31b8e960c8491f2599305241c0864cc856231a8c6e04d8e961cd92ea25c8dd20c8c46e1e387320c844d7135a0ba14c9dfd) (packedGroup 6 0x2281a900ec2522db402b00d802a00e895e0778d9e08284ca0f4a2161d7875a8708bea36e85da027a6b623a8ad22b586ce1f58422b0a86561148379027c1de00a8bea2cb8a0628a8a1247f402b00d803a25781de367820a13283d2885875a9918aae2ac8ab65e4802a558403b0778bea257809e2abaa3e3678c7e08981c223a8a260828b562ac8aaa36e8b2e19aabae00e8379089c09e2ab8e4200aa96500ec0360b3921233a89fa1b0845100ac1de367895e23a8a26a8f84ca2fa8caa4338caaade803a18d8029070c95e0778d9e132806ea91820a0918aae23a87de36e810a044807eaf18032100409f25781de367820a1328b620278246a1b409f00d81de367895e2d88a0623a8ad62b4a6b601ba1c2aa884ca2fa81c239086ca1b1969a10885e608981de2fa895e2d88a069ad842287085e65a68d9e01baaa2132809e49242271929172027c60202741c300d81de367895e2d88a0623a883e2b58ad227fa64608284ca36ea2162cb9a560709c16075823e138887210086e2118846e21e41c32578b6229ca646870a21600d804e331806e07c9a8a17281c26a19d4d07cc03617741df00da216257806e07ca1c2aa881de15c8da6132aa5608282520d7804e1ce82262d8864a2818a720f088ea2b486ca188422700da1c2a5984e26a2abc63888e825e08fad082cb722db8a062d341df07c895e37582ae0778aae082845aa96864697b420b00d81de2ad8ab207c83ce0ab895e3758d3a327806e8858c0210897ca2f18d0e082875a1d49c1617884624fd804e49281e5082c5ea33641df00d81f20f382ae2578dd68858b6228181de08284c60898759131c20a2578b6e0ab81f201b9c160f4804e07991a2156420b25781f201b8dd62d88a060f381de27f8b6e0ab8d3a8858b2e116820a5a69b421ab86b26c1828e00c873e322420b00da216257806e1009bde23b8ad22b5820a1918751082c51e92f9c1608243cf110843e11641df34e8c9e07742af2578dd634e8c9e01b81f2870aaa21ce84c60ab8b622818a720f38e42077c9fa2f192ee30081dd0f3c036257806e870a2161389a8a1c19c162a594924ef838e38842af00d84c62578dd634e82ae48482ce27e42af2ad8ab2131895e3758d3a5e4a96627e82ae0f344c700d806e07c895e870aaa21ce8dd6327a2162e5859213184e2a59a49e5a6803210885f20a3a75611644c700d8ab62ac899a257a1c2885806e2cbabc6705804e131a27a18f83de2d58a323938e6223286c66a286a61678e2118fca0e0f28b71131cab62ab84c5164c06e07c895e870aaa21ce8dd63278b6e2d88a062838a72164863ea5688ed18fc036705804e2f08b96885895e01b81460f0911a188da8a177ce223eb859f3a0838f24c838d164c0362578b622818b6e2668bc22e5806e07ca1c2aa8873a3758d3a8858b2e19284e241c859e2b588ee08f859217a86bd164cb9632784221648459167db061b2969a0a3451f00d86ce1b285f21d7446f00d861617f85de75b8689116d1160de43bb17a8d7d0a8c23a0979c4907cc1f225783ba0a8811100eccaa70d937a007803a4e743bb25783ba3008cf60f384ca0928dd50f3cda659143bb06f895e8708cc688583ce6ab8dd632783ba0619c710eec95e3758d3a3459c1606f843e2f1895e87080e288583ba9918ab21b0442301b8d0e15143cf257a1c201b9c1606f8f060388cc688583ce091827639b913221c84023458c9e0158d0e0ee91b629b90ce3a943bb00d88d617183ba108952d0eec3ba108ce3e3838afa3ab9ada9b743bb00d83b90f3c95e18843bb57994e60baa5e107cc95e07c823a0978b720ee8b6d07cc95e07c82a30d59ad107cc06ea4140872e38b92356895e870806e021a76e30440872e38b92356895e870806e36b8c6e158837a04d81f2189808686281be8248482043845107cc03604d895e870806e0a881f244981bea4342a301b808686281be0a841f300d912606f977600c418fa7f84ae06341af7c39ce241784ae1679fc1068c1f2068856e06881ae158888e4b98dd106bc88e068846e37441a34b681a202381f218f8711068c1f2068806e6fa897200d8ac22b38ab613581ae0e2842249c41f306888a233992da2b08ace2b68ab6136a9f5068c03611692da068897222285b20ea41a300d81a24b6845a07c936a002815b3a1889a8a7815a2e941f3116a9f5068d2da116a9f61169bfa1c88dba2ff8aca2af8ab289c92da111aa560cc8ff600790721ae81f206883ce26e89b618943cf2ff87c1068dbfa2ac9f9236e8abe2b292da0de85c606883ce318851d07cd1863c981f2a578f269d8a4f91c8d2da144445b22788a211687223f292da1cb826a4b491611cbd2d2158472b00d98391c8d2da228808e1cd88a202387138808c45116c8a21c48992166845a9d98199116c71216688a2116826a244471300d8882227800a2b7470b5a688d11c0c68217146b733188491a1c836ae38d623c6467f00d85b214d467b4a2856e5a0aa0d19cc036)))) (q (q (q (packedGroup 6 0x1090ce10b40431718a563188042235419f3dc97de471801e20187fa1ee9cf21499c8905bc09e02b802a00e83aa34c883a04d80862398a2a34eaa960158446885895e01b8b623768ab22ad8c5205b804e00ca18a5dda69a1bea7c618990ce17188d62958042070416f00a809e02b803a0ea92e634c883a1f78a2aaa58056111a21601b9c1644481be4c285e61be83ce0a9866a0aa816e235408700e802a257813a0ea80862d88b722aba751021c02a00e813a0ea806e027a21625780ae34e9b424bb84ce862803234c8b2e2d88b723768aaa2ab88ee18f83d228ca49e3798312021878d04ec0ae257809e4bb8d3a34caa96111802a16a812e10b90ce04e40af027819eaa5895e991805602b803204f88d6171804e00aa21601b81c238f9c76383819a3148dc5067c09e02b8032013aa960158446885895e01b8aae2ad88ea23c8a0628a87de050819e3f985ae0f786fa07381e75dd82ca0b48879073ca56235a5a2070c4c6138838e618419f2ab895e23caa3e2b88ab202780ae00c804eaa58056111802a885806e0fd83d23718dd23148572067986a16c842e75390ce1e2872211a94b25e08751067c8d61718e0e23585c60668e3e1a284c616f81f1066e796966879e14782ba13640af00a895e02b8aae23c9f7e02b8ae2705aa96027805600aa21601b8fe617185b61dc874e1c387121c1833638f90ae9e5918231492be4c740af00a895e027803a02b936a128416f1719c5e13184e2618842a1d340af23a88f22818b66094823e0ea409f257a1c200e802a0ac806e9db809e00e802a0ac8562257806e05b84f610480ae2018a6eb0a901905bc09e00e802a15882b2257806e16a804e05b837a03c813a9918aaea8f84823a68dc624d8d3224c873a433413b0de85c6b0aa85d027c03a00a856210b809e16a812f168804d027c03a00a82b2158895e06684f6090826a20187fe7128dae140403b00a812e067804e0de80f210b806e00e895e067804e04b809e0deab722ad8ab218386ce1d4957d027c09e067867d027c19e013812e027895e00e8aaea8f8ab22aa843e00a8b2e07985663768dd2498814200c8b8234c932a11881e218f924a165813a4fd8a0a3af419f00e8aae257809ea8f8ab200a819e1598dda374848a2fd878e34c86c1067c03a0de81be2ab812e027806e2c3a74200a895e16a819e09488f236b82160159b22302842e1bc80f6132419f16a812e027806e00e8b0e9d0802a257820a0a28dae6aa821504bc03a2ab895e06788ee1f7812d067c0ba04bc07e04381be042409f00e806e2b8a21604b9c16027823e3f985c616d87721d3870e1e78e3e4a841473188379027c12e00e806e2ab895e23b8a0602780ae16a413b10f8bf604e8bc504bc06e02291a2067854e04b809d04ec6c247f409f257803a2ab88ee28a8a0623c8d32a8f8ab22aa843e00a8dda2fd8bc61b08bf62cb91fd00ec06e04e83e6070803a00a895e0278dc504fc3f6aba409f0f9813a257802a885806e34c841a078809e15980aa2dbabc618f835e19b813e089900e7f7a601027c06e04e814634e8d320278b2e0738b81106c95e19243e7027803a257802a1fa41cf10f8466118910e44a40ff7058d1216d87721d38d72600409f04e806e0f981ce02783e604e803a00a895e03f824a09492da2d98a06085a6b64c043e7257802a00e813a01b841a1358dc5085c3e608587fa201850e75544d703f9aaa13540ff373932a159403700d80fd0e6c0360e6464b00d86491dcc036288475f00d8e791d6c0362f3475700d88591d4c036388474f00d952d1d2c036548474300d9f551cfc036611473b00d92211cdc036401473300d8fd91cbc03655b472300d9a891c4c03658f470700d91c11b8c03695146bb00da60d1a9c036558468b00d98c5002c036002465700d971118dc036699462300d926d17cc03649945e300d926916cc03616c45c300d85c1107c036107441700d8415177c03664145cb00d98ad167c036646459300d991d147c03653644e300d94e5136c03657344cb00d9429131c03657944bb00d8759121c03660d446f00d984111ac036524443b00d96a9108c03659943fb00d86890f3c0361d742cf00d984d04ec03a00a895e37680360b3895e991813a16a864a00dab82121413b00d85b204e895e88582ce0f380aa00ea64600a8b2e70583fa00785c60de8c6208593224da88f10fec03610f846a2e484da5588ad60fe413b25783ce02a806e2cb808a04e854d0f3cad207742cf00d83ce10882ce153442300d82ce01b83ce895803a257a64600a85aa0138ece0de80f21718c622d88a720449d5275a9c8e07c84b90f3c03a25782af00a8dd900ec95e991803a2fd8c7e6d48c3223d41dfa1888ed00ec95e9919b522578b6e077803a257a64600c81e20f482ae2b4936a32f84624c28a390abcbf6a8f8c7d077c1de00e895e991802a159a1c22db8b6229c866eb0a822700d802a10e842d077c03a01b81c3022a9ad00ec95e00a803a374409f) (packedGroup 6 0x90188fe5b490ee94aa5321418165028c5321a480a1022c70a017c5fe017808a4bd8c0204a80fe4b293b2044412b1518432494815204a408b022805e17f81aa0c2854238c84310c2c1aa022805e17f8566030807e186843e40586460c2887a13383210c2c0c201f861a10f84aa44386160c244ab19185660c8c53202886927e28eda7e141ab003861a24e84b27ed81773b69fbd022c05e003857615e80fe1a885224ab8136082808a13281a9017c00e17f805e18681760c8849e3b69f210c8ceda7ed405f017861a05d92f630086164ec865a15183221279dba7cf9f72049869a3ff43237c69daa7c48dde0a781260e8869a175902e4078f56410ab4616086f505ddf2a1279fbd017c05e12c8c75017df1e1269cd5003df5a00396127c584967bc861a7d985b603f9f3212a92f676c861617f81267ac9f4aa4c829e01783a2679902e3d58f3a05d82c621189a23c1832112ac49612a9ef1003df5a1109f4a16c862a191864e10c9f4e1a4853286a85b61fc9ef2030805aaa985be1c286921529db21d580620e88f427ac8fc6187901e0039f6516fc3aa6cb820916dcb9a12a45b3405981e1fc81124bd84ab1869f5e3b69f65110c64217f90161fc4153110855a04480c201f8d7e4438ad2054887a3bc810d129c61a4bd893904ac12a7d1869a14c4433a7284131af853104ac0a27cd9f4a14ca9ca4949e6603f950604a8c4230d9f7a7dc8c9a3ba86461d840a30288432ade40a314c84121299f720288e327db44a718284130de9f4a732811212984127bd40a31bea9ca1a386fe1a4837a12a853e14d9f767bd80a212b9cc9028daca6b180c20289f7a5dc90168cc8c4a1398d6200792ae07399460d8810112ac6faa72868e44786927d29aca6b18652193837a5bb84b212a9cca7bd80c20d8ac8116bdf827be84aa7d345ab1948642191864e4319ace16b99462b39ac61b185a916bc6366b285ab1a48531165d2ae3178c820159cd5081dbfa0818cf9164c58e1648c5a74b41ff3318cd607f4593438a40631345270308109147c06e4ab413b128813a0a3451b0a884c63cf450f33e92ad033c1ca03345073188c5e17192ae140c44a99344fb072887907fc19222c410b07f810913dc1fe25f44ef07f898913ac1fe261410307f810107bc1fe07b44e307f976d135c1fe170439307f8391105c1fe105443707f85b10a6c29a10d428b0a284350a4c29210d41930648435132c97210d44c725b8435128c95a10d448b2588435095c25610d426f09b84350a0c28210d425b096843509cc27210d4253094843509dc27610d444b25d8435093c24e10d427b09e843509fc27e10d426709984350ffc3fe10d423b08e8435074c1d210d41d70758435076c1da10d41cb072843505fc17e10d418b0628435097c25e10d40fb03e84350fbc3ee10d42470918435092c24a10d41cf0738435098c44609842a72c182a5063c0e2063442b0e284490e9cb2a0e940ff03fabf9106c44617443bb39087c5005c0160ee441313a8541102c5ca1bb959d0f9ce5e17843df1c585f50efdb820bba6950ccc33275940b302c8af212b9ed90dfc5e60df43bb1bb83ba0af83be171aaf643b90e220a83790efc6820ee86ee0af842219c8ec60de8b3e1bb846a3e590ee901a5221beac3610d874293a85c50eec66a171aaf643ba4060e68b3e1bb866611a87420ba84366f183790c2c30a17b439b1bb8421035c0d61204387245a1690d7de26ac99e91082cdce082428f0a38435067c19e4ab43372cd8e6628c423f443a27208f426b09a8b26781431f0ef831d0cce15e200a1450c7c3c20f18cdd0c4cb5e177430724581bd0b4cdda4ab42cb25189321d642b70f385da12e42af0ae8afea3b869e3ec81563e142a705784faaa242a310284350a1e4063f8a6fe0c7426b1468526801426332a84e60cc8cf627c424332c840108fcbc641c83b9089d0ce46187f5085d7fe738420b0e192ad081c1a26734093a0180923c541f319582cd073c1f207385a907cc6ea16a41cf1bc80a5070c8c606fd5821bb8729067c2061bb873d066c5921bb960505bc3aa2fe80ad04ed17210d412f0eaa21e10041130a18b7610d40ff14184ed033c3064a640af0eaa64a100409f15488b1021c442006802e0339209013d7d244740434aba94a171403b50b86ee1474033ac5848500ac06e257a21600a803a0108032013808616a83aa0a8825e3458fe603f85c5021c95e00c804e00a803a010808601b92764da83aa4bc82760ad408715882620ac403307f804200e802a257806e01594fe0acabc600c405707f8111010ea96027805600e802a885806e0108a0628d8a6e29c813a17188d60ea815604b8c5205b804e705808602b416f23585c602181c104bc95e0108a0604e82ad021dc7602140af13184e2618874e0ae879e41840873838e3e066404302b8d3a34caa960278056111803a00aa216257806e0218a2a1f788e605b9b1e36b8b622ad819e16a804e00c812e0de805a0fa89361be839a)) (q (packedGroup 6 0xf9916e079846a0ae823a6b8832108ec6ee121846e076868606f41e70ff8a725e181d208e81e504fc15611b80160ff850211085c5033c0160a983fe12382de1bc80ce073813d033c2a60b7848e00583fe1bc80ce04fc29215983aa0a684624bf8371033c6ee12183e64ab82a60b7848e00f86f200583fe10c837a04f86e614c80ce0ac837e118887a07488dd04fc46e00586ee04f84a5033c6f214d837a1bb84860af92ae00f846e00580ce006847a126ab82129c62e11a449b0de85721bb84864ab80160ff81b2076824a06f890a24d8c524a98d163e7873d033c3e600583fe1bb88de45b841a06c81da91486fa06f904a0b3403f1bc80160ff802e007803e072817e0338a0e2d9928e1338321123c2a600583fe131844a12292ae00586ee12181be0e780461719c463458f9e0c8439f06f92ae1bb839d0b7c0160a986ee0b784c6112848a4ab848e01181be121839f0e782cd123c2a600582de1718a5611292ae315848a13188fe33186ee12181be2c188221f3906e1e6879e1b588d50b7c2a60b7846f00583fe3448a950b7c2a600583fe0b7a64e17143a30ff8b662ab81da23b8a2a5e142df0a982de1bc80160ff84321bb8e760e8a91e70b81b207681d207283e612181be21e818a118846e0a680e2233446f073824a65692ae0dea63e24289350e8ccc61bb86fa42582ce1d183210b7c0160ff84c620942a70b7846e0a982d71bb846a235838e12142a70b58dfe0a9894a0b7846e10c80162988b0e8f89aba0aa879a1bb846a0af84860bba6ce68c42d70c882de11b82a610c838a0b586ee12180162c38a623578b2e5c28cd21268e2a86042d70b7846e10c99920b542df00584a60e88b0a11b84320b7972e0b5c6ee11a88d60ae82d50b7c43211b8b0a0e882aa1b985320b782d71bb846a0af88d603b82d50e8c2a611b83a20aa837a3b6894a1bb858a31780f2366914e8c8907a205a42e11a43a3252837a015858a31780f23b68d9a4538f6e08d83a272d42df0a980161298a6e11b843226482de635838a0058a6e2c483e6123895220b9102466449b12685c5129c5c60a9846e10c849b1bb846aa5b82bd123c0161bb846a0af81be1238046a5b85c5123c6ee2a282cd11bc0160fd82a6357837a13580510a9d2ae00582a60fda97201b86ee12188d60578702110c01600a81be1bb806e5d884850a9c0164ab806e00a84321bb82a6171844211ba2fe6ae82aa1e6846a12182be06f890e306446f2c2843237f80162c38a6201b802a1bb846a12182be06f82ee243815e2088e463f0a4aa4228865110c5c610c86ee2a5846a79882bd009c03e009861221c42a74ab837a1108e2a0a94443005802a1bb81be01b846a12182a603a86d10a9c01600a86ee06f806e11a8486235879e0a9443319a843110dcd5e135443317186661bb846a005843223582ba1b9a49614c90ba40da3963d183fea14866110cc5c61bb80162c38a6219983d711a89c60de40171bb801611b433b19a85c50cbc68211a401700583231b985310c5cc024ec41ab1b681a9028cd3e02842cb2518199087df0a7ee84967c9407b01ea64e7ec821e4ab8942059424f31e8c3230aa485087c07a9939fb202281ce251816501ec08a09392ae0518dba7f29fb20c5821e7c38bda36b9fce323837a073891a25180f24859ce244880563f39ad243e82ca0669ebe01ea80d087d2ae36e9fca073854e14d9dc20f59f460878f227389fa202080ba0424317022843607341477f08146171430b00a81bd058c8a677086ea1bc8162136424f171a8f2088cd5e32041ab1b980a5054c4ae0de41130ce84bd022c37a014c08a0c280c20038c820038ea2003811201485620889afe054405301492f606a40530038222044840203086160148c823a88151088c0c24ab808a0939cc6161861672882224bd9c820e880a5088c08a09381121298565030c08a0c580c209384a608840ff17180a6235a82e11a40c30c5808a496811203f800e03092f63678cfa7f181127da9f467709fb27f39fa2185885601992ce5fb40c37f2861a0304317044800e36a8db615885667389ab609980ba02f805617f836219984320549b321ae4113044831673842237209cc60a682227344317022830b7cb849a7da424f173824e124849a7bc424f022ac4a7c541f304d8611044c11206ac08a496415301f81520d180be0434153002807e2fd8c2e31f8e961a0812b701810d014dabe01499f1044c00e1869eaa7f280c33b69fd1022c00e182808a00380c2044831617f99aa10c40c34e6800d022c00e30d9772ab4400f003805e1fc812ab13808a030805a16f408b003805e04aac4e022805e1fc800e04aac4e38c805e003812ab13844210c412b127848e7c040a307c8421022c05e1fc80c2022854a1108e3216b812a028aa6e050981e89f8a7e8e58c4a3059b2a09388e904ac44201787f203080e200385ae1da80a2a4a8a7e4059772016aaa6312875616a88fa28d836206f842211a98f20ba832e0a48f92) (packedGroup 6 0x6791863208041032c0e602f804a05382523bc8c0e0268116064800a166843e8a785661348d7a03290a253b414f064829a15485366fa8cb1012cef2303809a045843e22182561f0804a0b68365034c37a034825a0958051034c0be064809a30380d22ad838a6fa85520a68107107821a2d840d302f80e6002809a166843e8a780d203281061b28d7e17984fa0ad410706485361338d7a0a6930a00d83d207e40cb002809a303859a10f81d203281d61a9853613482ae658915d034c0be06480e6002809a303859a10f810607480ca034814e14d84d20a690a2107821a28c414f002859a8a7814d041c00a16680e68a780be064809a041814f159825201e410706485361338d7a0a685e64c2810607e873502fc37a02f824a091805102fc3ea0b0845e02f80fb06480e6002809a303859a10f8ef203e87c228e887a0318b1605382e102fc2c20fa845e02680be04340c735fab221c640bf002859a0268c0e10f802e02f80c610a87c22c5881e47b833608684631078079117c1920268c0e10f838a4439bea02f80c603e855233b87c20a490a2883841d0fac27a09f80890b0c37a0b0827a09f80510b0d022026843e0b0910e02e80fa11742c3064800a044843e166809a03990222c583ea8a782c20ab445f0649bea154829287080350fac4a292c882e88f910d0b0c19210f827609285361a9ab2223742070de85c6316a61d039c09a0de83ea039941a08180f2186842d039c3ea303809a1f080e63208616a5740e70de92ae31785fe0de884675da11603c80e603d819279380063d38f7a0b086167b743eb17f8ada303809a1f0837a1668ec610f907212392ae317800a11887d213386b20f5845e02f80ba0fa99620e9a0c9123cab2123820706484ca0814463303809a1f08ab2118848f015846f18689cd118c192118827e2228565118c1920de92ae317800a6fe811215483d683e445f043887a1c99d6d0fccf4e3d28fce3fc83f2117444316080a510ec03e064443328792ad005c016325440f0059765101c0169aa400300580010f9c01622543d700585290ebc01613c417b00581790e9c0161d5439f00584050e6c0161d2438f0058c650dfc0161cb437300584fd0dbc0161c8435300596590b0c0160b042c700582c50d3c0161bd416b0058169001c016001432f00595710c8c016569430b005941d0bac01656542df00595850b5c01654242bb0ae84110b2cbfe34142bb10386961a4a08d0a9cbf622f421b29887c107dc91a0b2403f005803d079c942066415f0e48079045ca6a1f040cf0d48055029c016029403f16380a5009c39208540171bc80ce005815e2c38a62264803e2cb86ee0de8116014841661f9a820b6834e1718c2207d8dfe2958c622c287be0098462a53821a100816e331802a45e86e614c97c62f582cd045c15e04586ee07982da11a41e715c837a03381e605780165cb85c645f830a13580cd07dc5c60de8c62005806e4ab8c82252858a838888e7b1415f00f86ee10880ce05785c60de80f20a992ae2a581f6252858a90e8f665b242a705785c60de8c6203380f200586ee01b82a6383a42a12142a7005806e00a86ee6148f6216741f71718a9638392ae315894a2c2836e99b84de42990b242e89f627b81f65b48faa0eba3a277e415f04586ee0cb4117033831a04588460b586ee00f842203381160578b06005836e0ba82a65cb82aa3e9a42d0a9c0ce00f831a10581160e380ee0a982ba16583790aec0161bb802aa5c859d0a9c0ce00f80161bb8f62a5c8439045c0ce00586ee079a71604592ae00a82a5045c0ce079a71600f831a10580161bb894a7ec81be254848503fe49214c40cf03f811600586ee0de84860338c5231792ae11281ce8708dda37586b623540cf03381160de80160a886ee11a803e10882ea03f848624082ba17180f62969ba694a88d641f972e3d1a4c50aec0f62968c629d696b503fc2de00582ba01180ce0a886ee03f42df0058a620ae80461718b1203382a21bb83d50aec016045806e4ab891613188c2354819e85a42275e482250abcd52082423b20ba5aa33faa3622b411700580ce0a886ee11a823a04542a701b85dd045c2a600f80161bb842206f88d60ba848a0ae8a460ab81b2045a6410abc01600a86ee00f84220db82ce1b98eae8ff85320af82de1be83a61218b1220b82ad0b7c5da8f28a7e1e442a7005804617181e60ba823a6cd8a9508ec01606f848a87041e700f8399033c01603384c61bb848600580ce11288fe12292ae3348b0a00f80161bb842206f839e20887ce01185c68b58a563159c46235906e3458b0e1e69a8264b9aba11a82aa37f86e614caaa691e82bd033c0161bb8d12033848623581e6005802a14081be1718e0e0de850639f41e74ab892e7ec413f00a92ad033c03e0058d1201b8b122d98a6e2a585c628192ae14686ee108846a7ec891606fa20606ca6428d8a49500fc0160a983fe12388260a9848e00f846e1bc80160ff86ee033818a04f92ae))) (q (q (packedGroup 6 0x53404300885c629580d623f80361e6805202382b22a3840233192ae15c8c56366914e450907a4388809008c0d600d8022014808e2a38041014d7b615882b209c888e18440434ab802200d801a02380820ac8bfe222837a98e8c5e1208c7aa7f402301480223018e2a1ed4023010802200d80ce18986aa00a837a03081ce1a08106106a396013808211440c30de80f2030853e24e8682015405300880ce00d888a22188760148626a298349014c37a0b0801a02081ad010c0220338036014808e010888a221887621492ae0de84d6317825a0398e9a79b83520479db9039c00a0d28625010c052020801a4ab80360de8c5e010a25e1ed8b8e120a9fd010c02a13b803603380520238116096853e25e80424ab802211187b2039817e0e9a1328079e267a48cce103417f29989922cca1d243a8d463858c7a0f440e71aa817d010c02a00d80e6010825a076885225e4043008838a2ce80ce00d9ae20f88a1a1aa86b205f80421ed8c06189417f38a8625039c02a00d84ee1358851014d2ae0338036002866a0de8c5e01484d609f80e6264a95e299a7de97aa9fd039c052135827e5ed92ae1ee87c21288b8e2fc8d8611f8211008c0d6033817e00884e62e480e61ef417f035803605f801a02380820aa88be1398ba2083c20e0de42ab05f808200680d600d837a1398b922e88c7a083417f035803605f885211c417f0aa8cbe05f42ab00d802a03380d60cd844621e839645b92420aa81d243f84e61d78b922e887c231e95d90cdc1ce0cd84e62e480e50aac4ee13a81e28e0417f03380360d940d70338036007811a5ed80d64ab82aa05f837a31783522fc8c8297a87c23a6ab310d9c00a0b0862619aaa765bc85fa2b78b9622187bd0d4ddba7c083527ed42ab035801e5ed84d605d40d7007802e00d83ea132837a04281ad033c02a23f80361e682aa02589c25ed80d6033842a22382b2133836611284c90d9c0d6033803602597b610a888e0ac84ce27082aa00a88fe1e68366112c53243286daad08ae643b88d649f89ce11a436700d80965ed842a0d9885110ac0ce02597b6270802a00d87ba1efa5ea26489ba2e383ea13b897a2cc817e0f483a90fac02e5ed80360f2817e07383a90f2c7be2e3a5ea00d837a042820f12080b1035c09622189be1ee40cf02597b627080ce02583ca1ef8b8e1ee89ba97a89c25ed820e00a803603581ce0ea826611683ea18086350fac036073845a02587be2e787ba26e89921c98b469f740d7264897a2cc83d226483aa099845a03580c90f4d2ae09f837a0328c5e035a9fd0f2c9c202597b600d885203384ca0d9c27e4ab837a31789c29878bf231e8c36417434b6bfa6a5083c09608397b627080cf0de80f2033842d0cdc4ee1ef86121158a8d05dc0362148175083c0965ed8036083888e09c87be1158561083c0965ed89c200a80360ea82b215c827e07384e60de92ae2e48ba231787c231e899226e80ca29080d61b790ca3b68ede6c642037249d0275e9d7e018838d07cda2a677820269b41377939ea60809d7500ac1364ab844a01b803600a8dbe370837a03c820e02381f22a3420f1ef87ba3018b0e298a97210ba3e20d2805507cc446006801e020842e30187b62c391a6a1785c500ac1364ab844a00a806e00d817633d87be006801e023808207b820d05dc3aa158808e07c4137357813605d84d613142db391832d0b0ce2a9d842b705082af02e81ed05dc13615c88fe00d879a05d808e02582ae096837a31780323348d9a44f90868e2933637fa2fe1eda25e2f28bfe08142af10d813507ecc56a879d2d05dc13635784d600d87be2ff81fa3018bca97a8136357813a096837a3178176081de4680d840e7a741fb04d843609c41373578036214814e2ff8bf20ea85620238136184848a04e8266116a5be476414f1ef808e02b413b09b8282045c3aa2ff80ad00dc09a30380361ef4107107805103ec1ce4ab40f701b84d500dc03601240e7a5787c1032c2064ab40c7159924216988862c5829aa8e8209012c1aa14c403700d8c0e026811601287c1010c886abc403700d80c60de804201b80d1010c0c601080ca00d40d30e48051032d2ae0de858a0268c0e1f0894a03c8c5e7599d322228c8274d8e2a27640c70108036135806e0de839203c9ce1010c05600dc0e60648036010806e07384ca026941a159809a30387c2031811601240c7031829a1cd841e4c283ca0749245031c0ba0434037039800a0268c0e166837a00d888a132888621d84c60fa92ae1f08c5e2b7838a11b841e9428e2a24e80bf03d8309012c61a185a3e500dc192026843e01282920a380be506806e6fa856603e84ce107842a00d404b06480e60268c0e073855214d80be0128b161f0404b6fa86ce17685ea10f809a031800a303859a47b87e20128116743404b6fa828a01280360ff86a5012c09a30397a2041404302f8192039800a0268c0e166843e03481163bc804a053825204e80ca4439bea53b8cee4289b5a) (packedGroup 6 0x259bea96a83da2b88e8e0e68701025c01e07392ae024837a317882e092aa9e23b87ca34580e21e6804a15c8cc6363914e41e88122928165024c82e0458b3200781ce0248096226809a10f803602a918e031409b20b8116026837a0168041026c1ae0a28b329218a0628a8a120de94f6010409706b80920a281da0128d6a02687c202580da9219cf611840db06ba5aa2b8804a00781ce4ab8572345837a032ce8e059409b06b828a2e38c0e0dea27e010409320b8b3200781ae09480926fe9bea0268bca3018c0e056aa9e20b811600781ce4ab81ae0de805a31786de3b68205026c1ae0248d6a0078252142882e04587c2026820d024c01e094850aaa7882e04581ce2ff93de00d820d012c82e0078b122098252077402f8f28531007c1ae007818e00b804a2c48b6e0828bfe0248d524f7994a481822a00d824611640c72ff80365a0809a08f86fd024c02e06b804a2c4820a2ff80da41aa1c205c80e6086aa3a080404b00b801e063804a0328092039a4861f68c79012c18e007802e06b887204c8d523cc81ea041803608a88e646c889a6529206047845a30e823a1188362264834628c402f00781ae06388b200b920604d402f063801e012802e4ab80c60e980dd012c02e00781ae0638b1203688ae0e9882e354819e84d402f06b817e67388b2007818e4ab804a100802e2cb8b1207e882e354819e0e181bd00bc1ae012840222c802e33f8cee05f99ce007818e04784ba0f384621ab812e039809292187da0898c7104bc302354863265292066338362116411f063801e06b80c635486320768509031c18e0078092076aa9d024d2ae067813a85a404b06b88b200b8cfe063801e05292060f58c7a8428c32921819d00bc1ae22c818e095401f06b8872007814206888b21d9801e06b814206888b201287463fd9289007c1ae0128b3621c809200782920a681d2072808221e916e267838291480c604b889a0a58035007c04a03683ee0078746145401f06b804a024801e047867a00d93d60f7828e00b810d047cb363b1838a4dc810633fa29e26487c1007c1ae024801e02687ae0f783aa100880e09a40db0ff8825024c1ae673887222c80921008caa0478cfe4288f0e06b88b20248402047817e673804a2cd87460368b12145409306b88b25a0804a5e886fe084404b06b818e0248262012826b0418cfe33b83b9098c18e06b8679095d28a047ccaa5a093820b2811d063c1ae05085124a2856e063937a0a3418f4d6818d050ccfa041409306b92ae19e814202483d616e409311881ae041887233f8cee4288c828a28676024421306b810633f8cee21c840200d99ce0c9a28a052c03604dc3d604d414306b867a0418cfe33b92ae21c906a01189fe1718c56052840200d8922673921a0508325052d2ae01185c6315906a27f81ae2c4867a084814a20b8143050830685742130118c82039420b15988b6041420361c828d07ec2e269541f3067a109027c03602741e70de81ce07980a606786da07c84d214c41e771081e507cc1f24288e522eb41f302981efa018f1d079e04a81c849275f41e330a8ba9050cd865268c2a1e38baa05088b1075c57e02941af06481a71ba80a5063cdda0c5851105fcaaa2b188ad05dcea241a410704188b1050c0360ac413b24581e504dc9ca83e413315b865ea83411f069826a1feaa09045c7de07588ed041c0360ea40e73758431037e1368348d7684a40cb2ff8bf2082408f62482d5014c2e673a832a7fd4043a7f818e3fa40230679fcd006c03600880420a0885204e8036008804209b82820ea97b6007840298888522ff87b6006825609e802a22f8da21168262014841e92f8479014c27a0a0826e22f845a26483ee29a83421cc83a66fd80c9010c02200a8392010805202387c22fc80cf0358701023c0360338852221888a023801e006804200a80220e484e20be8b3a135aa6222f80d607b85c607c8a7603240cf0068052010803689787b62e3820d014c04200a80220e484e20be8b3a00d899229a8052006808e1ea84ee032c8be0de820e8cf80b1014c04200a80220e484e20be97b605d805213b84f61ef83ca36c87de2e38b9e078813254180dd014d7b605d8042008802a00d888e22188761e982b21118846264839213882fa2ce805203280ce0c785a604684d636c8dc20de813603c8201033c4e22ce802e1698d562b683c63c4836e0d740cb2ce82e29a64053111839229a899213882fa2ce81420f085a6134912a8cf8c2e02c8379010c02a00883560e4402300d80221718042032888e22f8051032c036032808200680cd035e8d60de40cf06b8379032c022171a5ea014c37a3189fc1010c042008802a05997b617192ae31588fe0148a561e68dfe97fa5c5010c02217192ae315802a23f879a010888a0148dfe97f90ee030ea2e059405317192ae3158c829874043008802a23f80360108c82032808e0ea857217192ae3158a561e68dfe07ea5fe43b8b521e1404301080362ff853e)) (q (packedGroup 6 0xcb40270038b3e009841e06082e9009c00e00785c600f8022009968900fc00606a800e2cf841e02a81b207680325a290e6424987a06f40270c29b4e0cb401f00786820c240230018031007c00600c81aa0038b3e0c6841e043802200781aa0038b3e0c6841e02a81da06f401faca90e68e9801d008c00e2cfab2a439a3a642481aa0c6841e043987a06c80aa007c32e6e082e9003c0a6059813a00380460ba400f17180a6059813a0ba816606a82a20ff80fe041800600c82de0b692c5001c06206980260038006007850e0509bea027803e008805e015805a0de405f008800e01881a6007814200f809e1439bea0098006020837a016a6d6149805d016c0b2322805a1918085008c01e008405f0038062069801e050809e009805d00fc1a6007850e003802601b401f003800600f80920074063003802601881a6026850e0b4409b018800e026803e83b409b0698439018c062024851d018c00602681a6024853a155854e009800e01b837a01880b2071ac420ae40630038061026c392020c00e01e4027009800e001815e020800e05d8221020c0260038006147815d009c00e00980630d58079009c0261688005009c00e759808214786820de800600981f674f817e0188c7e2fb842d020c682088403f2528005009c4420014023147800e00184e201e401f00fa0ed003c0060de80f2003844274f800e0078356022400f00180f600381a615c801e0de815606588fe0018026038810a0bf80ba024809a06a808213882360398f6a00886fa416aab9020c0c6020409310d8005009c01e001843602480cd007c19200180560078436024851e009401f00180560de801e03441930698019050c1424ab414f357814d063cd5e31e418735784ed05fd2364ab4173090853105bcd5e05b40af35780ad056cd5e14b414b35783d504ec3b24ab413706192ad04ccd5e342412f3578785047cd5e0eb411b61992ad045cd5e0e7411335788d9043e79214c41071b892ad040e80614c40e79a68531037cd5e98e40db357887d035cd5e92040cb357a511031dae214c40ab92f8531026c9564ab40973b18531024cdc24ab407f0e2853101bcdc64ab406336e92ad012e1063b6a10d007c00601b92ae03c858a74f400f001807e069800e33f837a0a989560078b8e89f84660ac82b602c401f069801e0038cfe0ea806202481a60038cfe00783aa006800601b82a60e48c120128e261714093069800e33f801a7d4800601f89560a9821679c80565ec817901fc00e069801e33f80620ea401f0698466003c07e003801e0018982020c17a79c407f0018956135807e001400f003895600184d6001800e255807f4ab803e0079f69003c00600384ea00781a600680062118cfa7d4807e36c8dc27e89dc27f39fca0859fc2019838e015811a0ab97b101fc3aa15992820ad807e5ec83da0c38101007c00600792ae00f800e0e484e20be8b3a020837a6ee92ae03c8c5e74fa0fa0d6a4e5020c01e018c4d6001401f00380060e481a60068cfa5d4802200785660128701007c4e22ce83920de801e370853601285c629d86769f7805f0d580b1012cdc20d580d5007c0f20078391008c2f6138401f160835674f400f001806e4ab837a16280f200384d674f400f01b92ae2548b1223f8006038800e331837a0158c5e162a262366914e3db817a08c400f001806e4ab837a1628c5e0038a722c481a600688ba2b18b2ea97833e93984d683e400f0158007018800613284a20038d52008400f00188fe13184ca4ab837a317804a0648062006805e007800e096827e15a9f967c09dba2f9840d003c37a018801e003405f018801e00184ca4ab84c623f837a317804a02986da14c805e3b18006006819213292ae0de8c5e007855214d9f521b3860e987406300184ca02080624ab4083020800613283d5020c006007828283e40633178379007c0620648c5200184ca4ab84c612888fe0208cc62fa8cee078801e21c8166a8b90f24518d8a06780a642881ed007ccc631492ae23f857200740830018062006819212884ca1319bf20208572320837a0248d868a240934aba74e067a17e3b880c9020c00613284a201881921599bc20069bf232083d69d381f1018cc5200184ca4ab84c623f804b0758cd6007cd9a453a3d6030400700781ce4ab804a00189422458082066400700781ce4ab80060188c523318572366914e8f5aa2e0598083018801e05d81ce3204063029804a00781ce4ab8306001801e07381ae4ab884608b837a027853e317a0268289e36018837204986da0fc400700781ce012808206b92ae0de8c5e08b809e21183068559e368098cce001806221b408306b88b22fc801e073822e02782b2002811200781ce06b822e027a28a079804b012801e07381ae02088b22fc824d020c04a00781ce2fa824d012c82e00781ce4ab857206b804a02081fe22b8ae20de9b1a0594083012882e045801e07392ae15c81ae02482760928082aa788ee3458a2a0de810e) (packedGroup 6 0x1984c28968169007c0723f18ff2130a0b5003c0c6004806a0468cc6002802200380262c085f2188837a110803e44e914e8e9a3d601e804e6ae804623582ce3848e0603480aa2e2866a41082be957834d004c0122ff80e600780ca046853e01d806a037802e1718e0a00c80260de80ce82ca03a00a9e4900cc11a2ff80e6006a15a80ba0aa78f80ce049808a0f9402f19a847e0de81426728276087401301a8cc60028012029802e00c8092008402f007811a0de853e01d80de09f8282010847e19186da00b403300780ca046853e01a8032039a14280ba0aa78f8bde00a4033046837a032853e01d8bca01ba0a278da02600ac126005401f01d806a0468cc6002801e15280ae2f28bfe00c8012031803a00a805e838403b01680922c09e36020a026706a13a70880163b5914621381222a84013008808e004403300280de01a8076007811a15280ae2f28bfe33188fe00c801303180222c0800e020914e8f5807a19a80120af80460b38e4a03d403323f811a1528cc60318082453a3d641e803a0178032383a2321c0816611a848a0de80fa1ca405f02e837900ede0e83da00e041840e7a2403323f88d66ae80c1007c402029801e00c803a003840201d83320979fb100ec00e01d826e099821500ccb7e100401f100811a029800e062806a002801e23f800e00ac092017806200c80866ae809638385c61c0866a0118a6e00e813e03c83a202d802901dc0de01d407b171837e48f9aba059406b0de80de01a80772fa815d01ac132046800a01aa17a843a0761548496813406b002806a17180ce85e406b037866a11f404f00880135a28165002c00a01d8149002c0120de800a18680b1002cdfe01d85c60de80ce27791568e9801201386fa191a616186800a043921e037847d002c0760138646002ac4237f85c60de80ce277915a8e29c5201a9bd2040404f01e8666b0c8076171837a033a12e02786060ae804e028409f199807b01d85c60de80ce00480be75d406b3ad86da016809e307401301d8dfe1868012181861e0de85c603389de45aa3d601e83fa18a8069004c61a01d836218783fa181862a37f837a17180ce277916a8f5801229880d67b7a04203aa11501ac012181861e1869ede810a11601a80eb85c90fa0278fc6016901e1b6902901ac0762fe80d61b58b0e03b401317180ce7b7a042845806a0a780ea85c811a2fe80d602689a232a82c682d8f761a6801103aeaf6045407b01d83560514077186866a3a6800a3a780ea01d837a9f780b101dc0ea1868e921a0800a3a7807a01d812901ec13a03f827609f807903fc14204e40eb186866a3a69b4603a837a7149b4612590166df40eb7148152677408b029800f022868200380c701b8379003c0260c2800e17180560588379015c09e008400f19a800e03180260c2804603f803e4508fee4538f6e0de80ea12d8236113815605080568418bea02b40ff031810e0278b7a04f408b171837a03380c60528057050a0f9003c0c6059808a0de800e17180ce015400f003839239d8701015c0fe1beab5e43c914643b90e2293811e0158e8a3458e3638f8f16043400f059808a0569fb1001c00e001814d058c592003415f063800d056c006061800d052c222003414310d800d04fc006102413b003800605b40af003800602b413700380060564133052800d04bc8e2003411f11d800d046c00604c800d045c00604b800d044c11e003410f0018116003410b1c7800d041c11200340ff65e800d03ed32600340f7413800d03cc00661840df003800603740ef00199c1036c0da00340d700180d600340cb00180ca00340e700380065c340e3452800d034cd1a00340cf316800d031c58e00340bb161800d02acd1e003409f334800d026c0068b3800d025c006614403b0018039024c92e003408f24f800d022c94e00340870018311020cd8a003406f317800d018c916003405f250800d016c0061214057365800d00fcd9a0034033001985500ac00659a4027003893e008400f029800600a816600982ea00f80560fd830a00381362c380ee2968a6200c813e06f890e20883be0cb805a06c86da02a405b00380ee9e9828642640570018032003802a059813e06f80260ba8d3e42782d500fc00600c800e058a97201e801aa3782dd00ac00600a800e009803206e82e900ac32e0ce800e00a916a8f5ab4100aca4e00a8e3e157402b0ba802706082d606a80fe0cb800606a80fe00980a6023800e138807a058801a7e89b026be80960bc81660ed81be0468a4a171802aa2e803100ace4643990ee43887ee955402706a800e04f804603f817a26085c679c813e00986ea06f800e105813e260817a0b58006003802a7a6890e00c402b001800e2d6802a06d9e966a08405009c00e04f84221ca81b60af400f00380fa022401f001a7a9003c0a6003801e00983ee00f83a6015805a1718f7e0de876e2a0849e0b5863a0cb405b1998025015c2ea00fc0260fb800e00785c606a82d60dd80fe))))) (q (q (packedGroup 3 0x1d85c60388379003c0363e085fe044868219a84260c882ee1b68172104836a01f86fa8d49801001c036185837a02e91f1000c00e2ff80060038bfe0268caa0468012036801a031807601a80de032814200780167fd9dd60009e760949f01005c1420de8d162f880160099d9223c81c1009c24a89f9c8e1249de1005c40e005812604b824a89f8051007c11a00381420328bfe0268caa00680c601d806a809a0a278d8be200a400f00380c601d813283e400f06a80ca046853e01a80760318026003801e00440272f88bde808401f007a02278a802a826401f0079dd67fd8126) (packedGroup 2 0x1800e000800a029801201586da3a58c52008801601181020598d16042401719aa1823b5857231482ea024803e0cba42244e40130528005003c002002813201240070de800a000806e9874003002811a000855a2e6855204d8ca202980060048616003401302980020468552)) (packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check1 : (runProg 6 (evenMask 217) (branch1after0,get4 branch1after0 0) branch1part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h30 h36 h64 h78 h84 h87 h90 h92 h126 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zc 11 (by decide)
  have Xab:=zu 21 0 [20,17,53] (by decide)
  have Xac:=zu 25 1 [24,27,9] (by decide)
  have Xad:=zu 21 1 [20,17,5] (by decide)
  have Xae:=zc 10 (by decide)
  have Xaf:=zu 23 0 [19,31,7] (by decide)
  have Xag:=zu 27 1 [25,11,59] (by decide)
  have Xah:=zl 23 1 [22,19,31,7,55] (by decide)
  have Xai:=zu 21 0 [23,17,29] (by decide)
  have Xaj:=zu 20 1 [21,28,52] (by decide)
  have Xak:=zu 21 0 [23,5,53] (by decide)
  have Xal:=zu 25 1 [17,9,57] (by decide)
  have Xam:=zc 0 (by decide)
  have Xan:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xao:=zu 27 1 [26,25,31] (by decide)
  have Xap:=zu 19 0 [18,3,51] (by decide)
  have Xaq:=zu 23 1 [21,31,7] (by decide)
  have Xar:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xas:=zc 3 (by decide)
  have Xat:=zu 21 0 [29,5,53] (by decide)
  have Xau:=zl 26 0 [27,24,30,10,58] (by decide)
  have Xav:=zs 23 (by decide)
  have Xaw:=zu 19 0 [23,3,51] (by decide)
  have Xax:=zl 23 1 [22,21,19,31,7] (by decide)
  have Xay:=zu 21 0 [20,23,29] (by decide)
  have Xaz:=zu 21 0 [20,29,5] (by decide)
  have XaA:=zu 21 1 [20,17,53] (by decide)
  have XaB:=zu 26 1 [27,30,18] (by decide)
  have XaC:=zu 23 0 [19,31,55] (by decide)
  have XaD:=zu 27 1 [31,11,59] (by decide)
  have XaE:=zu 25 1 [27,17,9] (by decide)
  have XaF:=zl 20 1 [21,22,16,28,4] (by decide)
  have XaG:=zl 24 0 [25,28,16,8,56] (by decide)
  have XaH:=zu 21 0 [17,29,5] (by decide)
  have XaI:=zl 25 1 [24,29,17,9,57] (by decide)
  have XaJ:=zl 21 1 [20,23,29,5,53] (by decide)
  have XaK:=zu 27 1 [26,25,11] (by decide)
  have XaL:=zu 19 0 [17,23,3] (by decide)
  have XaM:=zu 23 1 [21,31,55] (by decide)
  have XaN:=zl 20 1 [22,16,28,4,52] (by decide)
  have XaO:=zu 24 1 [25,28,8] (by decide)
  have XaP:=zu 21 1 [20,23,17] (by decide)
  have XaQ:=zu 27 1 [26,11,59] (by decide)
  have XaR:=zu 21 0 [20,23,5] (by decide)
  have XaS:=zu 21 0 [20,29,53] (by decide)
  have XaT:=zu 21 1 [20,5,53] (by decide)
  have XaU:=zu 26 1 [27,30,10] (by decide)
  have XaV:=zu 23 0 [19,7,55] (by decide)
  have XaW:=zl 27 1 [26,31,19,11,59] (by decide)
  have XaX:=zl 24 0 [25,26,28,16,8] (by decide)
  have XaY:=zu 21 0 [23,29,5] (by decide)
  have XaZ:=zu 25 1 [27,17,57] (by decide)
  have Xba:=zu 21 1 [17,5,53] (by decide)
  have Xbb:=zl 20 1 [21,22,16,28,52] (by decide)
  have Xbc:=zu 24 1 [25,26,28] (by decide)
  have Xbd:=zu 21 0 [17,29,53] (by decide)
  have Xbe:=zs 26 (by decide)
  have Xbf:=zl 21 1 [20,17,29,5,53] (by decide)
  have Xbg:=zu 27 1 [26,25,59] (by decide)
  have Xbh:=zu 19 0 [17,23,51] (by decide)
  have Xbi:=zu 23 1 [21,7,55] (by decide)
  have Xbj:=zs 21 (by decide)
  have Xbk:=zu 24 1 [25,28,56] (by decide)
  have Xbl:=zu 21 1 [20,23,5] (by decide)
  have Xbm:=zl 26 0 [27,30,18,10,58] (by decide)
  have Xbn:=zu 23 0 [21,19,55] (by decide)
  have Xbo:=zu 27 1 [25,31,11] (by decide)
  have Xbp:=zl 23 1 [22,21,19,7,55] (by decide)
  have Xbq:=zu 21 0 [20,17,29] (by decide)
  have Xbr:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xbs:=zu 21 0 [20,5,53] (by decide)
  have Xbt:=zc 5 (by decide)
  have Xbu:=zu 23 0 [31,7,55] (by decide)
  have Xbv:=zu 20 1 [21,28,4] (by decide)
  have Xbw:=zu 21 0 [23,29,53] (by decide)
  have Xbx:=zu 25 1 [27,9,57] (by decide)
  have Xby:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xbz:=zl 26 1 [24,30,18,10,58] (by decide)
  have XbA:=zl 20 1 [21,22,16,4,52] (by decide)
  have XbB:=zu 24 1 [25,26,8] (by decide)
  have XbC:=zu 21 0 [17,5,53] (by decide)
  have XbD:=zl 21 1 [23,17,29,5,53] (by decide)
  have XbE:=zu 19 0 [17,3,51] (by decide)
  have XbF:=zu 23 1 [31,7,55] (by decide)
  have XbG:=zu 21 1 [20,23,53] (by decide)
  have XbH:=zu 26 1 [27,24,30] (by decide)
  have XbI:=zu 27 1 [25,31,59] (by decide)
  have XbJ:=zu 25 1 [24,27,17] (by decide)
  have XbK:=zu 15 1 [14,31,47] (by decide)
  have XbL:=zu 35 0 [33,51,3] (by decide)
  have XbN:=zu 39 0 [38,37,35] (by decide)
  have XbO:=zl 53 1 [52,55,49,61,37] (by decide)
  have XbP:=zu 7 0 [6,5,3] (by decide)
  have XbR:=zu 30 0 [31,28,14] (by decide)
  have XbS:=zu 62 1 [60,54,30] (by decide)
  have XbT:=zl 36 1 [37,38,32,52,4] (by decide)
  have XbV:=zu 54 1 [52,62,38] (by decide)
  have XbX:=zu 30 1 [28,26,62] (by decide)
  have XbY:=zl 18 1 [19,16,22,2,50] (by decide)
  have XbZ:=zl 51 1 [50,55,59,35,19] (by decide)
  have Xca:=zu 7 1 [15,23,39] (by decide)
  have Xcc:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xce:=zl 31 1 [30,29,23,15,63] (by decide)
  have Xcf:=zu 55 1 [51,39,23] (by decide)
  have Xcg:=zl 28 1 [29,30,24,20,60] (by decide)
  have Xcj:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xck:=zb 14 5 (by decide)
  have Xcl:=zu 15 1 [7,31,47] (by decide)
  have Xcm:=zl 35 0 [34,33,43,51,3] (by decide)
  have Xcn:=zl 53 1 [55,49,61,37,21] (by decide)
  have Xcp:=zu 30 0 [31,14,62] (by decide)
  have Xcr:=zl 62 1 [63,60,54,46,30] (by decide)
  have Xcs:=zs 51 (by decide)
  have Xct:=zc 2 (by decide)
  have Xcu:=zu 39 1 [38,37,47] (by decide)
  have Xcv:=zl 54 1 [55,52,62,38,22] (by decide)
  have Xcw:=zu 7 1 [6,15,23] (by decide)
  have Xcz:=zu 11 1 [9,3,27] (by decide)
  have XcA:=zl 30 1 [31,28,26,22,62] (by decide)
  have XcB:=zu 19 0 [18,17,3] (by decide)
  have XcC:=zu 5 1 [7,21,37] (by decide)
  have XcE:=zl 7 1 [6,5,15,23,39] (by decide)
  have XcH:=zb 11 3 (by decide)
  have XcI:=zu 6 1 [7,2,14] (by decide)
  have XcJ:=zl 55 1 [54,53,63,39,23] (by decide)
  have XcK:=zu 9 1 [11,1,25] (by decide)
  have XcL:=zl 28 1 [30,24,20,12,60] (by decide)
  have XcP:=zu 54 0 [55,62,38] (by decide)
  have XcQ:=zl 11 0 [10,9,15,3,43] (by decide)
  have XcR:=zu 30 0 [26,14,62] (by decide)
  have XcT:=zu 17 1 [21,25,1] (by decide)
  have XcU:=zl 37 0 [36,39,33,45,53] (by decide)
  have XcV:=zu 51 0 [59,35,19] (by decide)
  have XcW:=zu 39 1 [38,47,7] (by decide)
  have XcX:=zu 55 0 [54,53,51] (by decide)
  have XcY:=zu 7 1 [5,3,23] (by decide)
  have Xda:=zl 47 1 [46,45,43,39,63] (by decide)
  have Xdc:=zs 41 (by decide)
  have Xdd:=zu 28 0 [29,24,60] (by decide)
  have Xde:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xdf:=zu 13 0 [9,5,29] (by decide)
  have Xdh:=zb 13 1 (by decide)
  have Xdi:=zc 4 (by decide)
  have Xdj:=zu 38 1 [36,54,6] (by decide)
  have Xdk:=zu 6 1 [2,14,38] (by decide)
  have Xdm:=zl 9 1 [8,11,13,1,41] (by decide)
  have Xdn:=zs 45 (by decide)
  have Xdo:=zl 14 1 [15,12,6,30,46] (by decide)
  have Xdr:=zl 7 0 [6,3,15,23,39] (by decide)
  have Xds:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xdt:=zl 57 1 [56,59,61,49,41] (by decide)
  have Xdu:=zl 11 0 [9,15,3,27,43] (by decide)
  have Xdv:=zu 30 1 [31,26,14] (by decide)
  have Xdx:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xdy:=zu 39 1 [37,55,7] (by decide)
  have Xdz:=zu 7 1 [5,23,39] (by decide)
  have XdB:=zu 31 1 [30,27,23] (by decide)
  have XdC:=zl 47 1 [46,43,39,63,15] (by decide)
  have XdD:=zl 37 1 [36,39,33,53,5] (by decide)
  have XdF:=zs 6 (by decide)
  have XdG:=zl 41 0 [40,43,45,57,9] (by decide)
  have XdH:=zu 55 1 [54,39,23] (by decide)
  have XdI:=zu 28 1 [30,20,60] (by decide)
  have XdK:=zl 14 0 [15,12,10,30,46] (by decide)
  have XdL:=zu 33 1 [41,49,1] (by decide)
  have XdN:=zb 14 1 (by decide)
  have XdO:=zl 6 1 [7,4,14,22,38] (by decide)
  have XdR:=zl 62 0 [63,60,58,46,30] (by decide)
  have XdT:=zu 35 0 [39,51,3] (by decide)
  have XdV:=zl 53 1 [52,55,49,61,21] (by decide)
  have XdW:=zu 7 0 [6,5,23] (by decide)
  have XdZ:=zu 30 0 [31,28,62] (by decide)
  have Xeb:=zu 54 1 [50,62,38] (by decide)
  have Xec:=zu 7 1 [6,3,15] (by decide)
  have Xef:=zu 11 1 [10,3,27] (by decide)
  have Xeg:=zu 30 1 [28,14,62] (by decide)
  have Xeh:=zl 18 1 [19,16,26,2,50] (by decide)
  have Xei:=zl 51 1 [49,55,59,35,19] (by decide)
  have Xel:=zb 11 0 (by decide)
  have Xem:=zs 53 (by decide)
  have Xen:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xeo:=zl 28 1 [29,30,24,12,60] (by decide)
  have Xeq:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xer:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xes:=zb 17 0 (by decide)
  have Xet:=zl 15 1 [14,13,11,7,31] (by decide)
  have Xeu:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xev:=zu 39 0 [38,35,55] (by decide)
  have Xew:=zs 54 (by decide)
  have Xey:=zu 30 0 [28,26,14] (by decide)
  have XeA:=zl 62 1 [63,58,54,46,30] (by decide)
  have XeB:=zu 51 0 [55,59,35] (by decide)
  have XeC:=zl 54 1 [55,50,62,38,22] (by decide)
  have XeD:=zu 7 1 [6,15,39] (by decide)
  have XeE:=zu 43 0 [42,35,59] (by decide)
  have XeG:=zu 11 1 [15,3,27] (by decide)
  have XeH:=zu 19 0 [18,17,51] (by decide)
  have XeI:=zu 37 1 [39,53,5] (by decide)
  have XeJ:=zl 55 0 [54,51,63,39,23] (by decide)
  have XeM:=zb 11 4 (by decide)
  have XeN:=zl 55 1 [54,51,63,39,23] (by decide)
  have XeO:=zu 29 0 [28,31,13] (by decide)
  have XeQ:=zu 14 1 [12,6,30] (by decide)
  have XeR:=zl 15 1 [14,11,7,31,47] (by decide)
  have XeU:=zu 57 1 [59,49,25] (by decide)
  have XeV:=zl 11 0 [10,9,15,27,43] (by decide)
  have XeX:=zu 17 1 [21,25,49] (by decide)
  have XeY:=zl 37 0 [36,39,33,45,5] (by decide)
  have Xfb:=zl 11 1 [10,9,15,3,43] (by decide)
  have Xfc:=zs 31 (by decide)
  have Xfd:=zl 47 1 [46,45,43,39,15] (by decide)
  have Xff:=zl 5 1 [4,7,13,21,37] (by decide)
  have Xfg:=zu 41 0 [33,57,9] (by decide)
  have Xfh:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xfi:=zu 28 0 [30,24,20] (by decide)
  have Xfk:=zl 59 1 [58,57,63,51,43] (by decide)
  have Xfl:=zl 13 0 [12,15,9,5,45] (by decide)
  have Xfm:=zu 33 1 [37,41,49] (by decide)
  have Xfo:=zb 13 2 (by decide)
  have Xfp:=zu 38 1 [34,54,6] (by decide)
  have Xfq:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xfr:=zs 10 (by decide)
  have Xft:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xfu:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xfx:=zu 54 1 [55,50,62] (by decide)
  have Xfy:=zs 43 (by decide)
  have XfA:=zu 39 1 [47,55,7] (by decide)
  have XfC:=zs 59 (by decide)
  have XfD:=zu 31 1 [30,27,15] (by decide)
  have XfE:=zl 37 1 [36,39,45,53,5] (by decide)
  have XfG:=zu 6 0 [7,14,38] (by decide)
  have XfH:=zu 41 1 [43,33,57] (by decide)
  have XfI:=zu 55 1 [53,51,39] (by decide)
  have XfK:=zl 33 1 [32,35,37,41,49] (by decide)
  have XfL:=zb 14 2 (by decide)
  have XfM:=zu 53 1 [55,49,21] (by decide)
  have XfN:=zl 6 1 [7,2,14,22,38] (by decide)
  have XfR:=zu 15 1 [14,11,47] (by decide)
  have XfT:=zu 15 1 [11,7,47] (by decide)
  have XfU:=zl 35 0 [34,33,39,43,51] (by decide)
  have XfW:=zu 39 0 [38,37,55] (by decide)
  have XfX:=zl 53 1 [52,55,61,37,21] (by decide)
  have Xga:=zu 30 0 [31,26,14] (by decide)
  have Xgb:=zl 62 1 [63,60,58,54,46] (by decide)
  have Xgd:=zu 39 0 [35,55,7] (by decide)
  have Xge:=zl 54 1 [55,52,50,62,22] (by decide)
  have Xgg:=zu 11 1 [9,15,3] (by decide)
  have Xgh:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xgi:=zl 18 1 [16,22,26,2,50] (by decide)
  have Xgj:=zu 37 1 [39,33,53] (by decide)
  have Xgl:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xgn:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xgo:=zb 11 1 (by decide)
  have Xgp:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xgq:=zu 6 1 [7,4,14] (by decide)
  have Xgr:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xgs:=zu 9 1 [8,11,25] (by decide)
  have Xgt:=zl 28 1 [29,30,20,12,60] (by decide)
  have Xgw:=zs 34 (by decide)
  have Xgx:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xgy:=zu 39 0 [38,35,7] (by decide)
  have XgA:=zu 57 1 [56,59,25] (by decide)
  have XgB:=zs 11 (by decide)
  have XgC:=zu 30 0 [28,26,62] (by decide)
  have XgD:=zl 62 1 [60,58,54,46,30] (by decide)
  have XgE:=zu 51 0 [55,59,19] (by decide)
  have XgF:=zl 54 1 [52,50,62,38,22] (by decide)
  have XgG:=zu 43 0 [42,35,11] (by decide)
  have XgH:=zl 30 1 [31,28,22,14,62] (by decide)
  have XgI:=zu 19 0 [18,23,3] (by decide)
  have XgJ:=zl 5 1 [4,7,1,13,21] (by decide)
  have XgL:=zl 7 1 [5,3,15,23,39] (by decide)
  have XgM:=zu 28 0 [29,24,20] (by decide)
  have XgO:=zu 59 1 [57,51,27] (by decide)
  have XgP:=zs 33 (by decide)
  have XgQ:=zb 11 5 (by decide)
  have XgR:=zu 38 1 [39,54,6] (by decide)
  have XgS:=zu 53 0 [55,37,21] (by decide)
  have XgT:=zu 6 1 [7,14,38] (by decide)
  have XgU:=zl 55 1 [53,51,63,39,23] (by decide)
  have XgV:=zu 9 1 [11,25,41] (by decide)
  have XgX:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xha:=zb 17 5 (by decide)
  have Xhb:=zl 15 1 [13,11,7,31,47] (by decide)
  have Xhe:=zu 57 1 [59,41,25] (by decide)
  have Xhf:=zl 11 0 [10,9,3,27,43] (by decide)
  have Xhg:=zu 30 1 [31,28,14] (by decide)
  have Xhi:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xhj:=zu 51 1 [50,55,59] (by decide)
  have Xhk:=zu 39 1 [37,47,55] (by decide)
  have Xhl:=zu 7 1 [5,15,23] (by decide)
  have Xho:=zs 12 (by decide)
  have Xhp:=zu 31 0 [30,29,23] (by decide)
  have Xhq:=zl 47 1 [46,45,43,63,15] (by decide)
  have Xhr:=zb 7 3 (by decide)
  have Xhs:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xhu:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xhv:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xhw:=zu 55 1 [54,51,39] (by decide)
  have Xhx:=zs 9 (by decide)
  have Xhy:=zu 28 1 [30,24,20] (by decide)
  have XhA:=zs 60 (by decide)
  have XhB:=zs 14 (by decide)
  have XhC:=zu 33 1 [37,41,1] (by decide)
  have XhD:=zl 38 1 [39,36,34,46,54] (by decide)
  have XhE:=zu 53 1 [52,55,21] (by decide)
  have XhG:=zs 62 (by decide)
  have XhH:=zl 14 1 [12,10,6,30,46] (by decide)
  have XhJ:=zu 54 1 [55,50,38] (by decide)
  have XhL:=zu 30 1 [31,14,62] (by decide)
  have XhN:=zl 18 1 [19,16,22,26,2] (by decide)
  have XhO:=zl 51 1 [50,49,55,35,19] (by decide)
  have XhP:=zl 37 1 [36,33,45,53,5] (by decide)
  have XhR:=zu 55 1 [53,51,23] (by decide)
  have XhS:=zu 9 0 [11,13,41] (by decide)
  have XhU:=zl 14 0 [15,10,6,30,46] (by decide)
  have XhV:=zl 33 1 [32,35,37,41,1] (by decide)
  have XhW:=zb 14 3 (by decide)
  have XhX:=zu 53 1 [55,37,21] (by decide)
  have XhY:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have XhZ:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xib:=zs 30 (by decide)
  have Xic:=zl 62 0 [63,58,54,46,30] (by decide)
  have Xid:=zu 15 1 [14,7,31] (by decide)
  have Xif:=zu 15 1 [11,31,47] (by decide)
  have Xig:=zl 35 0 [34,33,39,43,3] (by decide)
  have Xii:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xil:=zu 30 0 [31,26,62] (by decide)
  have Xin:=zl 62 1 [63,60,58,46,30] (by decide)
  have Xio:=zs 17 (by decide)
  have Xip:=zu 37 0 [36,33,5] (by decide)
  have Xiq:=zl 54 1 [55,52,50,38,22] (by decide)
  have Xis:=zu 11 1 [9,15,27] (by decide)
  have Xit:=zl 30 1 [31,28,26,22,14] (by decide)
  have Xiu:=zu 19 0 [18,17,23] (by decide)
  have Xiv:=zu 37 1 [39,33,5] (by decide)
  have Xix:=zu 5 1 [7,1,37] (by decide)
  have Xiz:=zs 28 (by decide)
  have XiB:=zl 59 0 [57,63,51,43,27] (by decide)
  have XiE:=zb 11 2 (by decide)
  have XiF:=zl 38 0 [39,36,34,46,6] (by decide)
  have XiG:=zl 41 1 [40,43,45,57,9] (by decide)
  have XiH:=zu 9 1 [8,25,41] (by decide)
  have XiI:=zl 28 1 [29,24,20,12,60] (by decide)
  have XiK:=zu 14 1 [15,10,30] (by decide)
  have XiL:=zu 34 0 [35,38,42] (by decide)
  have XiM:=zl 15 1 [14,13,11,31,47] (by decide)
  have XiN:=zu 57 1 [56,41,25] (by decide)
  have XiO:=zl 11 0 [10,9,15,3,27] (by decide)
  have XiP:=zu 30 0 [28,14,62] (by decide)
  have XiR:=zl 17 0 [16,21,25,1,49] (by decide)
  have XiS:=zu 51 0 [55,35,19] (by decide)
  have XiT:=zu 39 1 [38,47,55] (by decide)
  have XiU:=zu 7 1 [5,3,15] (by decide)
  have XiX:=zl 30 1 [31,26,22,14,62] (by decide)
  have XiY:=zu 47 1 [43,39,15] (by decide)
  have XiZ:=zu 19 0 [18,23,51] (by decide)
  have Xjb:=zl 5 1 [4,7,1,13,37] (by decide)
  have Xjd:=zu 55 1 [54,53,51] (by decide)
  have Xjf:=zu 28 0 [29,24,12] (by decide)
  have Xjh:=zu 13 0 [12,5,29] (by decide)
  have Xji:=zu 33 0 [35,37,41] (by decide)
  have Xjj:=zu 6 1 [4,14,38] (by decide)
  have Xjm:=zu 9 1 [1,25,41] (by decide)
  have Xjn:=zu 29 0 [28,21,13] (by decide)
  have Xjo:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xjp:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xjt:=zu 39 0 [37,35,55] (by decide)
  have Xju:=zu 54 1 [55,52,62] (by decide)
  have Xjw:=zu 57 1 [49,41,25] (by decide)
  have Xjx:=zl 11 0 [10,15,3,27,43] (by decide)
  have Xjy:=zu 30 1 [31,28,62] (by decide)
  have XjA:=zu 51 1 [49,55,59] (by decide)
  have XjB:=zu 39 1 [37,47,7] (by decide)
  have XjC:=zu 7 1 [5,15,39] (by decide)
  have XjF:=zl 31 0 [30,27,23,15,63] (by decide)
  have XjG:=zl 47 1 [46,45,39,63,15] (by decide)
  have XjH:=zl 37 1 [36,39,33,45,5] (by decide)
  have XjJ:=zl 5 1 [7,1,13,21,37] (by decide)
  have XjK:=zl 41 0 [40,43,45,33,9] (by decide)
  have XjL:=zu 55 1 [54,51,23] (by decide)
  have XjM:=zu 9 0 [8,11,13] (by decide)
  have XjN:=zu 28 1 [30,20,12] (by decide)
  have XjP:=zl 14 0 [15,12,10,6,46] (by decide)
  have XjQ:=zb 14 0 (by decide)
  have XjR:=zl 38 1 [39,36,34,46,6] (by decide)
  have XjS:=zu 53 1 [52,37,21] (by decide)
  have XjT:=zl 6 1 [7,4,2,22,38] (by decide)
  have XjW:=zl 62 0 [63,60,58,54,46] (by decide)
  have XjX:=zu 35 0 [34,33,51] (by decide)
  have XjZ:=zu 54 1 [55,62,38] (by decide)
  have Xka:=zu 7 1 [6,5,15] (by decide)
  have Xkb:=zu 43 0 [42,41,35] (by decide)
  have Xkd:=zu 30 1 [28,26,14] (by decide)
  have Xke:=zl 18 1 [19,16,22,26,50] (by decide)
  have Xkf:=zu 7 1 [3,23,39] (by decide)
  have Xkh:=zu 31 1 [27,23,15] (by decide)
  have Xki:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xkk:=zu 55 1 [53,39,23] (by decide)
  have Xkl:=zl 28 1 [29,30,24,20,12] (by decide)
  have Xko:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xkp:=zb 14 4 (by decide)
  have Xkq:=zs 39 (by decide)
  have Xkr:=zu 53 1 [49,37,21] (by decide)
  have Xks:=zs 7 (by decide)
  have Xku:=zs 57 (by decide)
  have Xkv:=zl 62 0 [60,58,54,46,30] (by decide)
  have Xkw:=zu 15 1 [14,7,47] (by decide)
  have Xky:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xkz:=zu 57 0 [56,59,61] (by decide)
  have XkE:=zu 39 0 [35,47,55] (by decide)
  have XkF:=zu 7 1 [6,5,23] (by decide)
  have XkG:=zu 26 1 [27,24,18] (by decide)
  have XkI:=zu 11 1 [10,15,27] (by decide)
  have XkJ:=zl 47 0 [46,45,43,39,63] (by decide)
  have XkL:=zu 37 1 [36,33,5] (by decide)
  have XkM:=zl 39 1 [38,37,47,55,7] (by decide)
  have XkN:=zu 55 0 [53,39,23] (by decide)
  have XkP:=zb 9 4 (by decide)
  have XkR:=zl 20 0 [21,22,16,28,52] (by decide)
  have XkS:=zs 38 (by decide)
  have XkT:=zl 52 1 [53,54,60,36,20] (by decide)
  have XkU:=zl 6 0 [7,4,2,14,22] (by decide)
  have XkV:=zu 41 1 [33,57,9] (by decide)
  have XkW:=zl 9 0 [8,11,13,1,25] (by decide)
  have XkX:=zu 14 1 [15,12,6] (by decide)
  have XkZ:=zl 49 1 [51,53,57,33,17] (by decide)
  have Xla:=zl 3 1 [2,7,11,19,35] (by decide)
  have Xlb:=zu 39 0 [38,35,47] (by decide)
  have Xlc:=zu 7 0 [6,3,39] (by decide)
  have Xld:=zu 25 1 [24,9,57] (by decide)
  have Xlf:=zu 57 0 [61,49,41] (by decide)
  have Xlg:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xlh:=zu 37 0 [39,33,53] (by decide)
  have Xli:=zu 21 1 [23,17,53] (by decide)
  have Xlj:=zu 26 1 [27,18,58] (by decide)
  have Xlk:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xll:=zb 5 3 (by decide)
  have Xln:=zu 37 1 [39,45,5] (by decide)
  have Xlp:=zl 23 0 [22,21,19,31,7] (by decide)
  have Xlq:=zl 55 0 [54,53,63,39,23] (by decide)
  have Xlr:=zu 28 0 [29,30,24] (by decide)
  have Xlt:=zu 59 1 [58,57,27] (by decide)
  have Xlw:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xlx:=zu 53 0 [55,61,37] (by decide)
  have Xly:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xlz:=zl 41 1 [40,43,33,57,9] (by decide)
  have XlA:=zl 60 1 [61,62,56,52,28] (by decide)
  have XlB:=zu 14 1 [15,6,30] (by decide)
  have XlC:=zu 34 0 [35,42,50] (by decide)
  have XlE:=zb 17 3 (by decide)
  have XlG:=zl 15 1 [14,13,7,31,47] (by decide)
  have XlH:=zu 39 0 [38,47,7] (by decide)
  have XlI:=zu 7 0 [5,23,39] (by decide)
  have XlK:=zu 57 1 [59,49,41] (by decide)
  have XlN:=zu 11 1 [3,27,43] (by decide)
  have XlO:=zl 30 1 [28,26,22,14,62] (by decide)
  have XlP:=zb 7 0 (by decide)
  have XlQ:=zu 37 1 [33,53,5] (by decide)
  have XlR:=zl 5 1 [4,7,1,21,37] (by decide)
  have XlS:=zu 55 1 [54,53,39] (by decide)
  have XlU:=zu 59 1 [51,43,27] (by decide)
  have XlV:=zu 33 0 [35,41,49] (by decide)
  have XlW:=zl 53 0 [52,55,49,37,21] (by decide)
  have XlX:=zu 24 1 [25,26,56] (by decide)
  have XlZ:=zu 29 0 [28,21,61] (by decide)
  have Xma:=zu 61 0 [53,45,29] (by decide)
  have Xmd:=zb 18 1 (by decide)
  have Xmh:=zu 39 0 [37,35,7] (by decide)
  have Xmi:=zu 54 1 [55,52,38] (by decide)
  have Xmj:=zl 18 0 [19,16,22,26,50] (by decide)
  have Xmk:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xml:=zu 55 0 [54,51,23] (by decide)
  have Xmm:=zu 27 1 [26,31,59] (by decide)
  have Xmn:=zl 58 1 [59,56,62,50,26] (by decide)
  have Xmp:=zb 7 5 (by decide)
  have Xmq:=zu 9 0 [8,11,41] (by decide)
  have Xms:=zu 3 0 [7,19,35] (by decide)
  have Xmt:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xmu:=zu 53 1 [55,49,37] (by decide)
  have Xmv:=zu 24 1 [26,28,56] (by decide)
  have Xmx:=zu 29 0 [21,13,61] (by decide)
  have Xmz:=zu 15 1 [14,11,31] (by decide)
  have XmA:=zu 35 0 [34,33,3] (by decide)
  have XmB:=zb 20 0 (by decide)
  have XmC:=zu 15 1 [11,7,31] (by decide)
  have XmD:=zl 3 1 [2,1,7,11,35] (by decide)
  have XmE:=zu 39 0 [38,37,47] (by decide)
  have XmF:=zu 25 1 [24,27,57] (by decide)
  have XmG:=zu 57 0 [56,61,41] (by decide)
  have XmI:=zu 62 1 [58,54,30] (by decide)
  have XmK:=zs 37 (by decide)
  have XmM:=zu 39 0 [35,47,7] (by decide)
  have XmN:=zl 47 0 [46,45,43,39,15] (by decide)
  have XmP:=zu 37 1 [39,33,45] (by decide)
  have XmQ:=zl 39 1 [38,35,47,55,7] (by decide)
  have XmR:=zu 55 0 [51,39,23] (by decide)
  have XmS:=zl 7 1 [6,5,3,15,23] (by decide)
  have XmT:=zl 59 0 [58,57,51,43,27] (by decide)
  have XmX:=zl 20 0 [21,22,16,4,52] (by decide)
  have XmY:=zu 38 0 [39,54,6] (by decide)
  have XmZ:=zl 6 0 [7,4,2,22,38] (by decide)
  have Xna:=zs 24 (by decide)
  have Xnb:=zl 55 1 [54,53,51,63,39] (by decide)
  have Xnc:=zl 9 0 [8,13,1,25,41] (by decide)
  have Xne:=zu 14 1 [15,12,30] (by decide)
  have Xnf:=zs 50 (by decide)
  have Xng:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xnh:=zu 21 0 [23,17,5] (by decide)
  have Xni:=zu 7 0 [6,23,39] (by decide)
  have Xnj:=zu 57 1 [56,59,41] (by decide)
  have Xnk:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xnl:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xnm:=zu 37 0 [39,33,5] (by decide)
  have Xnn:=zs 5 (by decide)
  have Xno:=zu 21 1 [23,5,53] (by decide)
  have Xnp:=zu 39 1 [38,37,55] (by decide)
  have Xnq:=zu 26 1 [24,30,18] (by decide)
  have Xnr:=zl 30 1 [31,28,26,14,62] (by decide)
  have Xns:=zu 47 1 [45,43,15] (by decide)
  have Xnt:=zb 5 4 (by decide)
  have Xnw:=zu 5 1 [1,21,37] (by decide)
  have Xnx:=zl 23 0 [22,21,19,31,55] (by decide)
  have Xnz:=zl 7 1 [6,3,15,23,39] (by decide)
  have XnA:=zu 28 0 [29,30,20] (by decide)
  have XnB:=zu 59 1 [58,51,27] (by decide)
  have XnC:=zl 12 1 [13,14,8,4,28] (by decide)
  have XnF:=zl 38 0 [39,34,46,54,6] (by decide)
  have XnG:=zu 53 0 [55,61,21] (by decide)
  have XnH:=zu 6 1 [7,2,38] (by decide)
  have XnI:=zl 41 1 [40,45,33,57,9] (by decide)
  have XnJ:=zu 9 1 [11,1,41] (by decide)
  have XnK:=zu 61 0 [60,57,29] (by decide)
  have XnL:=zu 34 0 [35,42,2] (by decide)
  have XnN:=zb 17 4 (by decide)
  have XnP:=zu 39 0 [38,55,7] (by decide)
  have XnQ:=zl 54 0 [55,52,50,62,22] (by decide)
  have XnR:=zu 7 0 [3,23,39] (by decide)
  have XnS:=zu 30 1 [31,28,26] (by decide)
  have XnT:=zb 0 2 (by decide)
  have XnU:=zl 51 0 [50,49,55,59,19] (by decide)
  have XnV:=zu 5 0 [13,21,37] (by decide)
  have XnW:=zu 39 1 [38,55,7] (by decide)
  have XnX:=zu 55 0 [54,53,39] (by decide)
  have XnY:=zu 7 1 [5,3,39] (by decide)
  have XnZ:=zb 7 2 (by decide)
  have Xoa:=zu 37 1 [45,53,5] (by decide)
  have Xob:=zu 55 1 [54,53,23] (by decide)
  have Xoc:=zu 53 1 [52,55,37] (by decide)
  have Xof:=zu 29 0 [28,13,61] (by decide)
  have Xog:=zl 61 0 [60,63,57,53,45] (by decide)
  have Xoi:=zb 18 2 (by decide)
  have Xol:=zu 39 0 [37,47,55] (by decide)
  have Xom:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xon:=zl 26 0 [27,24,18,10,58] (by decide)
  have Xoo:=zs 58 (by decide)
  have Xop:=zu 11 1 [10,9,15] (by decide)
  have Xoq:=zu 30 1 [31,26,62] (by decide)
  have Xor:=zb 0 4 (by decide)
  have Xot:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xou:=zu 37 1 [36,39,33] (by decide)
  have Xov:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xow:=zu 23 0 [21,19,7] (by decide)
  have Xox:=zu 55 0 [54,39,23] (by decide)
  have Xoy:=zu 7 1 [3,15,23] (by decide)
  have XoB:=zb 9 0 (by decide)
  have XoC:=zl 19 0 [17,23,27,3,51] (by decide)
  have XoD:=zl 23 1 [22,21,19,31,55] (by decide)
  have XoE:=zu 9 0 [11,13,1] (by decide)
  have XoF:=zu 28 1 [24,20,12] (by decide)
  have XoH:=zl 14 0 [15,12,6,30,46] (by decide)
  have XoJ:=zu 3 0 [11,19,35] (by decide)
  have XoK:=zl 38 1 [39,34,46,54,6] (by decide)
  have XoL:=zu 24 1 [28,8,56] (by decide)
  have XoN:=zl 29 0 [28,31,25,21,13] (by decide)
  have XoO:=zl 62 0 [63,60,54,46,30] (by decide)
  have XoP:=zu 35 0 [34,51,3] (by decide)
  have XoQ:=zb 20 1 (by decide)
  have XoR:=zl 3 1 [2,1,7,19,35] (by decide)
  have XoS:=zu 7 0 [6,5,39] (by decide)
  have XoT:=zu 25 1 [24,17,9] (by decide)
  have XoU:=zu 57 0 [59,61,49] (by decide)
  have XoW:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have XoY:=zu 37 0 [36,33,53] (by decide)
  have Xpa:=zu 7 1 [6,3,23] (by decide)
  have Xpb:=zu 43 0 [42,47,35] (by decide)
  have Xpc:=zu 30 1 [26,14,62] (by decide)
  have Xpd:=zb 5 0 (by decide)
  have Xpf:=zs 52 (by decide)
  have Xpg:=zu 5 1 [7,1,21] (by decide)
  have Xph:=zl 39 1 [37,35,47,55,7] (by decide)
  have Xpi:=zl 55 0 [54,53,51,63,39] (by decide)
  have Xpj:=zl 7 1 [6,5,3,15,39] (by decide)
  have Xpm:=zl 20 0 [21,16,28,4,52] (by decide)
  have Xpn:=zu 53 0 [52,55,61] (by decide)
  have Xpo:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xpp:=zu 14 1 [15,10,6] (by decide)
  have Xpq:=zs 49 (by decide)
  have Xpr:=zb 17 1 (by decide)
  have Xpt:=zl 15 1 [14,13,11,7,47] (by decide)
  have Xpv:=zu 54 0 [55,52,62] (by decide)
  have Xpw:=zu 7 0 [5,3,23] (by decide)
  have Xpx:=zl 45 1 [47,41,37,61,13] (by decide)
  have Xpy:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xpz:=zu 37 0 [39,53,5] (by decide)
  have XpA:=zu 5 0 [7,13,21] (by decide)
  have XpB:=zu 39 1 [38,37,7] (by decide)
  have XpC:=zu 7 1 [6,23,39] (by decide)
  have XpD:=zu 26 1 [30,18,58] (by decide)
  have XpF:=zu 11 1 [15,3,43] (by decide)
  have XpG:=zu 47 1 [45,39,15] (by decide)
  have XpH:=zb 6 0 (by decide)
  have XpJ:=zu 37 1 [33,45,53] (by decide)
  have XpL:=zl 23 0 [22,21,19,7,55] (by decide)
  have XpM:=zl 55 0 [53,51,63,39,23] (by decide)
  have XpN:=zu 13 0 [12,9,29] (by decide)
  have XpR:=zu 29 0 [28,31,61] (by decide)
  have XpS:=zu 61 0 [57,53,29] (by decide)
  have XpU:=zu 39 0 [37,35,47] (by decide)
  have XpV:=zl 54 0 [55,52,50,38,22] (by decide)
  have XpW:=zl 7 0 [6,5,3,15,39] (by decide)
  have XpY:=zl 37 0 [36,39,33,53,5] (by decide)
  have XpZ:=zu 55 0 [54,53,23] (by decide)
  have Xqb:=zb 13 5 (by decide)
  have Xqc:=zu 3 0 [7,11,19] (by decide)
  have Xqd:=zl 6 1 [7,4,2,14,38] (by decide)
  have Xqg:=zu 29 0 [31,21,61] (by decide)
  have Xqi:=zu 35 0 [34,33,39] (by decide)
  have Xqj:=zb 18 4 (by decide)
  have Xqo:=zu 39 0 [37,47,7] (by decide)
  have Xqp:=zu 7 1 [6,5,3] (by decide)
  have Xqr:=zu 11 1 [10,9,3] (by decide)
  have Xqt:=zu 37 1 [36,39,5] (by decide)
  have Xqu:=zl 39 1 [38,37,35,47,55] (by decide)
  have Xqv:=zu 55 0 [53,51,39] (by decide)
  have Xqw:=zu 7 1 [3,15,39] (by decide)
  have Xqx:=zl 43 1 [41,47,35,59,11] (by decide)
  have Xqy:=zl 59 0 [58,57,63,51,43] (by decide)
  have XqA:=zu 31 1 [30,23,15] (by decide)
  have XqC:=zb 9 2 (by decide)
  have XqE:=zs 20 (by decide)
  have XqF:=zu 6 0 [4,14,38] (by decide)
  have XqG:=zu 41 1 [43,33,9] (by decide)
  have XqH:=zu 28 1 [24,20,60] (by decide)
  have XqK:=zu 3 1 [2,7,11] (by decide)
  have XqL:=zl 38 1 [36,34,46,54,6] (by decide)
  have XqM:=zl 6 1 [4,2,14,22,38] (by decide)
  have XqO:=zu 35 0 [33,39,51] (by decide)
  have XqP:=zb 20 2 (by decide)
  have XqQ:=zl 3 1 [2,1,11,19,35] (by decide)
  have XqR:=zu 39 0 [38,37,7] (by decide)
  have XqS:=zu 7 0 [6,3,23] (by decide)
  have XqT:=zu 25 1 [24,17,57] (by decide)
  have XqU:=zu 57 0 [59,61,41] (by decide)
  have XqV:=zl 50 1 [51,54,58,34,18] (by decide)
  have XqX:=zu 21 1 [23,17,5] (by decide)
  have XqY:=zu 39 0 [47,55,7] (by decide)
  have XqZ:=zu 7 1 [6,3,39] (by decide)
  have Xra:=zu 26 1 [27,18,10] (by decide)
  have Xrc:=zl 47 0 [46,45,39,63,15] (by decide)
  have Xrd:=zb 5 2 (by decide)
  have Xrf:=zl 55 0 [54,53,51,63,23] (by decide)
  have Xrg:=zl 7 1 [6,5,3,23,39] (by decide)
  have Xrj:=zu 53 0 [55,49,61] (by decide)
  have Xrk:=zu 6 1 [7,4,38] (by decide)
  have Xrl:=zl 24 0 [25,26,28,16,56] (by decide)
  have Xrm:=zl 55 1 [54,53,51,39,23] (by decide)
  have Xrp:=zb 17 2 (by decide)
  have Xrr:=zs 36 (by decide)
  have Xrt:=zu 39 0 [38,47,55] (by decide)
  have Xru:=zu 54 0 [55,50,62] (by decide)
  have Xrv:=zu 7 0 [5,3,39] (by decide)
  have Xrx:=zb 0 0 (by decide)
  have Xry:=zu 37 0 [33,53,5] (by decide)
  have Xrz:=zu 5 0 [7,13,37] (by decide)
  have XrA:=zs 55 (by decide)
  have XrB:=zu 11 1 [15,27,43] (by decide)
  have XrC:=zb 6 4 (by decide)
  have XrD:=zl 1 1 [3,5,9,17,33] (by decide)
  have XrE:=zu 37 1 [33,45,5] (by decide)
  have XrF:=zl 23 0 [21,19,31,7,55] (by decide)
  have XrG:=zu 59 1 [57,43,27] (by decide)
  have XrI:=zb 13 0 (by decide)
  have XrJ:=zl 2 1 [3,6,10,18,34] (by decide)
  have XrK:=zu 38 1 [36,34,6] (by decide)
  have XrL:=zu 53 0 [61,37,21] (by decide)
  have XrM:=zu 61 0 [57,45,29] (by decide)
  have XrO:=zb 18 0 (by decide)
  have XrS:=zl 7 0 [6,5,15,23,39] (by decide)
  have XrT:=zu 26 0 [24,30,18] (by decide)
  have XrU:=zb 0 3 (by decide)
  have XrV:=zl 18 0 [19,16,22,26,2] (by decide)
  have XrW:=zl 37 0 [36,39,45,53,5] (by decide)
  have XrX:=zu 55 0 [54,51,39] (by decide)
  have XrY:=zu 27 1 [26,31,11] (by decide)
  have Xsa:=zb 7 4 (by decide)
  have Xsc:=zu 33 1 [37,49,1] (by decide)
  have Xse:=zu 3 0 [7,11,35] (by decide)
  have Xsf:=zu 21 0 [20,23,17] (by decide)
  have Xsg:=zu 24 1 [26,28,8] (by decide)
  have Xsi:=zu 29 0 [31,13,61] (by decide)
  have Xsk:=zu 15 1 [14,11,7] (by decide)
  have Xsm:=zb 19 2 (by decide)
  have Xsp:=zu 39 0 [37,55,7] (by decide)
  have Xsq:=zu 11 1 [10,15,3] (by decide)
  have Xsr:=zs 47 (by decide)
  have Xst:=zu 37 1 [36,33,53] (by decide)
  have Xsu:=zl 51 1 [50,49,59,35,19] (by decide)
  have Xsv:=zu 23 0 [21,31,55] (by decide)
  have Xsw:=zl 39 1 [38,37,35,47,7] (by decide)
  have Xsx:=zu 55 0 [53,51,23] (by decide)
  have Xsz:=zl 59 0 [58,57,63,51,27] (by decide)
  have XsB:=zb 9 3 (by decide)
  have XsD:=zl 20 0 [21,22,16,28,4] (by decide)
  have XsE:=zu 6 0 [2,14,38] (by decide)
  have XsF:=zl 23 1 [22,21,31,7,55] (by decide)
  have XsG:=zu 41 1 [45,33,9] (by decide)
  have XsH:=zu 9 0 [11,1,41] (by decide)
  have XsI:=zu 14 1 [15,12,10] (by decide)
  have XsK:=zu 3 1 [1,7,11] (by decide)
  have XsL:=zu 21 0 [20,17,5] (by decide)
  have XsN:=zu 30 0 [31,28,26] (by decide)
  have XsP:=zu 35 0 [33,39,3] (by decide)
  have XsQ:=zb 20 3 (by decide)
  have XsS:=zb 48 0 (by decide)
  have XsT:=zp false [23,53,57] [] 0 0 (by decide)
  have XsU:=zp false [3,17,63] [] 0 0 (by decide)
  have XsV:=zp false [15,17,51] [] 0 0 (by decide)
  have XsX:=zp false [15,20,53] [] 0 0 (by decide)
  have XsY:=zp true [22,41,62] [] 0 0 (by decide)
  have XsZ:=zp false [3,5,15] [] 0 0 (by decide)
  have Xta:=zu 5 1 [4,7,37] (by decide)
  have Xtb:=zp false [3,57,63] [] 0 0 (by decide)
  have Xtc:=zp true [14,22,62] [] 0 0 (by decide)
  have Xtd:=zp false [18,63] [46] 0 1 (by decide)
  have Xte:=zp false [3,15,20] [] 0 0 (by decide)
  have Xtf:=zp false [5,15,63] [] 0 0 (by decide)
  have Xtg:=zp false [9,20,63] [] 0 0 (by decide)
  have Xth:=zp true [7,22,37] [] 0 0 (by decide)
  have Xti:=zp false [15,51,63] [] 0 0 (by decide)
  have Xtk:=zp false [17,23,53] [] 0 0 (by decide)
  have Xtl:=zp true [22,26,62] [] 0 0 (by decide)
  have Xtm:=zp true [31,37,55] [] 0 0 (by decide)
  have Xtn:=zp false [5,23,53] [] 0 0 (by decide)
  have Xto:=zp true [7,11,22] [] 0 0 (by decide)
  have Xtq:=zb 31 0 (by decide)
  have Xtr:=zp true [22,37,41] [] 0 0 (by decide)
  have Xts:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xtt:=zp false [5,53,57] [] 0 0 (by decide)
  have Xtu:=zb 38 0 (by decide)
  have Xtv:=zp true [11,22,31] [] 0 0 (by decide)
  have Xtw:=zb 62 1 (by decide)
  have Xtx:=zp false [3,17] [40] 1 0 (by decide)
  have Xty:=zp false [15,33,39] [] 0 0 (by decide)
  have Xtz:=zb 44 0 (by decide)
  have XtA:=zp true [14,55,59] [] 0 0 (by decide)
  have XtB:=zp false [15,30] [46] 0 1 (by decide)
  have XtC:=zp true [7,22,55] [] 0 0 (by decide)
  have XtD:=zp false [15,57,63] [] 0 0 (by decide)
  have XtE:=zp true [22,28,41] [] 0 0 (by decide)
  have XtG:=zu 5 0 [7,21,37] (by decide)
  have XtH:=zc 8 (by decide)
  have XtI:=zp false [39,53,54] [] 0 0 (by decide)
  have XtJ:=zp true [14,22,28] [] 0 0 (by decide)
  have XtK:=zs 2 (by decide)
  have XtL:=zp true [11,22,55] [] 0 0 (by decide)
  have XtM:=zp false [3,9,15] [] 0 0 (by decide)
  have XtN:=zp false [5,9,63] [] 0 0 (by decide)
  have XtO:=zp true [14,31,37] [] 0 0 (by decide)
  have XtP:=zp false [15,33,63] [] 0 0 (by decide)
  have XtQ:=zs 3 (by decide)
  have XtR:=zp false [3,15,63] [] 0 0 (by decide)
  have XtS:=zp false [3,63] [46] 0 1 (by decide)
  have XtT:=zp false [15,51] [46] 0 1 (by decide)
  have XtU:=zp false [17,18,51] [] 0 0 (by decide)
  have XtV:=zp true [22,28,62] [] 0 0 (by decide)
  have XtW:=zp false [3,23,51] [] 0 0 (by decide)
  have XtX:=zp false [5,33,63] [] 0 0 (by decide)
  have XtY:=zp true [7,11,59] [] 0 0 (by decide)
  have XtZ:=zp false [17,51] [40] 1 0 (by decide)
  have Xua:=zp false [15,20,23] [] 0 0 (by decide)
  have Xuc:=zp true [22,38,62] [] 0 0 (by decide)
  have Xud:=zl 5 0 [4,7,13,21,37] (by decide)
  have Xue:=zp true [14,22,41] [] 0 0 (by decide)
  have Xug:=zb 41 3 (by decide)
  have Xuh:=zp false [20,51,54] [] 0 0 (by decide)
  have Xui:=zp false [5,15,23] [] 0 0 (by decide)
  have Xuj:=zp false [9,15,23] [] 0 0 (by decide)
  have Xuk:=zp false [23,51,53] [] 0 0 (by decide)
  have Xul:=zp false [15,17,23] [] 0 0 (by decide)
  have Xum:=zp true [22,26,28] [] 0 0 (by decide)
  have Xuo:=zp true [22,26,47] [] 0 0 (by decide)
  have Xup:=zp false [23,53,63] [] 0 0 (by decide)
  have Xuq:=zp true [31,37,38] [] 0 0 (by decide)
  have Xur:=zp false [5,23,33] [] 0 0 (by decide)
  have Xus:=zp false [15,63] [46] 0 1 (by decide)
  have Xut:=zp false [15,17,53] [] 0 0 (by decide)
  have Xuv:=zp false [17,53,63] [] 0 0 (by decide)
  have Xuw:=zp false [15,20,63] [] 0 0 (by decide)
  have Xux:=zb 37 1 (by decide)
  have Xuy:=zp false [20,23,53] [] 0 0 (by decide)
  have Xuz:=zu 5 1 [4,21,37] (by decide)
  have XuA:=zp false [3,15] [40] 0 0 (by decide)
  have XuB:=zb 42 2 (by decide)
  have XuC:=zp false [3,15,23] [] 0 0 (by decide)
  have XuD:=zp false [3,51] [40] 1 0 (by decide)
  have XuE:=zp false [5,17,20] [] 0 0 (by decide)
  have XuF:=zp true [7,22,38] [] 0 0 (by decide)
  have XuG:=zp false [15,53,54] [] 0 0 (by decide)
  have XuH:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XuI:=zp false [17,23,63] [] 0 0 (by decide)
  have XuJ:=zp true [22,28,31] [] 0 0 (by decide)
  have XuK:=zp false [5,23,57] [] 0 0 (by decide)
  have XuL:=zp true [7,11,28] [] 0 0 (by decide)
  have XuN:=zb 31 2 (by decide)
  have XuO:=zp false [18,23,51] [] 0 0 (by decide)
  have XuP:=zp true [11,14,31] [] 0 0 (by decide)
  have XuQ:=zp false [51,63] [46] 0 1 (by decide)
  have XuR:=zb 59 0 (by decide)
  have XuS:=zp false [39,51,53] [] 0 0 (by decide)
  have XuT:=zp false [5,53,63] [] 0 0 (by decide)
  have XuU:=zp false [3,6,15] [] 0 0 (by decide)
  have XuV:=zb 62 2 (by decide)
  have XuW:=zp false [3,17] [46] 0 1 (by decide)
  have XuX:=zb 44 1 (by decide)
  have XuZ:=zp true [22,28,47] [] 0 0 (by decide)
  have Xvb:=zp false [3,20,51] [] 0 0 (by decide)
  have Xvc:=zp true [7,11,41] [] 0 0 (by decide)
  have Xvd:=zp false [17,30] [46] 0 1 (by decide)
  have Xvf:=zb 59 3 (by decide)
  have Xvg:=zp true [14,22,31] [] 0 0 (by decide)
  have Xvi:=zb 41 0 (by decide)
  have Xvj:=zp false [3,9,17] [] 0 0 (by decide)
  have Xvk:=zp false [3,23] [40] 1 0 (by decide)
  have Xvl:=zp false [5,15,17] [] 0 0 (by decide)
  have Xvm:=zp true [14,31,38] [] 0 0 (by decide)
  have Xvn:=zu 3 0 [1,19,35] (by decide)
  have Xvo:=zb 47 0 (by decide)
  have Xvp:=zp false [3,17,18] [] 0 0 (by decide)
  have Xvr:=zb 26 0 (by decide)
  have Xvs:=zp false [17,51,53] [] 0 0 (by decide)
  have Xvt:=zp false [30,54,63] [] 0 0 (by decide)
  have Xvu:=zp false [3,23,53] [] 0 0 (by decide)
  have Xvv:=zp false [6,15] [46] 0 1 (by decide)
  have Xvw:=zp false [17,51] [46] 0 1 (by decide)
  have Xvx:=zb 35 3 (by decide)
  have Xvy:=zp true [22,41,47] [] 0 0 (by decide)
  have Xvz:=zp false [54,63] [46] 0 1 (by decide)
  have XvA:=zl 5 0 [4,1,13,21,37] (by decide)
  have XvC:=zp false [3,9,63] [] 0 0 (by decide)
  have XvD:=zp false [3,30] [46] 0 1 (by decide)
  have XvE:=zp false [5,15,39] [] 0 0 (by decide)
  have XvF:=zp false [15,17] [46] 0 1 (by decide)
  have XvG:=zp true [7,22,26] [] 0 0 (by decide)
  have XvH:=zb 47 4 (by decide)
  have XvI:=zp false [3,17,51] [] 0 0 (by decide)
  have XvJ:=zp true [22,26,31] [] 0 0 (by decide)
  have XvK:=zp false [30,63] [46] 0 1 (by decide)
  have XvM:=zp true [7,38,62] [] 0 0 (by decide)
  have XvN:=zp true [22,26,55] [] 0 0 (by decide)
  have XvO:=zp false [23,54,63] [] 0 0 (by decide)
  have XvP:=zp false [3,18,23] [] 0 0 (by decide)
  have XvQ:=zc 9 (by decide)
  have XvR:=zp false [17,63] [46] 0 1 (by decide)
  have XvS:=zp false [20,23,63] [] 0 0 (by decide)
  have XvT:=zp true [11,22,26] [] 0 0 (by decide)
  have XvU:=zp true [22,47,59] [] 0 0 (by decide)
  have XvV:=zb 62 0 (by decide)
  have XvW:=zp false [3,15,24] [] 0 0 (by decide)
  have XvX:=zp false [3,51] [46] 0 1 (by decide)
  have XvY:=zp false [9,23,53] [] 0 0 (by decide)
  have XvZ:=zp true [7,22,41] [] 0 0 (by decide)
  have Xwa:=zp false [15,53,63] [] 0 0 (by decide)
  have Xwb:=zp true [22,28,37] [] 0 0 (by decide)
  have Xwc:=zs 4 (by decide)
  have Xwd:=zp false [3,18,63] [] 0 0 (by decide)
  have Xwe:=zp false [5,23,63] [] 0 0 (by decide)
  have Xwf:=zp false [17,23] [46] 0 1 (by decide)
  have Xwh:=zp false [18,23,63] [] 0 0 (by decide)
  have Xwi:=zp true [22,37,55] [] 0 0 (by decide)
  have Xwj:=zb 59 1 (by decide)
  have Xwk:=zp false [3,33,63] [] 0 0 (by decide)
  have Xwl:=zb 38 2 (by decide)
  have Xwm:=zp true [22,59,62] [] 0 0 (by decide)
  have Xwn:=zb 62 3 (by decide)
  have Xwo:=zp false [5,9,23] [] 0 0 (by decide)
  have Xwp:=zp false [6,39,63] [] 0 0 (by decide)
  have Xwq:=zb 44 2 (by decide)
  have Xwr:=zp false [23,33,53] [] 0 0 (by decide)
  have Xws:=zp true [11,31,37] [] 0 0 (by decide)
  have Xwt:=zp false [5,17,53] [] 0 0 (by decide)
  have Xwu:=zp true [7,22,62] [] 0 0 (by decide)
  have Xwv:=zp false [17,18,23] [] 0 0 (by decide)
  have Xwx:=zb 24 3 (by decide)
  have Xwz:=zp true [31,41,55] [] 0 0 (by decide)
  have XwA:=zp true [22,38,55] [] 0 0 (by decide)
  have XwB:=zl 5 0 [4,7,1,13,21] (by decide)
  have XwC:=zb 59 4 (by decide)
  have XwD:=zp false [3,51,53] [] 0 0 (by decide)
  have XwE:=zp true [7,14,22] [] 0 0 (by decide)
  have XwF:=zp false [18,51] [46] 0 1 (by decide)
  have XwG:=zp false [15,23,63] [] 0 0 (by decide)
  have XwI:=zb 41 1 (by decide)
  have XwJ:=zp false [3,9,18] [] 0 0 (by decide)
  have XwK:=zp false [3,23] [46] 0 1 (by decide)
  have XwL:=zp false [5,15,18] [] 0 0 (by decide)
  have XwM:=zp true [14,31,41] [] 0 0 (by decide)
  have XwN:=zp false [9,15,17] [] 0 0 (by decide)
  have XwO:=zb 47 1 (by decide)
  have XwP:=zp false [5,20,23] [] 0 0 (by decide)
  have XwQ:=zb 26 2 (by decide)
  have XwR:=zp false [17,51,54] [] 0 0 (by decide)
  have XwT:=zb 55 0 (by decide)
  have XwU:=zp false [15,20,33] [] 0 0 (by decide)
  have XwV:=zp false [57,63] [46] 0 1 (by decide)
  have XwW:=zl 5 0 [7,1,13,21,37] (by decide)
  have XwX:=zp true [14,22,55] [] 0 0 (by decide)
  have XwY:=zp false [20,53,63] [] 0 0 (by decide)
  have XwZ:=zp false [3,15,17] [] 0 0 (by decide)
  have Xxa:=zp false [5,15,51] [] 0 0 (by decide)
  have Xxb:=zp false [15,18] [46] 0 1 (by decide)
  have Xxc:=zp true [7,22,28] [] 0 0 (by decide)
  have Xxd:=zp false [23,51,63] [] 0 0 (by decide)
  have Xxe:=zp false [3,17,53] [] 0 0 (by decide)
  have Xxf:=zp false [5,20,53] [] 0 0 (by decide)
  have Xxg:=zp true [22,26,37] [] 0 0 (by decide)
  have Xxh:=zp false [17,20,53] [] 0 0 (by decide)
  have Xxj:=zp false [17,23,51] [] 0 0 (by decide)
  have Xxk:=zp true [22,26,59] [] 0 0 (by decide)
  have Xxl:=zb 48 5 (by decide)
  have Xxm:=zp false [23,57,63] [] 0 0 (by decide)
  have Xxn:=zp false [3,18,51] [] 0 0 (by decide)
  have Xxo:=zp false [17,18] [46] 0 1 (by decide)
  have Xxp:=zp false [15,17,63] [] 0 0 (by decide)
  have Xxq:=zs 1 (by decide)
  have Xxr:=zp true [22,31,62] [] 0 0 (by decide)
  have Xxs:=zp false [18,23] [46] 0 1 (by decide)
  have Xxt:=zb 37 3 (by decide)
  have Xxu:=zp true [11,22,28] [] 0 0 (by decide)
  have Xxv:=zc 6 (by decide)
  have Xxw:=zp false [3,15] [46] 0 0 (by decide)
  have Xxx:=zp false [6,23,63] [] 0 0 (by decide)
  have Xxy:=zp false [15,30,63] [] 0 0 (by decide)
  have Xxz:=zp false [3,15,33] [] 0 0 (by decide)
  have XxA:=zp false [9,23,63] [] 0 0 (by decide)
  have XxB:=zb 24 0 (by decide)
  have XxE:=zb 31 4 (by decide)
  have XxF:=zb 59 2 (by decide)
  have XxG:=zp true [14,22,26] [] 0 0 (by decide)
  have XxH:=zp false [5,57,63] [] 0 0 (by decide)
  have XxI:=zp false [15,23,53] [] 0 0 (by decide)
  have XxJ:=zb 38 3 (by decide)
  have XxK:=zp false [20,33,63] [] 0 0 (by decide)
  have XxL:=zb 62 4 (by decide)
  have XxM:=zp false [5,9,53] [] 0 0 (by decide)
  have XxN:=zp false [23,33,63] [] 0 0 (by decide)
  have XxO:=zp true [11,31,38] [] 0 0 (by decide)
  have XxP:=zp false [5,17,63] [] 0 0 (by decide)
  have XxQ:=zp false [24,63] [46] 0 1 (by decide)
  have XxR:=zp false [3,23,30] [] 0 0 (by decide)
  have XxS:=zp false [5,63] [46] 0 1 (by decide)
  have XxT:=zp false [5,33,53] [] 0 0 (by decide)
  have XxU:=zp false [15,18,63] [] 0 0 (by decide)
  have XxW:=zb 35 1 (by decide)
  have XxX:=zp true [22,38,59] [] 0 0 (by decide)
  have XxY:=zp false [53,63] [46] 0 1 (by decide)
  have XxZ:=zl 5 0 [4,7,1,21,37] (by decide)
  have Xya:=zb 59 5 (by decide)
  have Xyb:=zp false [51,53,54] [] 0 0 (by decide)
  have Xyc:=zp true [14,22,38] [] 0 0 (by decide)
  have Xye:=zp false [3,9,23] [] 0 0 (by decide)
  have Xyf:=zp false [5,15,20] [] 0 0 (by decide)
  have Xyg:=zp true [14,31,55] [] 0 0 (by decide)
  have Xyh:=zp false [9,63] [46] 0 1 (by decide)
  have Xyi:=zp false [9,15,18] [] 0 0 (by decide)
  have Xyj:=zp false [23,51] [46] 0 1 (by decide)
  have Xyk:=zb 47 2 (by decide)
  have Xyl:=zp false [23,39,63] [] 0 0 (by decide)
  have Xym:=zp false [3,17,23] [] 0 0 (by decide)
  have Xyn:=zp false [15,54] [46] 0 1 (by decide)
  have Xyo:=zp false [15,17,20] [] 0 0 (by decide)
  have Xyp:=zp false [17,20,23] [] 0 0 (by decide)
  have Xyr:=zb 26 4 (by decide)
  have Xys:=zp true [22,31,41] [] 0 0 (by decide)
  have Xyu:=zp false [3,23,63] [] 0 0 (by decide)
  have Xyv:=zp false [15,20,51] [] 0 0 (by decide)
  have Xyw:=zb 35 5 (by decide)
  have Xyx:=zu 5 1 [4,7,21] (by decide)
  have Xyy:=zc 7 (by decide)
  have Xyz:=zp false [15,24,63] [] 0 0 (by decide)
  have XyA:=zb 42 0 (by decide)
  have XyB:=zp false [20,57,63] [] 0 0 (by decide)
  have XyC:=zp false [3,15,18] [] 0 0 (by decide)
  have XyD:=zp false [9,15,63] [] 0 0 (by decide)
  have XyE:=zp false [23,63] [46] 0 1 (by decide)
  have XyF:=zb 47 5 (by decide)
  have XyG:=zp false [5,20,63] [] 0 0 (by decide)
  have XyH:=zp false [15,17,39] [] 0 0 (by decide)
  have XyI:=zp true [22,26,38] [] 0 0 (by decide)
  have XyJ:=zp false [17,20,63] [] 0 0 (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u26 := (R u90 (zs 25 (by decide)) 90)
  have u28 := (R u92 (zs 27 (by decide)) 92)
  have u94 := (R u30 (zs 29 (by decide)) 30)
  have u100 := (R u36 (zs 35 (by decide)) 36)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have XbM:=bk113.1.2.2.1.2.2
  have XbQ:=bk107.1.2.2.2.2.2
  have XbU:=bk113.2.1.1.1.2.2
  have XbW:=bk43.2.1.2.2.1.1
  have Xcb:=bk45.2.1.1.1.1
  have Xcd:=bk109.1.1.1.2.1
  have Xch:=bk109.2.1.1.1.2
  have Xci:=bk109.2.2.2.2.2.1
  have Xco:=bk107.1.1.1.2.2.1
  have Xcq:=bk109.2.1.2.2.2.2
  have Xcx:=bk43.2.1.2.2.1.2
  have Xcy:=bk107.2.2.2.2.1.2
  have XcD:=bk107.1.2.1.1.2.1
  have XcF:=bk109.1.1.1.2.2.1
  have XcG:=bk113.1.1.1.2.2.1
  have XcM:=bk109.1.2.1.2.1
  have XcN:=bk45.1.1.2.2.1
  have XcO:=bk49.2.1.1.1.2.1
  have XcS:=bk43.2.2.1.1.2.2
  have XcZ:=bk107.2.1.2.1.2.2
  have Xdb:=bk113.2.2.1.1.2.2
  have Xdg:=bk113.1.1.2.1.2.2
  have Xdl:=bk43.1.2.2.2.1.1
  have Xdp:=bk109.1.1.2.2.1
  have Xdq:=bk113.2.1.2.1.2.1
  have Xdw:=bk107.2.2.1.1.2.2
  have XdA:=bk107.2.1.2.2.1.2
  have XdE:=bk113.2.2.1.2.2.2
  have XdJ:=bk109.2.1.1.1.1
  have XdM:=bk113.1.2.1.1.1
  have XdP:=bk43.1.2.1.2.2.1
  have XdQ:=bk43.1.1.1.2.2.1
  have XdS:=bk113.1.2.1.2.2.2
  have XdU:=bk113.2.1.1.1.1
  have XdX:=bk107.1.2.2.2.1.2
  have XdY:=bk107.1.1.2.1.1
  have Xea:=bk113.2.1.1.2.2.2
  have Xed:=bk43.2.1.2.1.1
  have Xee:=bk43.2.2.2.1.2.1
  have Xej:=bk45.1.2.2.1.2.2
  have Xek:=bk109.1.1.1.1.2
  have Xep:=bk109.2.2.2.2.1
  have Xex:=bk107.1.2.2.1.2.2
  have Xez:=bk109.2.1.2.2.1
  have XeF:=bk107.2.2.2.1.2.2
  have XeK:=bk45.1.2.1.2.2.1
  have XeL:=bk113.1.1.1.2.2.2
  have XeP:=bk109.1.2.1.1.2
  have XeS:=bk49.2.1.1.1.1
  have XeT:=bk107.1.2.1.2.2.2
  have XeW:=bk43.2.2.1.2.1.1
  have XeZ:=bk107.2.1.2.2.1.1
  have Xfa:=bk107.2.2.2.2.2.2
  have Xfe:=bk113.2.2.1.1.2.1
  have Xfj:=bk109.1.2.2.2.2.2
  have Xfn:=bk113.1.1.2.2.1
  have Xfs:=bk45.2.2.1.1.2.1
  have Xfv:=bk109.1.1.2.1.2
  have Xfw:=bk113.2.1.2.1.1
  have Xfz:=bk107.2.2.1.2.1.1
  have XfB:=bk107.2.2.1.1.1
  have XfF:=bk113.2.2.1.2.2.1
  have XfJ:=bk109.1.2.2.1.2
  have XfO:=bk43.2.1.1.2.1.2
  have XfP:=bk107.1.1.1.2.1.1
  have XfQ:=bk45.2.1.2.2.1
  have XfS:=bk113.1.2.1.2.2.1
  have XfV:=bk113.1.2.2.2.2.2
  have XfY:=bk107.2.1.1.1.1
  have XfZ:=bk107.1.1.2.1.2.1
  have Xgc:=bk113.2.1.1.1.2.1
  have Xgf:=bk43.2.2.2.2.2.1
  have Xgk:=bk45.1.2.2.1.1
  have Xgm:=bk109.1.1.1.1.1
  have Xgu:=bk109.1.2.2.1.1
  have Xgv:=bk109.2.2.1.2.2.1
  have Xgz:=bk107.1.2.2.1.1
  have XgK:=bk107.1.2.1.2.1.1
  have XgN:=bk45.1.2.1.2.1
  have XgW:=bk109.2.1.2.1.1
  have XgY:=bk107.1.1.2.2.2.2
  have XgZ:=bk49.1.2.2.1.2.1
  have Xhc:=bk113.2.1.2.1.2.2
  have Xhd:=bk107.1.2.1.2.2.1
  have Xhh:=bk43.2.2.1.1.2.1
  have Xhm:=bk107.2.1.2.1.1
  have Xhn:=bk107.2.2.2.2.2.1
  have Xht:=bk113.2.2.1.1.1
  have Xhz:=bk109.1.2.2.2.2.1
  have XhF:=bk43.1.1.1.1.1
  have XhI:=bk113.1.2.2.1.1
  have XhK:=bk43.2.1.2.1.2.2
  have XhM:=bk107.2.2.1.1.2.1
  have XhQ:=bk113.2.1.2.2.2.2
  have XhT:=bk45.2.2.2.2.1.2
  have Xia:=bk107.1.1.1.1.1
  have Xie:=bk113.1.2.2.2.2.1
  have Xih:=bk113.1.2.1.2.1
  have Xij:=bk107.1.2.2.2.1.1
  have Xik:=bk107.1.1.1.2.1.2
  have Xim:=bk109.2.2.1.1.1
  have Xir:=bk43.2.1.2.2.2.2
  have Xiw:=bk49.2.2.1.1.2.2
  have Xiy:=bk43.1.2.1.1.2.1
  have XiA:=bk45.1.2.2.1.2.1
  have XiC:=bk109.1.1.1.2.2.2
  have XiD:=bk113.1.1.1.2.1
  have XiJ:=bk109.2.2.1.2.1
  have XiQ:=bk43.2.2.1.2.1.2
  have XiV:=bk43.2.2.1.1.1
  have XiW:=bk107.2.2.2.1.1
  have Xja:=bk113.2.2.1.2.1
  have Xjc:=bk107.1.2.1.2.1.2
  have Xje:=bk1.2.2.2.2.1.2
  have Xjg:=bk45.2.1.1.2.2.2
  have Xjk:=bk43.2.1.1.1.1
  have Xjl:=bk49.2.2.2.1.1
  have Xjq:=bk49.1.2.2.2.2.2
  have Xjr:=bk109.1.1.2.1.1
  have Xjs:=bk113.2.1.2.2.1
  have Xjv:=bk107.2.1.1.2.1.2
  have Xjz:=bk107.2.2.1.2.1.2
  have XjD:=bk107.2.1.2.2.2.2
  have XjE:=bk107.2.2.1.2.2.1
  have XjI:=bk113.2.2.2.1.1
  have XjO:=bk109.1.2.2.2.1
  have XjU:=bk43.1.2.1.2.2.2
  have XjV:=bk43.1.1.1.1.2.2
  have XjY:=bk113.2.1.1.2.1
  have Xkc:=bk43.2.2.2.2.1.2
  have Xkg:=bk45.1.1.1.2.2.1
  have Xkj:=bk113.2.1.2.2.2.1
  have Xkm:=bk109.2.1.1.2.2.2
  have Xkn:=bk109.2.2.2.2.2.2
  have Xkt:=bk107.1.2.2.2.2.1
  have Xkx:=bk113.1.2.2.2.1
  have XkA:=bk107.1.1.1.1.2.2
  have XkB:=bk45.2.1.2.1.2.1
  have XkC:=bk65.1.2.2.2.2.1
  have XkD:=bk65.2.2.1.2.2.2
  have XkH:=bk43.2.2.2.1.2.2
  have XkK:=bk65.1.2.1.2.1.1
  have XkO:=bk49.1.1.2.1.2.1
  have XkQ:=bk65.2.1.2.1.1
  have XkY:=bk113.1.2.1.1.2.1
  have Xle:=bk107.1.2.2.1.2.1
  have Xlm:=bk65.1.2.2.1.2.2
  have Xlo:=bk49.2.2.1.1.1
  have Xls:=bk45.1.2.1.2.2.2
  have Xlu:=bk65.2.1.2.2.1.2
  have Xlv:=bk65.2.1.1.2.2.1
  have XlD:=bk49.1.2.1.2.1
  have XlF:=bk65.1.1.1.2.2.1
  have XlJ:=bk107.2.1.1.1.2.1
  have XlL:=bk1.1.2.1.2.2.2
  have XlM:=bk107.2.2.1.2.2.2
  have XlT:=bk65.2.2.2.2.1.2
  have XlY:=bk49.2.2.2.2.1
  have Xmb:=bk107.1.2.1.1.1
  have Xmc:=bk49.1.2.2.2.2.1
  have Xme:=bk65.1.1.2.1.2.2
  have Xmf:=bk1.1.2.2.2.2.1
  have Xmg:=bk65.2.2.1.1.2.1
  have Xmo:=bk45.1.1.1.1.2.1
  have Xmr:=bk45.2.2.2.1.2.1
  have Xmw:=bk113.2.2.2.2.1.2
  have Xmy:=bk45.2.1.2.2.2.2
  have XmH:=bk45.2.1.2.1.1
  have XmJ:=bk65.1.2.2.2.2.2
  have XmL:=bk65.2.2.2.1.1
  have XmO:=bk65.1.2.2.1.2.1
  have XmU:=bk1.2.1.2.2.1.1
  have XmV:=bk49.1.1.2.2.2.2
  have XmW:=bk65.2.1.2.1.2.1
  have Xnd:=bk109.1.2.1.2.2.2
  have Xnu:=bk65.1.2.2.2.1.1
  have Xnv:=bk49.2.1.2.2.2.2
  have Xny:=bk107.1.2.1.1.2.2
  have XnD:=bk65.2.1.2.2.2.1
  have XnE:=bk65.2.1.1.1.2.1
  have XnM:=bk49.1.2.2.1.2.2
  have XnO:=bk45.1.1.2.2.2.2
  have Xod:=bk43.1.2.2.1.2.2
  have Xoe:=bk113.2.2.2.1.2.2
  have Xoh:=bk49.1.2.1.1.2.2
  have Xoj:=bk1.1.2.2.2.2.2
  have Xok:=bk65.2.2.1.1.2.2
  have Xos:=bk65.1.2.1.2.1.2
  have Xoz:=bk45.1.1.2.1.1
  have XoA:=bk49.1.1.1.1.2.2
  have XoG:=bk45.2.2.2.1.1
  have XoI:=bk113.1.1.2.2.2.2
  have XoM:=bk113.2.2.2.2.2.2
  have XoV:=bk45.2.2.1.2.1
  have XoX:=bk65.2.1.1.1.1
  have XoZ:=bk65.2.1.2.2.2.2
  have Xpe:=bk65.1.2.1.2.2.2
  have Xpk:=bk1.2.1.2.2.1.2
  have Xpl:=bk65.2.1.1.2.1.1
  have Xps:=bk65.1.1.1.1.2.1
  have Xpu:=bk49.2.1.2.1.2.1
  have XpE:=bk107.2.2.2.1.2.1
  have XpI:=bk65.1.2.1.1.2.1
  have XpK:=bk49.2.2.1.2.1
  have XpO:=bk113.1.1.1.1.2.2
  have XpP:=bk65.2.1.1.1.2.2
  have XpQ:=bk43.1.2.2.2.1.2
  have XpT:=bk45.1.1.2.2.2.1
  have XpX:=bk1.1.2.2.1.2.2
  have Xqa:=bk113.1.1.2.1.2.1
  have Xqe:=bk43.2.1.1.1.2.1
  have Xqf:=bk113.2.2.2.2.1.1
  have Xqh:=bk45.2.2.1.1.1
  have Xqk:=bk65.1.1.2.2.2.1
  have Xql:=bk1.2.1.1.1.1
  have Xqm:=bk109.1.1.2.2.2.2
  have Xqn:=bk113.2.1.1.2.2.1
  have Xqq:=bk43.2.2.2.2.1.1
  have Xqs:=bk65.1.2.1.2.2.1
  have Xqz:=bk45.1.1.1.2.2.2
  have XqB:=bk49.1.1.1.2.1
  have XqD:=bk65.2.1.2.1.2.2
  have XqI:=bk109.2.1.1.2.1
  have XqJ:=bk113.1.1.2.2.2.1
  have XqN:=bk45.2.1.2.2.2.1
  have XqW:=bk65.2.2.1.1.1
  have Xrb:=bk107.2.2.2.2.1.1
  have Xre:=bk65.1.2.2.1.1
  have Xrh:=bk65.2.1.2.2.1.1
  have Xri:=bk65.2.1.1.2.1.2
  have Xrn:=bk109.1.2.1.2.2.1
  have Xro:=bk49.1.2.1.2.2.2
  have Xrq:=bk65.1.1.1.2.1
  have Xrs:=bk49.2.1.1.2.2.2
  have Xrw:=bk107.2.1.1.2.1.1
  have XrH:=bk113.1.1.1.1.2.1
  have XrN:=bk107.1.1.2.2.2.1
  have XrP:=bk65.1.1.2.1.2.1
  have XrQ:=bk1.1.2.2.2.1.2
  have XrR:=bk65.2.2.1.2.1.2
  have XrZ:=bk45.1.1.1.1.1
  have Xsb:=bk45.2.2.2.2.1.1
  have Xsd:=bk113.1.1.2.1.1
  have Xsh:=bk113.2.2.2.1.2.1
  have Xsj:=bk45.2.2.1.1.2.2
  have Xsl:=bk113.1.2.2.1.2.1
  have Xsn:=bk65.1.2.2.2.1.2
  have Xso:=bk109.1.1.2.2.2.1
  have Xss:=bk65.1.2.1.1.2.2
  have Xsy:=bk45.1.2.2.2.1
  have XsA:=bk49.1.1.1.2.2.1
  have XsC:=bk65.2.1.1.2.2.2
  have XsJ:=bk113.1.2.1.1.2.2
  have XsM:=bk107.1.1.1.1.2.1
  have XsO:=bk45.2.1.2.1.2.2
  by_cases h62 : (∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)
  · have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
    have good : Claims4 f s33586 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 20 4 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨XbK,(zp true [7,31,59] [] 0 0 (by decide)),XbK,XbK⟩,⟨(R u36 XbL 36),(R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87),(R u36 XbL 36),(R u36 XbL 36)⟩,⟨XbM,(zp false [33,53] [40] 1 0 (by decide)),XbM,XbM⟩⟩,⟨⟨(R Xky u84 84),XsS,XsT,(R Xky u84 84)⟩,⟨Xab,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Xab,Xab⟩,⟨(R u36 XbN 36),(zp true [28,55,59] [] 0 0 (by decide)),(R u36 XbN 36),(R u36 XbN 36)⟩,⟨(R XbO u126 126),(R (R XsU u64 64) u128 128),(R XbO u126 126),(R XbO u126 126)⟩⟩,⟨⟨XbP,(R (R (R (zp true [13,22] [16] 1 0 (by decide)) u23 23) u78 78) u87 87),XbP,XbP⟩,⟨(R u92 (R u90 Xac 90) 92),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u92 (R u90 Xac 90) 92),(R u92 (R u90 Xac 90) 92)⟩,⟨XbQ,(zp false [5,23] [46] 0 1 (by decide)),XbQ,XbQ⟩,⟨(R u62 Xkz 62),(zp false [5,23,30] [] 0 0 (by decide)),(R u62 Xkz 62),(R u62 Xkz 62)⟩⟩,⟨⟨XkA,(zp true [41,55] [32] 0 1 (by decide)),XkA,XkA⟩,⟨XbR,(R (R (R (zp true [19,22,62] [] 0 0 (by decide)) u23 23) u84 84) u87 87),XbR,XbR⟩,⟨(R u62 XkB 62),(R (R (R (zp false [15,63] [46] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u62 XkB 62),(R u62 XkB 62)⟩,⟨XbS,(R XsV u16 16),XbS,XbS⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 29 0 (by decide)),(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk65.1.1.2.2.1.2⟩,⟨(R u113 XkC 113),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u113 XkC 113),(R u113 XkC 113)⟩,⟨XbT,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u23 23) u87 87),XbT,XbT⟩,⟨XbU,(zp false [51,53] [40] 1 0 (by decide)),XbU,XbU⟩⟩,⟨⟨XkD,(zb 55 2 (by decide)),(zp false [33,39,54] [] 0 0 (by decide)),XkD⟩,⟨Xad,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Xad,Xad⟩,⟨(R u36 XkE 36),(zp true [31,59,62] [] 0 0 (by decide)),(R u36 XkE 36),(R u36 XkE 36)⟩,⟨XbV,(zp false [3,30,33] [] 0 0 (by decide)),XbV,XbV⟩⟩,⟨⟨XkF,(R (R (R (zp true [19,22] [32] 0 1 (by decide)) u23 23) u84 84) u87 87),XkF,XkF⟩,⟨(R u92 XkG 92),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R u92 XkG 92),(R u92 XkG 92)⟩,⟨XbW,(zp false [6,18] [40] 1 0 (by decide)),XbW,XbW⟩,⟨XkH,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u128 128),XkH,XkH⟩⟩,⟨⟨(R u92 XkI 92),(R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R u92 XkI 92),(R u92 XkI 92)⟩,⟨XbX,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),XbX,XbX⟩,⟨(R XkJ u64 64),(zp false [17,57] [40] 1 0 (by decide)),(R XkJ u64 64),(R XkJ u64 64)⟩,⟨Xae,(R XsX u16 16),Xae,Xae⟩⟩⟩,⟨⟨⟨XkK,(zb 37 0 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),XkK⟩,⟨(R (R XbY u84 84) u87 87),(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),(R (R XbY u84 84) u87 87),(R (R XbY u84 84) u87 87)⟩,⟨XkL,(R (R XsY u23 23) u87 87),XkL,XkL⟩,⟨(R (R XbZ u84 84) u100 100),(R XsZ u16 16),(R (R XbZ u84 84) u100 100),(R (R XbZ u84 84) u100 100)⟩⟩,⟨⟨Xta,(zb 61 2 (by decide)),(R (R (zp false [53,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xta⟩,⟨Xaf,(R (R (R (zp true [13,22,38] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xaf,Xaf⟩,⟨XkM,(zp false [3,9] [40] 1 0 (by decide)),XkM,XkM⟩,⟨XkN,(R (R Xtb u64 64) u128 128),XkN,XkN⟩⟩,⟨⟨Xca,(R (R (zp true [22,41] [32] 0 0 (by decide)) u23 23) u87 87),Xca,Xca⟩,⟨(R u92 (R u90 Xag 90) 92),(R (R Xtc u23 23) u87 87),(R u92 (R u90 Xag 90) 92),(R u92 (R u90 Xag 90) 92)⟩,⟨Xcb,(zp false [9,20] [46] 0 1 (by decide)),Xcb,Xcb⟩,⟨(R (R Xcc u28 28) u64 64),(zp false [6,20,54] [] 0 0 (by decide)),(R (R Xcc u28 28) u64 64),(R (R Xcc u28 28) u64 64)⟩⟩,⟨⟨Xcd,(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Xcd,Xcd⟩,⟨(R (R Xce u94 94) u128 128),(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),(R (R Xce u94 94) u128 128),(R (R Xce u94 94) u128 128)⟩,⟨XkO,(R (R Xtd u64 64) u128 128),XkO,XkO⟩,⟨XkP,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),XkP,XkP⟩⟩⟩,⟨⟨⟨XkQ,(zb 42 1 (by decide)),(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u128 128),XkQ⟩,⟨(R XkR u23 23),(zp true [11,28,38] [] 0 0 (by decide)),(R XkR u23 23),(R XkR u23 23)⟩,⟨XkS,(zp true [26,31,59] [] 0 0 (by decide)),XkS,XkS⟩,⟨XkT,(R Xte u16 16),XkT,XkT⟩⟩,⟨⟨(R XkU u23 23),(zp true [7,37] [32] 0 1 (by decide)),(R XkU u23 23),(R XkU u23 23)⟩,⟨(R (R Xah u84 84) u87 87),(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),(R (R Xah u84 84) u87 87),(R (R Xah u84 84) u87 87)⟩,⟨XkV,(zp false [3,39] [46] 0 1 (by decide)),XkV,XkV⟩,⟨Xcf,(R (R (R Xtf u16 16) u64 64) u128 128),Xcf,Xcf⟩⟩,⟨⟨(R XkW u26 26),(zp true [28,41] [32] 0 1 (by decide)),(R XkW u26 26),(R XkW u26 26)⟩,⟨(R Xcg u94 94),(zp true [14,41,55] [] 0 0 (by decide)),(R Xcg u94 94),(R Xcg u94 94)⟩,⟨Xch,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Xch,Xch⟩,⟨Xci,(R (R Xtg u64 64) u128 128),Xci,Xci⟩⟩,⟨⟨XkX,(R (R Xth u23 23) u87 87),XkX,XkX⟩,⟨(R Xcj u100 100),(R (R (zp true [21,22,62] [] 0 0 (by decide)) u23 23) u87 87),(R Xcj u100 100),(R Xcj u100 100)⟩,⟨XkY,(zp false [24,30] [40] 1 0 (by decide)),XkY,XkY⟩,⟨Xck,(R (R (R Xti u16 16) u64 64) u128 128),Xck,Xck⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 23 2 (by decide)),Xtk,bk1.1.1.2.2.2.1⟩,⟨Xcl,(zp true [7,59,62] [] 0 0 (by decide)),Xcl,Xcl⟩,⟨(R u36 Xcm 36),(R (R Xtl u23 23) u87 87),(R u36 Xcm 36),(R u36 Xcm 36)⟩,⟨XkZ,(R (R (zp false [33,63] [40] 1 0 (by decide)) u64 64) u128 128),XkZ,XkZ⟩⟩,⟨⟨(R (R Xla u84 84) u100 100),(zb 51 1 (by decide)),(R (R (zp false [24,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Xla u84 84) u100 100)⟩,⟨(R u30 Xai 30),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u30 Xai 30),(R u30 Xai 30)⟩,⟨(R u36 Xlb 36),Xtm,(R u36 Xlb 36),(R u36 Xlb 36)⟩,⟨(R Xcn u126 126),(zp false [3,18,53] [] 0 0 (by decide)),(R Xcn u126 126),(R Xcn u126 126)⟩⟩,⟨⟨Xlc,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Xlc,Xlc⟩,⟨(R u90 Xld 90),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u90 Xld 90),(R u90 Xld 90)⟩,⟨Xle,(zp false [5,33] [46] 0 1 (by decide)),Xle,Xle⟩,⟨(R u62 Xlf 62),Xtn,(R u62 Xlf 62),(R u62 Xlf 62)⟩⟩,⟨⟨Xco,(R (R Xto u23 23) u87 87),Xco,Xco⟩,⟨Xcp,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Xcp,Xcp⟩,⟨Xcq,(zp false [17,20] [46] 0 1 (by decide)),Xcq,Xcq⟩,⟨(R Xcr u128 128),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R Xcr u128 128),(R Xcr u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,Xtq,(zp false [18,20,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Xlg u26 26),(zp true [11,14,28] [] 0 0 (by decide)),(R Xlg u26 26),(R Xlg u26 26)⟩,⟨Xlh,(R (R Xtr u23 23) u87 87),Xlh,Xlh⟩,⟨Xcs,(R (R (zp false [51,63] [40] 1 0 (by decide)) u64 64) u128 128),Xcs,Xcs⟩⟩,⟨⟨Xts,Xct,(R (R (zp false [33,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xts⟩,⟨Xli,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84),Xli,Xli⟩,⟨Xcu,(zp true [38,41,55] [] 0 0 (by decide)),Xcu,Xcu⟩,⟨(R Xcv u87 87),(zp false [3,33,51] [] 0 0 (by decide)),(R Xcv u87 87),(R Xcv u87 87)⟩⟩,⟨⟨Xcw,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),Xcw,Xcw⟩,⟨(R u92 Xlj 92),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),(R u92 Xlj 92),(R u92 Xlj 92)⟩,⟨Xcx,(zp false [6,30] [40] 1 0 (by decide)),Xcx,Xcx⟩,⟨Xcy,Xtt,Xcy,Xcy⟩⟩,⟨⟨(R u92 Xcz 92),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u92 Xcz 92),(R u92 Xcz 92)⟩,⟨(R XcA u87 87),(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),(R XcA u87 87),(R XcA u87 87)⟩,⟨(R (R Xlk u16 16) u64 64),(zp false [18,24] [40] 1 0 (by decide)),(R (R Xlk u16 16) u64 64),(R (R Xlk u16 16) u64 64)⟩,⟨Xll,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Xll,Xll⟩⟩⟩,⟨⟨⟨Xlm,Xtu,(zp false [20,30,53] [] 0 0 (by decide)),Xlm⟩,⟨XcB,(R (R Xtv u23 23) u87 87),XcB,XcB⟩,⟨Xln,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u23 23) u87 87),Xln,Xln⟩,⟨Xlo,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u128 128),Xlo,Xlo⟩⟩,⟨⟨XcC,Xtw,XcC,XcC⟩,⟨(R Xlp u23 23),(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Xlp u23 23),(R Xlp u23 23)⟩,⟨(R u109 XcD 109),Xtx,(R u109 XcD 109),(R u109 XcD 109)⟩,⟨(R Xlq u64 64),(zp false [5,6,51] [] 0 0 (by decide)),(R Xlq u64 64),(R Xlq u64 64)⟩⟩,⟨⟨XcE,(R (R (zp true [22,59] [32] 0 1 (by decide)) u23 23) u87 87),XcE,XcE⟩,⟨(R u30 Xlr 30),(zp true [14,26,47] [] 0 0 (by decide)),(R u30 Xlr 30),(R u30 Xlr 30)⟩,⟨Xls,(zp false [9,33] [46] 0 1 (by decide)),Xls,Xls⟩,⟨(R u92 Xlt 92),(R (R (zp false [6,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R u92 Xlt 92),(R u92 Xlt 92)⟩⟩,⟨⟨XcF,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),XcF,XcF⟩,⟨(R u113 Xlu 113),(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),(R u113 Xlu 113),(R u113 Xlu 113)⟩,⟨XcG,(zp false [20,51] [46] 0 1 (by decide)),XcG,XcG⟩,⟨XcH,(R Xty u16 16),XcH,XcH⟩⟩⟩,⟨⟨⟨Xlv,Xtz,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xlv⟩,⟨Xaj,(zp true [11,28,59] [] 0 0 (by decide)),Xaj,Xaj⟩,⟨Xlw,(zp true [26,41,59] [] 0 0 (by decide)),Xlw,Xlw⟩,⟨(R u62 Xlx 62),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u62 Xlx 62),(R u62 Xlx 62)⟩⟩,⟨⟨XcI,(R (R (zp true [11,22] [32] 0 1 (by decide)) u23 23) u87 87),XcI,XcI⟩,⟨(R Xly u26 26),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Xly u26 26),(R Xly u26 26)⟩,⟨Xlz,(zp false [3,53] [46] 0 1 (by decide)),Xlz,Xlz⟩,⟨(R XcJ u128 128),(zp false [5,17,39] [] 0 0 (by decide)),(R XcJ u128 128),(R XcJ u128 128)⟩⟩,⟨⟨(R u90 XcK 90),(zp true [28,55] [32] 0 1 (by decide)),(R u90 XcK 90),(R u90 XcK 90)⟩,⟨XcL,XtA,XcL,XcL⟩,⟨XcM,(R XtB u16 16),XcM,XcM⟩,⟨(R XlA u126 126),(zp false [9,33,57] [] 0 0 (by decide)),(R XlA u126 126),(R XlA u126 126)⟩⟩,⟨⟨XlB,(R (R XtC u23 23) u87 87),XlB,XlB⟩,⟨(R u43 (R u36 XlC 36) 43),(zp true [21,26,62] [] 0 0 (by decide)),(R u43 (R u36 XlC 36) 43),(R u43 (R u36 XlC 36) 43)⟩,⟨XlD,(zp false [24,54] [40] 1 0 (by decide)),XlD,XlD⟩,⟨XlE,(R (R (R XtD u16 16) u64 64) u128 128),XlE,XlE⟩⟩⟩⟩,⟨⟨⟨⟨XlF,(zb 24 1 (by decide)),(zp false [17,33,51] [] 0 0 (by decide)),XlF⟩,⟨(R XlG u78 78),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R XlG u78 78),(R XlG u78 78)⟩,⟨XcN,(R (R XtE u23 23) u87 87),XcN,XcN⟩,⟨XcO,(zp false [39,51] [46] 0 0 (by decide)),XcO,XcO⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 53 2 (by decide)),(R (R (zp false [30,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.2.2.1.1.2.1⟩,⟨Xak,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Xak,Xak⟩,⟨XlH,(zp true [31,38,62] [] 0 0 (by decide)),XlH,XlH⟩,⟨XcP,(zp false [3,20,33] [] 0 0 (by decide)),XcP,XcP⟩⟩,⟨⟨XlI,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),XlI,XlI⟩,⟨(R u90 Xal 90),(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),(R u90 Xal 90),(R u90 Xal 90)⟩,⟨XlJ,(zp false [5,57] [40] 1 0 (by decide)),XlJ,XlJ⟩,⟨XlK,(zp false [5,30,53] [] 0 0 (by decide)),XlK,XlK⟩⟩,⟨⟨(R XcQ u16 16),(zp true [7,11,38] [] 0 0 (by decide)),(R XcQ u16 16),(R XcQ u16 16)⟩,⟨XcR,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),XcR,XcR⟩,⟨(R u45 XcS 45),(zp false [17,30] [40] 1 0 (by decide)),(R u45 XcS 45),(R u45 XcS 45)⟩,⟨Xam,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Xam,Xam⟩⟩⟩,⟨⟨⟨XlL,(zb 31 5 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),XlL⟩,⟨(R u90 XcT 90),(zp true [11,14,55] [] 0 0 (by decide)),(R u90 XcT 90),(R u90 XcT 90)⟩,⟨XcU,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u23 23) u87 87),XcU,XcU⟩,⟨(R u36 XcV 36),(zp false [53,57] [40] 1 0 (by decide)),(R u36 XcV 36),(R u36 XcV 36)⟩⟩,⟨⟨XtG,XtH,XtI,XtG⟩,⟨(R Xan u94 94),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Xan u94 94),(R Xan u94 94)⟩,⟨XcW,(zp true [41,47,59] [] 0 0 (by decide)),XcW,XcW⟩,⟨XcX,(zp false [3,39,53] [] 0 0 (by decide)),XcX,XcX⟩⟩,⟨⟨XcY,(R (R (zp true [22,28] [32] 0 1 (by decide)) u23 23) u87 87),XcY,XcY⟩,⟨(R u92 (R u90 Xao 90) 92),(R (R XtJ u23 23) u87 87),(R u92 (R u90 Xao 90) 92),(R u92 (R u90 Xao 90) 92)⟩,⟨XcZ,(zp false [6,51] [46] 0 1 (by decide)),XcZ,XcZ⟩,⟨XlM,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),XlM,XlM⟩⟩,⟨⟨(R u92 XlN 92),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u92 XlN 92),(R u92 XlN 92)⟩,⟨(R XlO u87 87),(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),(R XlO u87 87),(R XlO u87 87)⟩,⟨(R Xda u128 128),(zp false [18,39] [46] 0 1 (by decide)),(R Xda u128 128),(R Xda u128 128)⟩,⟨XlP,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),XlP,XlP⟩⟩⟩,⟨⟨⟨XtK,(zb 38 4 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),XtK⟩,⟨Xap,(R (R XtL u23 23) u87 87),Xap,Xap⟩,⟨XlQ,(zp true [26,28,47] [] 0 0 (by decide)),XlQ,XlQ⟩,⟨Xdb,(R XtM u16 16),Xdb,Xdb⟩⟩,⟨⟨XlR,(zb 62 5 (by decide)),XlR,XlR⟩,⟨Xaq,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Xaq,Xaq⟩,⟨Xdc,(zp false [3,20] [46] 0 1 (by decide)),Xdc,Xdc⟩,⟨XlS,(R (R XtN u64 64) u128 128),XlS,XlS⟩⟩,⟨⟨XlT,(zp true [26,41] [32] 0 1 (by decide)),XlT,XlT⟩,⟨(R u30 Xdd 30),XtO,(R u30 Xdd 30),(R u30 Xdd 30)⟩,⟨(R u45 Xde 45),(zp false [9,54] [40] 1 0 (by decide)),(R u45 Xde 45),(R u45 Xde 45)⟩,⟨(R u92 XlU 92),(zp false [6,51,57] [] 0 0 (by decide)),(R u92 XlU 92),(R u92 XlU 92)⟩⟩,⟨⟨(R u30 Xdf 30),(R (zp true [7,19,59] [] 0 0 (by decide)) u84 84),(R u30 Xdf 30),(R u30 Xdf 30)⟩,⟨(R u36 XlV 36),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u23 23) u87 87),(R u36 XlV 36),(R u36 XlV 36)⟩,⟨Xdg,(R (R (zp false [20,63] [46] 0 1 (by decide)) u64 64) u128 128),Xdg,Xdg⟩,⟨Xdh,(R (R (R XtP u16 16) u64 64) u128 128),Xdh,Xdh⟩⟩⟩,⟨⟨⟨XtQ,Xdi,(zp false [23,39,51] [] 0 0 (by decide)),XtQ⟩,⟨Xar,(zp true [11,31,41] [] 0 0 (by decide)),Xar,Xar⟩,⟨Xdj,(zp true [28,31,41] [] 0 0 (by decide)),Xdj,Xdj⟩,⟨XlW,(R (R (R XtR u16 16) u64 64) u128 128),XlW,XlW⟩⟩,⟨⟨Xdk,(zp true [11,31] [32] 0 1 (by decide)),Xdk,Xdk⟩,⟨(R u90 XlX 90),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u90 XlX 90),(R u90 XlX 90)⟩,⟨Xdl,(R (R XtS u64 64) u128 128),Xdl,Xdl⟩,⟨XlY,(zp false [5,18,51] [] 0 0 (by decide)),XlY,XlY⟩⟩,⟨⟨(R Xdm u78 78),(zp true [31,41] [16] 1 0 (by decide)),(R Xdm u78 78),(R Xdm u78 78)⟩,⟨(R u62 (R u30 XlZ 30) 62),(R (R (R (zp true [19,22,28] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u62 (R u30 XlZ 30) 62),(R u62 (R u30 XlZ 30) 62)⟩,⟨Xdn,(R XtT u16 16),Xdn,Xdn⟩,⟨(R u62 (R u30 Xma 30) 62),(R (R (zp false [9,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u62 (R u30 Xma 30) 62),(R u62 (R u30 Xma 30) 62)⟩⟩,⟨⟨Xdo,(zp true [7,28,31] [] 0 0 (by decide)),Xdo,Xdo⟩,⟨Xmb,(zp true [21,41,55] [] 0 0 (by decide)),Xmb,Xmb⟩,⟨Xmc,(zp false [30,39] [46] 0 1 (by decide)),Xmc,Xmc⟩,⟨Xmd,XtU,Xmd,Xmd⟩⟩⟩⟩,⟨⟨⟨⟨Xme,(zb 24 5 (by decide)),(R (R (zp false [17,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xme⟩,⟨(R u49 Xmf 49),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R u49 Xmf 49),(R u49 Xmf 49)⟩,⟨Xdp,(R (R XtV u23 23) u87 87),Xdp,Xdp⟩,⟨Xdq,(zp false [39,57] [40] 1 0 (by decide)),Xdq,Xdq⟩⟩,⟨⟨Xmg,Xas,(R (R (zp false [30,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xmg⟩,⟨(R u30 Xat 30),(R (R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u23 23) u78 78) u84 84) u87 87),(R u30 Xat 30),(R u30 Xat 30)⟩,⟨(R u36 Xmh 36),(zp true [31,41,62] [] 0 0 (by decide)),(R u36 Xmh 36),(R u36 Xmh 36)⟩,⟨Xmi,XtW,Xmi,Xmi⟩⟩,⟨⟨(R Xdr u16 16),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R Xdr u16 16),(R Xdr u16 16)⟩,⟨(R Xau u28 28),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R Xau u28 28),(R Xau u28 28)⟩,⟨(R u107 Xds 107),(zp false [6,9] [40] 1 0 (by decide)),(R u107 Xds 107),(R u107 Xds 107)⟩,⟨(R Xdt u126 126),(R (R XtX u64 64) u128 128),(R Xdt u126 126),(R Xdt u126 126)⟩⟩,⟨⟨(R (R Xdu u16 16) u28 28),XtY,(R (R Xdu u16 16) u28 28),(R (R Xdu u16 16) u28 28)⟩,⟨Xdv,(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),Xdv,Xdv⟩,⟨(R u109 Xdw 109),XtZ,(R u109 Xdw 109),(R u109 Xdw 109)⟩,⟨Xas,(R Xua u16 16),Xas,Xas⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 35 2 (by decide)),(R (R (zp false [18,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.1.2.1.1.2.1⟩,⟨(R Xmj u23 23),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R Xmj u23 23),(R Xmj u23 23)⟩,⟨Xmk,(R (R Xuc u23 23) u87 87),Xmk,Xmk⟩,⟨(R Xdx u100 100),(zp false [54,57] [40] 1 0 (by decide)),(R Xdx u100 100),(R Xdx u100 100)⟩⟩,⟨⟨Xud,Xam,(R (R (zp false [51,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xud⟩,⟨Xav,(R (R (R (zp true [13,22,26] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xav,Xav⟩,⟨Xdy,(zp true [41,59,62] [] 0 0 (by decide)),Xdy,Xdy⟩,⟨Xml,(zp false [3,51,57] [] 0 0 (by decide)),Xml,Xml⟩⟩,⟨⟨Xdz,(R (R (zp true [22,31] [32] 0 1 (by decide)) u23 23) u87 87),Xdz,Xdz⟩,⟨(R u92 Xmm 92),(R (R Xue u23 23) u87 87),(R u92 Xmm 92),(R u92 Xmm 92)⟩,⟨XdA,(R (R (zp false [6,63] [46] 0 1 (by decide)) u64 64) u128 128),XdA,XdA⟩,⟨Xmn,(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xmn,Xmn⟩⟩,⟨⟨Xmo,(zp true [7,14,47] [] 0 0 (by decide)),Xmo,Xmo⟩,⟨(R u92 XdB 92),(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),(R u92 XdB 92),(R u92 XdB 92)⟩,⟨(R XdC u128 128),(zp false [18,53] [46] 0 1 (by decide)),(R XdC u128 128),(R XdC u128 128)⟩,⟨Xmp,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Xmp,Xmp⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,Xug,Xuh,bk1.2.1.1.2.2.1⟩,⟨Xaw,(zp true [11,26,31] [] 0 0 (by decide)),Xaw,Xaw⟩,⟨XdD,(zp true [26,31,38] [] 0 0 (by decide)),XdD,XdD⟩,⟨XdE,(zp false [3,9,54] [] 0 0 (by decide)),XdE,XdE⟩⟩,⟨⟨XdF,(zp true [7,28] [16] 1 0 (by decide)),XdF,XdF⟩,⟨(R (R Xax u84 84) u87 87),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R (R Xax u84 84) u87 87),(R (R Xax u84 84) u87 87)⟩,⟨XdG,(zp false [3,30] [40] 1 0 (by decide)),XdG,XdG⟩,⟨XdH,(R Xui u16 16),XdH,XdH⟩⟩,⟨⟨Xmq,(zp true [26,59] [32] 0 1 (by decide)),Xmq,Xmq⟩,⟨XdI,(zp true [14,31,59] [] 0 0 (by decide)),XdI,XdI⟩,⟨XdJ,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),XdJ,XdJ⟩,⟨(R u62 Xmr 62),(R Xuj u16 16),(R u62 Xmr 62),(R u62 Xmr 62)⟩⟩,⟨⟨(R XdK u16 16),(zp true [7,21,59] [] 0 0 (by decide)),(R XdK u16 16),(R XdK u16 16)⟩,⟨XdL,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u23 23) u87 87),XdL,XdL⟩,⟨XdM,(zp false [23,53] [40] 1 0 (by decide)),XdM,XdM⟩,⟨XdN,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XdN,XdN⟩⟩⟩,⟨⟨⟨(R u36 Xms 36),(zb 47 3 (by decide)),Xuk,(R u36 Xms 36)⟩,⟨(R u30 Xay 30),(zp true [11,41,47] [] 0 0 (by decide)),(R u30 Xay 30),(R u30 Xay 30)⟩,⟨Xmt,(zp true [28,38,41] [] 0 0 (by decide)),Xmt,Xmt⟩,⟨Xmu,(zp false [3,17,33] [] 0 0 (by decide)),Xmu,Xmu⟩⟩,⟨⟨(R XdO u87 87),(zp true [11,62] [32] 0 1 (by decide)),(R XdO u87 87),(R XdO u87 87)⟩,⟨Xmv,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Xmv,Xmv⟩,⟨XdP,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),XdP,XdP⟩,⟨Xmw,(zp false [5,20,39] [] 0 0 (by decide)),Xmw,Xmw⟩⟩,⟨⟨XdQ,(zp true [37,38] [32] 0 1 (by decide)),XdQ,XdQ⟩,⟨(R u62 (R u30 Xmx 30) 62),(R (R (R (zp true [19,22,41] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u62 (R u30 Xmx 30) 62),(R u62 (R u30 Xmx 30) 62)⟩,⟨Xmy,(R (zp false [15,57] [40] 0 0 (by decide)) u16 16),Xmy,Xmy⟩,⟨(R XdR u64 64),(R Xul u16 16),(R XdR u64 64),(R XdR u64 64)⟩⟩,⟨⟨Xmz,(zp true [7,28,55] [] 0 0 (by decide)),Xmz,Xmz⟩,⟨(R u36 XmA 36),(R (R Xum u23 23) u87 87),(R u36 XmA 36),(R u36 XmA 36)⟩,⟨XdS,(R (R (zp false [30,63] [40] 1 0 (by decide)) u64 64) u128 128),XdS,XdS⟩,⟨XmB,(zp false [17,20,39] [] 0 0 (by decide)),XmB,XmB⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 5 (by decide)),(zp false [17,23,33] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨XmC,(zp true [7,31,62] [] 0 0 (by decide)),XmC,XmC⟩,⟨(R u36 XdT 36),(R (R Xuo u23 23) u87 87),(R u36 XdT 36),(R u36 XdT 36)⟩,⟨XdU,(zp false [33,53] [46] 0 1 (by decide)),XdU,XdU⟩⟩,⟨⟨(R XmD u100 100),(zb 48 2 (by decide)),(R (R Xup u64 64) u128 128),(R XmD u100 100)⟩,⟨(R u30 Xaz 30),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u30 Xaz 30),(R u30 Xaz 30)⟩,⟨XmE,Xuq,XmE,XmE⟩,⟨(R XdV u126 126),(zp false [3,18,20] [] 0 0 (by decide)),(R XdV u126 126),(R XdV u126 126)⟩⟩,⟨⟨XdW,(R (R (R (zp true [13,22] [32] 0 1 (by decide)) u23 23) u78 78) u87 87),XdW,XdW⟩,⟨(R u92 (R u90 XmF 90) 92),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R u92 (R u90 XmF 90) 92),(R u92 (R u90 XmF 90) 92)⟩,⟨XdX,(zp false [5,24] [40] 1 0 (by decide)),XdX,XdX⟩,⟨(R u62 XmG 62),Xur,(R u62 XmG 62),(R u62 XmG 62)⟩⟩,⟨⟨XdY,(zp true [41,62] [32] 0 1 (by decide)),XdY,XdY⟩,⟨XdZ,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),XdZ,XdZ⟩,⟨XmH,(R (R (R Xus u16 16) u64 64) u128 128),XmH,XmH⟩,⟨XmI,(R Xut u16 16),XmI,XmI⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 29 3 (by decide)),(R (R Xuv u64 64) u128 128),bk65.1.2.1.1.1⟩,⟨(R u113 XmJ 113),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u113 XmJ 113),(R u113 XmJ 113)⟩,⟨XmK,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u23 23) u87 87),XmK,XmK⟩,⟨Xea,(zp false [51,53] [46] 0 1 (by decide)),Xea,Xea⟩⟩,⟨⟨XmL,(zb 55 3 (by decide)),(R (R (zp false [33,39,63] [] 0 0 (by decide)) u64 64) u128 128),XmL⟩,⟨XaA,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),XaA,XaA⟩,⟨(R u36 XmM 36),(zp true [37,38,47] [] 0 0 (by decide)),(R u36 XmM 36),(R u36 XmM 36)⟩,⟨Xeb,(zp false [3,30,39] [] 0 0 (by decide)),Xeb,Xeb⟩⟩,⟨⟨Xec,(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),Xec,Xec⟩,⟨(R u92 XaB 92),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R u92 XaB 92),(R u92 XaB 92)⟩,⟨Xed,(zp false [6,18] [46] 0 1 (by decide)),Xed,Xed⟩,⟨Xee,(zp false [5,51,53] [] 0 0 (by decide)),Xee,Xee⟩⟩,⟨⟨(R u92 Xef 92),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u92 Xef 92),(R u92 Xef 92)⟩,⟨Xeg,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Xeg,Xeg⟩,⟨(R XmN u16 16),(R (R (zp false [17,63] [40] 1 0 (by decide)) u64 64) u128 128),(R XmN u16 16),(R XmN u16 16)⟩,⟨Xaa,(R (R (R Xuw u16 16) u64 64) u128 128),Xaa,Xaa⟩⟩⟩,⟨⟨⟨XmO,Xux,Xuy,XmO⟩,⟨(R Xeh u84 84),(R (R (zp true [11,21,22] [] 0 0 (by decide)) u23 23) u87 87),(R Xeh u84 84),(R Xeh u84 84)⟩,⟨XmP,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u23 23) u87 87),XmP,XmP⟩,⟨(R (R Xei u84 84) u100 100),(zp false [3,5,23] [] 0 0 (by decide)),(R (R Xei u84 84) u100 100),(R (R Xei u84 84) u100 100)⟩⟩,⟨⟨Xuz,(zb 61 4 (by decide)),(R (R (zp false [54,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xuz⟩,⟨XaC,(R (R (R (zp true [13,22,41] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XaC,XaC⟩,⟨(R XmQ u100 100),(R XuA u16 16),(R XmQ u100 100),(R XmQ u100 100)⟩,⟨XmR,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),XmR,XmR⟩⟩,⟨⟨XmS,(R (R (zp true [22,41] [32] 0 1 (by decide)) u23 23) u87 87),XmS,XmS⟩,⟨(R u92 XaD 92),(zp true [14,26,28] [] 0 0 (by decide)),(R u92 XaD 92),(R u92 XaD 92)⟩,⟨Xej,(zp false [9,24] [40] 1 0 (by decide)),Xej,Xej⟩,⟨(R XmT u28 28),(zp false [6,23,39] [] 0 0 (by decide)),(R XmT u28 28),(R XmT u28 28)⟩⟩,⟨⟨Xek,(R (zp true [7,19,26] [] 0 0 (by decide)) u84 84),Xek,Xek⟩,⟨(R u49 XmU 49),(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),(R u49 XmU 49),(R u49 XmU 49)⟩,⟨XmV,(zp false [20,23] [46] 0 1 (by decide)),XmV,XmV⟩,⟨Xel,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Xel,Xel⟩⟩⟩,⟨⟨⟨XmW,XuB,(zp false [23,30,39] [] 0 0 (by decide)),XmW⟩,⟨(R XmX u23 23),(zp true [11,28,41] [] 0 0 (by decide)),(R XmX u23 23),(R XmX u23 23)⟩,⟨XmY,(zp true [26,31,62] [] 0 0 (by decide)),XmY,XmY⟩,⟨Xem,(R XuC u16 16),Xem,Xem⟩⟩,⟨⟨(R XmZ u23 23),(zp true [7,55] [32] 0 1 (by decide)),(R XmZ u23 23),(R XmZ u23 23)⟩,⟨Xna,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Xna,Xna⟩,⟨Xen,XuD,Xen,Xen⟩,⟨(R Xnb u128 128),XuE,(R Xnb u128 128),(R Xnb u128 128)⟩⟩,⟨⟨(R Xnc u26 26),(zp true [28,47] [16] 0 0 (by decide)),(R Xnc u26 26),(R Xnc u26 26)⟩,⟨(R Xeo u94 94),(zp true [14,41,59] [] 0 0 (by decide)),(R Xeo u94 94),(R Xeo u94 94)⟩,⟨Xnd,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Xnd,Xnd⟩,⟨Xep,(zp false [9,23,51] [] 0 0 (by decide)),Xep,Xep⟩⟩,⟨⟨Xne,(R (R XuF u23 23) u87 87),Xne,Xne⟩,⟨Xeq,(zp true [21,26,28] [] 0 0 (by decide)),Xeq,Xeq⟩,⟨(R u113 Xer 113),(zp false [24,33] [46] 0 1 (by decide)),(R u113 Xer 113),(R u113 Xer 113)⟩,⟨Xes,(R XuG u16 16),Xes,Xes⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XuH 1),(zb 23 3 (by decide)),(R (R XuI u64 64) u128 128),(R u1 XuH 1)⟩,⟨(R Xet u78 78),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Xet u78 78),(R Xet u78 78)⟩,⟨(R u36 Xeu 36),(R (R XuJ u23 23) u87 87),(R u36 Xeu 36),(R u36 Xeu 36)⟩,⟨Xnf,(R (R (zp false [33,63] [46] 0 1 (by decide)) u64 64) u128 128),Xnf,Xnf⟩⟩,⟨⟨(R (R Xng u84 84) u100 100),(zb 51 5 (by decide)),(R (R (zp false [24,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Xng u84 84) u100 100)⟩,⟨Xnh,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Xnh,Xnh⟩,⟨(R u36 Xev 36),(zp true [31,37,62] [] 0 0 (by decide)),(R u36 Xev 36),(R u36 Xev 36)⟩,⟨Xew,(zp false [3,18,54] [] 0 0 (by decide)),Xew,Xew⟩⟩,⟨⟨Xni,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Xni,Xni⟩,⟨(R u92 (R u90 XaE 90) 92),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R u92 (R u90 XaE 90) 92),(R u92 (R u90 XaE 90) 92)⟩,⟨Xex,(zp false [5,51] [46] 0 1 (by decide)),Xex,Xex⟩,⟨Xnj,XuK,Xnj,Xnj⟩⟩,⟨⟨Xnk,XuL,Xnk,Xnk⟩,⟨Xey,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Xey,Xey⟩,⟨Xez,(zp false [17,23] [40] 1 0 (by decide)),Xez,Xez⟩,⟨(R XeA u128 128),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R XeA u128 128),(R XeA u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,XuN,XuO,bk1.1.2.1.2.2.1⟩,⟨(R Xnl u26 26),XuP,(R Xnl u26 26),(R Xnl u26 26)⟩,⟨Xnm,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u23 23) u87 87),Xnm,Xnm⟩,⟨(R u36 XeB 36),(R (R XuQ u64 64) u128 128),(R u36 XeB 36),(R u36 XeB 36)⟩⟩,⟨⟨Xnn,XuR,XuS,Xnn⟩,⟨Xno,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),Xno,Xno⟩,⟨Xnp,(zp true [38,41,59] [] 0 0 (by decide)),Xnp,Xnp⟩,⟨(R XeC u87 87),(zp false [3,33,53] [] 0 0 (by decide)),(R XeC u87 87),(R XeC u87 87)⟩⟩,⟨⟨XeD,(R (R (zp true [21,22] [32] 0 1 (by decide)) u23 23) u87 87),XeD,XeD⟩,⟨Xnq,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Xnq,Xnq⟩,⟨(R u43 (R u36 XeE 36) 43),(zp false [6,30] [46] 0 1 (by decide)),(R u43 (R u36 XeE 36) 43),(R u43 (R u36 XeE 36) 43)⟩,⟨XeF,(R (R XuT u64 64) u128 128),XeF,XeF⟩⟩,⟨⟨(R u92 XeG 92),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u92 XeG 92),(R u92 XeG 92)⟩,⟨Xnr,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Xnr,Xnr⟩,⟨Xns,(zp false [18,30] [40] 1 0 (by decide)),Xns,Xns⟩,⟨Xnt,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Xnt,Xnt⟩⟩⟩,⟨⟨⟨Xnu,(zb 38 1 (by decide)),(R (R (zp false [20,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xnu⟩,⟨XeH,(R (R (zp true [11,22,38] [] 0 0 (by decide)) u23 23) u87 87),XeH,XeH⟩,⟨XeI,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u23 23) u87 87),XeI,XeI⟩,⟨Xnv,(R XuU u16 16),Xnv,Xnv⟩⟩,⟨⟨Xnw,XuV,Xnw,Xnw⟩,⟨(R Xnx u23 23),(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Xnx u23 23),(R Xnx u23 23)⟩,⟨(R u109 Xny 109),XuW,(R u109 Xny 109),(R u109 Xny 109)⟩,⟨(R XeJ u64 64),(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u128 128),(R XeJ u64 64),(R XeJ u64 64)⟩⟩,⟨⟨Xnz,(R (R (zp true [22,62] [32] 0 1 (by decide)) u23 23) u87 87),Xnz,Xnz⟩,⟨(R u30 XnA 30),(zp true [14,26,62] [] 0 0 (by decide)),(R u30 XnA 30),(R u30 XnA 30)⟩,⟨XeK,(zp false [9,51] [40] 1 0 (by decide)),XeK,XeK⟩,⟨(R u92 XnB 92),(R (R (zp false [6,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R u92 XnB 92),(R u92 XnB 92)⟩⟩,⟨⟨(R XnC u78 78),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R XnC u78 78),(R XnC u78 78)⟩,⟨(R u113 XnD 113),(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),(R u113 XnD 113),(R u113 XnD 113)⟩,⟨XeL,(zp false [20,54] [46] 0 1 (by decide)),XeL,XeL⟩,⟨XeM,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),XeM,XeM⟩⟩⟩,⟨⟨⟨XnE,XuX,(zp false [23,33,51] [] 0 0 (by decide)),XnE⟩,⟨(R XaF u87 87),(zp true [11,28,62] [] 0 0 (by decide)),(R XaF u87 87),(R XaF u87 87)⟩,⟨XnF,(zp true [26,41,62] [] 0 0 (by decide)),XnF,XnF⟩,⟨(R u62 XnG 62),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u62 XnG 62),(R u62 XnG 62)⟩⟩,⟨⟨XnH,(zp true [11,26] [32] 0 1 (by decide)),XnH,XnH⟩,⟨(R XaG u26 26),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R XaG u26 26),(R XaG u26 26)⟩,⟨XnI,(zp false [3,54] [46] 0 1 (by decide)),XnI,XnI⟩,⟨(R XeN u128 128),(zp false [5,17,51] [] 0 0 (by decide)),(R XeN u128 128),(R XeN u128 128)⟩⟩,⟨⟨XnJ,(zp true [31,37] [16] 1 0 (by decide)),XnJ,XnJ⟩,⟨(R u30 XeO 30),(zp true [14,59,62] [] 0 0 (by decide)),(R u30 XeO 30),(R u30 XeO 30)⟩,⟨XeP,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),XeP,XeP⟩,⟨(R u62 (R u30 XnK 30) 62),(R (R (zp false [9,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R u62 (R u30 XnK 30) 62),(R u62 (R u30 XnK 30) 62)⟩⟩,⟨⟨XeQ,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u23 23) u87 87),XeQ,XeQ⟩,⟨(R u43 (R u36 XnL 36) 43),(zp true [21,28,55] [] 0 0 (by decide)),(R u43 (R u36 XnL 36) 43),(R u43 (R u36 XnL 36) 43)⟩,⟨XnM,(zp false [24,57] [40] 1 0 (by decide)),XnM,XnM⟩,⟨XnN,(zp false [17,18,20] [] 0 0 (by decide)),XnN,XnN⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 24 2 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨XeR,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),XeR,XeR⟩,⟨XnO,(R (R XuZ u23 23) u87 87),XnO,XnO⟩,⟨XeS,(zp false [39,53] [40] 1 0 (by decide)),XeS,XeS⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 53 4 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨(R u30 XaH 30),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R u30 XaH 30),(R u30 XaH 30)⟩,⟨XnP,(zp true [31,41,47] [] 0 0 (by decide)),XnP,XnP⟩,⟨(R XnQ u23 23),Xvb,(R XnQ u23 23),(R XnQ u23 23)⟩⟩,⟨⟨XnR,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),XnR,XnR⟩,⟨(R (R u90 XaI 90) u94 94),(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),(R (R u90 XaI 90) u94 94),(R (R u90 XaI 90) u94 94)⟩,⟨XeT,(zp false [5,57] [46] 0 1 (by decide)),XeT,XeT⟩,⟨(R u90 XeU 90),(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R u90 XeU 90),(R u90 XeU 90)⟩⟩,⟨⟨(R (R XeV u16 16) u28 28),Xvc,(R (R XeV u16 16) u28 28),(R (R XeV u16 16) u28 28)⟩,⟨XnS,(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),XnS,XnS⟩,⟨(R u45 XeW 45),Xvd,(R u45 XeW 45),(R u45 XeW 45)⟩,⟨XnT,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),XnT,XnT⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,Xaa,(zp false [18,51,54] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R u90 XeX 90),(R (R (R (zp true [11,19,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u90 XeX 90),(R u90 XeX 90)⟩,⟨XeY,(R (R (zp true [22,38,41] [] 0 0 (by decide)) u23 23) u87 87),XeY,XeY⟩,⟨XnU,(zp false [53,57] [46] 0 1 (by decide)),XnU,XnU⟩⟩,⟨⟨XnV,Xvf,(R (R (zp false [39,53,63] [] 0 0 (by decide)) u64 64) u128 128),XnV⟩,⟨(R XaJ u94 94),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R XaJ u94 94),(R XaJ u94 94)⟩,⟨XnW,(zp true [41,47,62] [] 0 0 (by decide)),XnW,XnW⟩,⟨XnX,(R (R (zp false [3,39,63] [] 0 0 (by decide)) u64 64) u128 128),XnX,XnX⟩⟩,⟨⟨XnY,(R (R (zp true [22,31] [16] 0 0 (by decide)) u23 23) u87 87),XnY,XnY⟩,⟨(R u92 (R u90 XaK 90) 92),(R (R Xvg u23 23) u87 87),(R u92 (R u90 XaK 90) 92),(R u92 (R u90 XaK 90) 92)⟩,⟨XeZ,(zp false [6,54] [46] 0 1 (by decide)),XeZ,XeZ⟩,⟨Xfa,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Xfa,Xfa⟩⟩,⟨⟨Xfb,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Xfb,Xfb⟩,⟨Xfc,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Xfc,Xfc⟩,⟨Xfd,(zp false [18,51] [40] 1 0 (by decide)),Xfd,Xfd⟩,⟨XnZ,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),XnZ,XnZ⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,Xvi,(zp false [20,39,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨XaL,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u23 23) u87 87),XaL,XaL⟩,⟨Xoa,(zp true [26,28,59] [] 0 0 (by decide)),Xoa,Xoa⟩,⟨Xfe,Xvj,Xfe,Xfe⟩⟩,⟨⟨(R Xff u78 78),(zp true [7,11] [32] 0 1 (by decide)),(R Xff u78 78),(R Xff u78 78)⟩,⟨XaM,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),XaM,XaM⟩,⟨Xfg,Xvk,Xfg,Xfg⟩,⟨Xob,(R Xvl u16 16),Xob,Xob⟩⟩,⟨⟨Xfh,(zp true [26,47] [32] 0 1 (by decide)),Xfh,Xfh⟩,⟨Xfi,Xvm,Xfi,Xfi⟩,⟨Xfj,(zp false [9,57] [40] 1 0 (by decide)),Xfj,Xfj⟩,⟨(R Xfk u128 128),(R (R (zp false [6,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xfk u128 128),(R Xfk u128 128)⟩⟩,⟨⟨(R Xfl u16 16),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R Xfl u16 16),(R Xfl u16 16)⟩,⟨Xfm,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u23 23) u87 87),Xfm,Xfm⟩,⟨Xfn,(zp false [23,24] [46] 0 1 (by decide)),Xfn,Xfn⟩,⟨Xfo,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Xfo,Xfo⟩⟩⟩,⟨⟨⟨(R u36 Xvn 36),Xvo,(zp false [23,39,53] [] 0 0 (by decide)),(R u36 Xvn 36)⟩,⟨(R XaN u87 87),(zp true [11,31,62] [] 0 0 (by decide)),(R XaN u87 87),(R XaN u87 87)⟩,⟨Xfp,(zp true [28,31,47] [] 0 0 (by decide)),Xfp,Xfp⟩,⟨Xoc,Xvp,Xoc,Xoc⟩⟩,⟨⟨(R Xfq u87 87),(zp true [11,37] [32] 0 1 (by decide)),(R Xfq u87 87),(R Xfq u87 87)⟩,⟨(R u90 XaO 90),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u90 XaO 90),(R u90 XaO 90)⟩,⟨Xod,(zp false [5,6] [46] 0 1 (by decide)),Xod,Xod⟩,⟨Xoe,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u128 128),Xoe,Xoe⟩⟩,⟨⟨Xfr,(zp true [31,41] [32] 0 1 (by decide)),Xfr,Xfr⟩,⟨(R u62 (R u30 Xof 30) 62),(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u62 (R u30 Xof 30) 62),(R u62 (R u30 Xof 30) 62)⟩,⟨Xfs,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Xfs,Xfs⟩,⟨(R (R u62 Xog 62) u64 64),(R (R (zp false [9,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R u62 Xog 62) u64 64),(R (R u62 Xog 62) u64 64)⟩⟩,⟨⟨Xft,(zp true [7,28,38] [] 0 0 (by decide)),Xft,Xft⟩,⟨(R Xfu u100 100),(zp true [21,41,59] [] 0 0 (by decide)),(R Xfu u100 100),(R Xfu u100 100)⟩,⟨Xoh,(zp false [30,51] [40] 1 0 (by decide)),Xoh,Xoh⟩,⟨Xoi,(zp false [17,18,54] [] 0 0 (by decide)),Xoi,Xoi⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,Xvr,Xvs,bk65.1.1.2.1.1⟩,⟨(R u49 Xoj 49),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u49 Xoj 49),(R u49 Xoj 49)⟩,⟨Xfv,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u23 23) u87 87),Xfv,Xfv⟩,⟨Xfw,(R (R (zp false [39,63] [40] 0 0 (by decide)) u64 64) u128 128),Xfw,Xfw⟩⟩,⟨⟨Xok,(zb 54 5 (by decide)),(R (R Xvt u64 64) u128 128),Xok⟩,⟨XaP,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),XaP,XaP⟩,⟨Xol,(zp true [31,47,55] [] 0 0 (by decide)),Xol,Xol⟩,⟨Xfx,Xvu,Xfx,Xfx⟩⟩,⟨⟨(R Xom u16 16),(R (R (zp true [14,22] [32] 0 1 (by decide)) u23 23) u87 87),(R Xom u16 16),(R Xom u16 16)⟩,⟨(R Xon u28 28),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R Xon u28 28),(R Xon u28 28)⟩,⟨Xfy,(R Xvv u16 16),Xfy,Xfy⟩,⟨Xoo,(zp false [5,39,51] [] 0 0 (by decide)),Xoo,Xoo⟩⟩,⟨⟨Xop,(zp true [7,11,62] [] 0 0 (by decide)),Xop,Xop⟩,⟨Xoq,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Xoq,Xoq⟩,⟨(R u109 Xfz 109),Xvw,(R u109 Xfz 109),(R u109 Xfz 109)⟩,⟨Xor,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Xor,Xor⟩⟩⟩,⟨⟨⟨Xos,Xvx,(R (R (zp false [18,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xos⟩,⟨(R Xot u23 23),(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),(R Xot u23 23),(R Xot u23 23)⟩,⟨Xou,(R (R Xvy u23 23) u87 87),Xou,Xou⟩,⟨(R Xov u84 84),(R (R Xvz u64 64) u128 128),(R Xov u84 84),(R Xov u84 84)⟩⟩,⟨⟨XvA,(zc 1 (by decide)),(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),XvA⟩,⟨Xow,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xow,Xow⟩,⟨XfA,(zp false [3,5] [46] 0 1 (by decide)),XfA,XfA⟩,⟨Xox,(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xox,Xox⟩⟩,⟨⟨Xoy,(R (R (zp true [22,37] [32] 0 1 (by decide)) u23 23) u87 87),Xoy,Xoy⟩,⟨(R u92 XaQ 92),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R u92 XaQ 92),(R u92 XaQ 92)⟩,⟨XfB,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),XfB,XfB⟩,⟨XfC,(zp false [6,17,51] [] 0 0 (by decide)),XfC,XfC⟩⟩,⟨⟨Xoz,(zp true [7,14,55] [] 0 0 (by decide)),Xoz,Xoz⟩,⟨(R u92 XfD 92),(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),(R u92 XfD 92),(R u92 XfD 92)⟩,⟨XoA,(zp false [18,54] [46] 0 1 (by decide)),XoA,XoA⟩,⟨XoB,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),XoB,XoB⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 41 4 (by decide)),(R (R (zp false [20,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.2.1.1.1.2.2⟩,⟨(R XoC u28 28),(zp true [11,26,41] [] 0 0 (by decide)),(R XoC u28 28),(R XoC u28 28)⟩,⟨XfE,(zp true [26,31,41] [] 0 0 (by decide)),XfE,XfE⟩,⟨XfF,(R (R XvC u64 64) u128 128),XfF,XfF⟩⟩,⟨⟨XfG,(zp true [7,28] [32] 0 0 (by decide)),XfG,XfG⟩,⟨(R (R XoD u84 84) u87 87),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R (R XoD u84 84) u87 87),(R (R XoD u84 84) u87 87)⟩,⟨XfH,XvD,XfH,XfH⟩,⟨XfI,(R XvE u16 16),XfI,XfI⟩⟩,⟨⟨XoE,(zp true [26,62] [32] 0 1 (by decide)),XoE,XoE⟩,⟨XoF,(zp true [14,31,62] [] 0 0 (by decide)),XoF,XoF⟩,⟨XfJ,(R XvF u16 16),XfJ,XfJ⟩,⟨(R u62 XoG 62),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u62 XoG 62),(R u62 XoG 62)⟩⟩,⟨⟨(R XoH u16 16),(R (R XvG u23 23) u87 87),(R XoH u16 16),(R XoH u16 16)⟩,⟨(R XfK u100 100),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R XfK u100 100),(R XfK u100 100)⟩,⟨XoI,(zp false [23,53] [46] 0 1 (by decide)),XoI,XoI⟩,⟨XfL,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),XfL,XfL⟩⟩⟩,⟨⟨⟨(R u36 XoJ 36),XvH,(zp false [23,51,54] [] 0 0 (by decide)),(R u36 XoJ 36)⟩,⟨XaR,(zp true [11,41,55] [] 0 0 (by decide)),XaR,XaR⟩,⟨XoK,(zp true [28,41,59] [] 0 0 (by decide)),XoK,XoK⟩,⟨XfM,XvI,XfM,XfM⟩⟩,⟨⟨(R XfN u87 87),(R (R (zp true [13,19] [16] 0 0 (by decide)) u78 78) u84 84),(R XfN u87 87),(R XfN u87 87)⟩,⟨XoL,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),XoL,XoL⟩,⟨XfO,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),XfO,XfO⟩,⟨XoM,(zp false [5,20,51] [] 0 0 (by decide)),XoM,XoM⟩⟩,⟨⟨XfP,(zp true [37,41] [32] 0 1 (by decide)),XfP,XfP⟩,⟨(R u30 (R XoN u26 26) 30),(R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u30 (R XoN u26 26) 30),(R u30 (R XoN u26 26) 30)⟩,⟨XfQ,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),XfQ,XfQ⟩,⟨(R XoO u64 64),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R XoO u64 64),(R XoO u64 64)⟩⟩,⟨⟨XfR,(zp true [7,28,59] [] 0 0 (by decide)),XfR,XfR⟩,⟨(R u36 XoP 36),(R (R XvJ u23 23) u87 87),(R u36 XoP 36),(R u36 XoP 36)⟩,⟨XfS,(R (R XvK u64 64) u128 128),XfS,XfS⟩,⟨XoQ,(zp false [17,20,51] [] 0 0 (by decide)),XoQ,XoQ⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 23 0 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨XfT,XvM,XfT,XfT⟩,⟨(R u36 XfU 36),(R (R XvN u23 23) u87 87),(R u36 XfU 36),(R u36 XfU 36)⟩,⟨XfV,(zp false [33,57] [40] 1 0 (by decide)),XfV,XfV⟩⟩,⟨⟨(R (R XoR u84 84) u100 100),(zb 48 4 (by decide)),(R (R XvO u64 64) u128 128),(R (R XoR u84 84) u100 100)⟩,⟨(R u30 XaS 30),(R (R (R (zp true [13,14,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R u30 XaS 30),(R u30 XaS 30)⟩,⟨XfW,(zp true [31,37,41] [] 0 0 (by decide)),XfW,XfW⟩,⟨(R XfX u126 126),XvP,(R XfX u126 126),(R XfX u126 126)⟩⟩,⟨⟨XoS,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),XoS,XoS⟩,⟨(R u90 XoT 90),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R u90 XoT 90),(R u90 XoT 90)⟩,⟨XfY,(zp false [5,30] [46] 0 1 (by decide)),XfY,XfY⟩,⟨(R u62 XoU 62),(zp false [5,23,39] [] 0 0 (by decide)),(R u62 XoU 62),(R u62 XoU 62)⟩⟩,⟨⟨XfZ,(zp true [47,62] [32] 0 1 (by decide)),XfZ,XfZ⟩,⟨Xga,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Xga,Xga⟩,⟨(R u62 XoV 62),(zp false [17,18] [40] 1 0 (by decide)),(R u62 XoV 62),(R u62 XoV 62)⟩,⟨(R Xgb u128 128),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R Xgb u128 128),(R Xgb u128 128)⟩⟩⟩,⟨⟨⟨(R u65 XoW 65),(zb 29 4 (by decide)),(R (R (zp false [17,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u65 XoW 65)⟩,⟨(R u113 XoX 113),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R u113 XoX 113),(R u113 XoX 113)⟩,⟨XoY,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u23 23) u87 87),XoY,XoY⟩,⟨Xgc,(zp false [51,54] [40] 1 0 (by decide)),Xgc,Xgc⟩⟩,⟨⟨XoZ,XvQ,(zp false [33,51,53] [] 0 0 (by decide)),XoZ⟩,⟨XaT,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),XaT,XaT⟩,⟨(R u36 Xgd 36),(zp true [37,38,55] [] 0 0 (by decide)),(R u36 Xgd 36),(R u36 Xgd 36)⟩,⟨(R Xge u87 87),(zp false [3,30,51] [] 0 0 (by decide)),(R Xge u87 87),(R Xge u87 87)⟩⟩,⟨⟨Xpa,(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),Xpa,Xpa⟩,⟨(R u92 XaU 92),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R u92 XaU 92),(R u92 XaU 92)⟩,⟨(R u43 (R u36 Xpb 36) 43),(zp false [6,23] [46] 0 1 (by decide)),(R u43 (R u36 Xpb 36) 43),(R u43 (R u36 Xpb 36) 43)⟩,⟨Xgf,(zp false [5,51,54] [] 0 0 (by decide)),Xgf,Xgf⟩⟩,⟨⟨Xgg,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Xgg,Xgg⟩,⟨Xpc,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Xpc,Xpc⟩,⟨(R (R Xgh u16 16) u64 64),(R (R XvR u64 64) u128 128),(R (R Xgh u16 16) u64 64),(R (R Xgh u16 16) u64 64)⟩,⟨Xpd,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Xpd,Xpd⟩⟩⟩,⟨⟨⟨Xpe,(zb 37 2 (by decide)),(R (R XvS u64 64) u128 128),Xpe⟩,⟨(R Xgi u87 87),(R (R XvT u23 23) u87 87),(R Xgi u87 87),(R Xgi u87 87)⟩,⟨Xgj,(R (R XvU u23 23) u87 87),Xgj,Xgj⟩,⟨Xpf,(zp false [3,5,33] [] 0 0 (by decide)),Xpf,Xpf⟩⟩,⟨⟨Xpg,XvV,Xpg,Xpg⟩,⟨XaV,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XaV,XaV⟩,⟨(R Xph u100 100),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R Xph u100 100),(R Xph u100 100)⟩,⟨(R Xpi u64 64),(zp false [5,6,23] [] 0 0 (by decide)),(R Xpi u64 64),(R Xpi u64 64)⟩⟩,⟨⟨Xpj,(R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u87 87),Xpj,Xpj⟩,⟨(R u92 (R XaW u84 84) 92),(zp true [14,26,31] [] 0 0 (by decide)),(R u92 (R XaW u84 84) 92),(R u92 (R XaW u84 84) 92)⟩,⟨Xgk,(zp false [9,30] [40] 1 0 (by decide)),Xgk,Xgk⟩,⟨(R (R Xgl u28 28) u64 64),(zp false [6,23,51] [] 0 0 (by decide)),(R (R Xgl u28 28) u64 64),(R (R Xgl u28 28) u64 64)⟩⟩,⟨⟨Xgm,(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),Xgm,Xgm⟩,⟨(R u49 Xpk 49),(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),(R u49 Xpk 49),(R u49 Xpk 49)⟩,⟨(R u49 Xgn 49),(zp false [20,33] [46] 0 1 (by decide)),(R u49 Xgn 49),(R u49 Xgn 49)⟩,⟨Xgo,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Xgo,Xgo⟩⟩⟩,⟨⟨⟨Xpl,(zb 42 3 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),Xpl⟩,⟨Xpm,(zp true [11,28,47] [] 0 0 (by decide)),Xpm,Xpm⟩,⟨Xgp,(zp true [26,38,41] [] 0 0 (by decide)),Xgp,Xgp⟩,⟨(R u62 Xpn 62),(R XvW u16 16),(R u62 Xpn 62),(R u62 Xpn 62)⟩⟩,⟨⟨Xgq,(zp true [7,62] [32] 0 1 (by decide)),Xgq,Xgq⟩,⟨(R XaX u26 26),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R XaX u26 26),(R XaX u26 26)⟩,⟨Xgr,XvX,Xgr,Xgr⟩,⟨(R Xpo u128 128),(zp false [5,17,23] [] 0 0 (by decide)),(R Xpo u128 128),(R Xpo u128 128)⟩⟩,⟨⟨(R u90 Xgs 90),(zp true [28,47] [32] 0 1 (by decide)),(R u90 Xgs 90),(R u90 Xgs 90)⟩,⟨(R Xgt u94 94),(zp true [14,41,62] [] 0 0 (by decide)),(R Xgt u94 94),(R Xgt u94 94)⟩,⟨Xgu,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Xgu,Xgu⟩,⟨Xgv,XvY,Xgv,Xgv⟩⟩,⟨⟨Xpp,(R (R XvZ u23 23) u87 87),Xpp,Xpp⟩,⟨Xgw,(zp true [21,26,41] [] 0 0 (by decide)),Xgw,Xgw⟩,⟨Xpq,(zp false [24,51] [40] 1 0 (by decide)),Xpq,Xpq⟩,⟨Xpr,(R (R (R Xwa u16 16) u64 64) u128 128),Xpr,Xpr⟩⟩⟩⟩,⟨⟨⟨⟨Xps,(zb 23 4 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),Xps⟩,⟨(R Xpt u78 78),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R Xpt u78 78),(R Xpt u78 78)⟩,⟨(R u36 Xgx 36),(R (R Xwb u23 23) u87 87),(R u36 Xgx 36),(R u36 Xgx 36)⟩,⟨Xpu,(zp false [39,51] [40] 0 0 (by decide)),Xpu,Xpu⟩⟩,⟨⟨Xwc,(zb 53 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Xwc⟩,⟨(R u30 XaY 30),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u30 XaY 30),(R u30 XaY 30)⟩,⟨(R u36 Xgy 36),(zp true [31,38,41] [] 0 0 (by decide)),(R u36 Xgy 36),(R u36 Xgy 36)⟩,⟨Xpv,(R (R Xwd u64 64) u128 128),Xpv,Xpv⟩⟩,⟨⟨Xpw,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Xpw,Xpw⟩,⟨(R u92 (R u90 XaZ 90) 92),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u92 (R u90 XaZ 90) 92),(R u92 (R u90 XaZ 90) 92)⟩,⟨Xgz,(zp false [5,53] [40] 1 0 (by decide)),Xgz,Xgz⟩,⟨(R u90 XgA 90),(R (R Xwe u64 64) u128 128),(R u90 XgA 90),(R u90 XgA 90)⟩⟩,⟨⟨XgB,(zp true [7,11,31] [] 0 0 (by decide)),XgB,XgB⟩,⟨XgC,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),XgC,XgC⟩,⟨(R (R Xpx u78 78) u126 126),Xwf,(R (R Xpx u78 78) u126 126),(R (R Xpx u78 78) u126 126)⟩,⟨XgD,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),XgD,XgD⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 31 3 (by decide)),(R (R Xwh u64 64) u128 128),bk1.1.2.1.1.2.2⟩,⟨Xpy,(zp true [11,14,41] [] 0 0 (by decide)),Xpy,Xpy⟩,⟨Xpz,(R (R Xwi u23 23) u87 87),Xpz,Xpz⟩,⟨XgE,(zp false [53,54] [40] 1 0 (by decide)),XgE,XgE⟩⟩,⟨⟨XpA,Xwj,(zp false [39,51,54] [] 0 0 (by decide)),XpA⟩,⟨Xba,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Xba,Xba⟩,⟨XpB,(zp true [38,41,62] [] 0 0 (by decide)),XpB,XpB⟩,⟨(R XgF u87 87),(R (R Xwk u64 64) u128 128),(R XgF u87 87),(R XgF u87 87)⟩⟩,⟨⟨XpC,(R (R (zp true [22,26] [32] 0 1 (by decide)) u23 23) u87 87),XpC,XpC⟩,⟨XpD,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u23 23) u87 87),XpD,XpD⟩,⟨(R u43 (R u36 XgG 36) 43),(zp false [6,33] [46] 0 1 (by decide)),(R u43 (R u36 XgG 36) 43),(R u43 (R u36 XgG 36) 43)⟩,⟨XpE,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u128 128),XpE,XpE⟩⟩,⟨⟨XpF,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),XpF,XpF⟩,⟨(R XgH u87 87),(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),(R XgH u87 87),(R XgH u87 87)⟩,⟨XpG,(zp false [18,33] [40] 1 0 (by decide)),XpG,XpG⟩,⟨XpH,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),XpH,XpH⟩⟩⟩,⟨⟨⟨XpI,Xwl,(zp false [20,33,51] [] 0 0 (by decide)),XpI⟩,⟨XgI,(R (R (zp true [11,22,41] [] 0 0 (by decide)) u23 23) u87 87),XgI,XgI⟩,⟨XpJ,(R (R Xwm u23 23) u87 87),XpJ,XpJ⟩,⟨XpK,(zp false [3,6,23] [] 0 0 (by decide)),XpK,XpK⟩⟩,⟨⟨(R XgJ u78 78),Xwn,(R XgJ u78 78),(R XgJ u78 78)⟩,⟨(R XpL u23 23),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R XpL u23 23),(R XpL u23 23)⟩,⟨(R u109 XgK 109),(zp false [3,18] [40] 1 0 (by decide)),(R u109 XgK 109),(R u109 XgK 109)⟩,⟨(R XpM u64 64),Xwo,(R XpM u64 64),(R XpM u64 64)⟩⟩,⟨⟨XgL,(zp true [26,28] [16] 1 0 (by decide)),XgL,XgL⟩,⟨(R u30 XgM 30),(zp true [14,28,31] [] 0 0 (by decide)),(R u30 XgM 30),(R u30 XgM 30)⟩,⟨XgN,(zp false [9,53] [40] 1 0 (by decide)),XgN,XgN⟩,⟨(R u92 XgO 92),(R (R Xwp u64 64) u128 128),(R u92 XgO 92),(R u92 XgO 92)⟩⟩,⟨⟨(R u30 XpN 30),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R u30 XpN 30),(R u30 XpN 30)⟩,⟨XgP,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),XgP,XgP⟩,⟨XpO,(zp false [20,57] [46] 0 1 (by decide)),XpO,XpO⟩,⟨XgQ,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),XgQ,XgQ⟩⟩⟩,⟨⟨⟨XpP,Xwq,Xwr,XpP⟩,⟨(R Xbb u87 87),Xws,(R Xbb u87 87),(R Xbb u87 87)⟩,⟨XgR,(zp true [28,31,37] [] 0 0 (by decide)),XgR,XgR⟩,⟨XgS,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),XgS,XgS⟩⟩,⟨⟨XgT,(zp true [11,28] [32] 0 1 (by decide)),XgT,XgT⟩,⟨(R u90 Xbc 90),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R u90 Xbc 90),(R u90 Xbc 90)⟩,⟨XpQ,(zp false [3,57] [40] 1 0 (by decide)),XpQ,XpQ⟩,⟨(R XgU u128 128),Xwt,(R XgU u128 128),(R XgU u128 128)⟩⟩,⟨⟨(R u90 XgV 90),(zp true [31,37] [32] 0 1 (by decide)),(R u90 XgV 90),(R u90 XgV 90)⟩,⟨(R u62 (R u30 XpR 30) 62),(R (R (R (zp true [19,21,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u62 (R u30 XpR 30) 62),(R u62 (R u30 XpR 30) 62)⟩,⟨XgW,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),XgW,XgW⟩,⟨(R u62 (R u30 XpS 30) 62),(zp false [9,51,57] [] 0 0 (by decide)),(R u62 (R u30 XpS 30) 62),(R u62 (R u30 XpS 30) 62)⟩⟩,⟨⟨XgX,(R (R Xwu u23 23) u87 87),XgX,XgX⟩,⟨XgY,(zp true [21,37,47] [] 0 0 (by decide)),XgY,XgY⟩,⟨XgZ,(R (R (zp false [24,63] [40] 1 0 (by decide)) u64 64) u128 128),XgZ,XgZ⟩,⟨Xha,Xwv,Xha,Xha⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,Xwx,(zp false [17,39,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R Xhb u78 78),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R Xhb u78 78),(R Xhb u78 78)⟩,⟨XpT,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u23 23) u87 87),XpT,XpT⟩,⟨Xhc,(zp false [39,53] [46] 0 1 (by decide)),Xhc,Xhc⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 53 5 (by decide)),(R (R (zp false [30,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.2.2.1.2.2.2⟩,⟨(R u30 Xbd 30),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u30 Xbd 30),(R u30 Xbd 30)⟩,⟨(R u36 XpU 36),Xwz,(R u36 XpU 36),(R u36 XpU 36)⟩,⟨(R XpV u23 23),(zp false [3,20,53] [] 0 0 (by decide)),(R XpV u23 23),(R XpV u23 23)⟩⟩,⟨⟨(R XpW u16 16),(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),(R XpW u16 16),(R XpW u16 16)⟩,⟨Xbe,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Xbe,Xbe⟩,⟨Xhd,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u128 128),Xhd,Xhd⟩,⟨(R u90 Xhe 90),(zp false [5,33,51] [] 0 0 (by decide)),(R u90 Xhe 90),(R u90 Xhe 90)⟩⟩,⟨⟨(R Xhf u28 28),(zp true [7,11,47] [] 0 0 (by decide)),(R Xhf u28 28),(R Xhf u28 28)⟩,⟨Xhg,(R (zp true [19,28,37] [] 0 0 (by decide)) u84 84),Xhg,Xhg⟩,⟨(R u45 Xhh 45),(zp false [17,33] [40] 1 0 (by decide)),(R u45 Xhh 45),(R u45 Xhh 45)⟩,⟨Xct,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Xct,Xct⟩⟩⟩,⟨⟨⟨XpX,(zb 35 0 (by decide)),(zp false [18,51,57] [] 0 0 (by decide)),XpX⟩,⟨(R Xhi u84 84),(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),(R Xhi u84 84),(R Xhi u84 84)⟩,⟨XpY,(R (R XwA u23 23) u87 87),XpY,XpY⟩,⟨Xhj,(R (R (zp false [53,63] [40] 1 0 (by decide)) u64 64) u128 128),Xhj,Xhj⟩⟩,⟨⟨XwB,XwC,(R (R (zp false [39,54,63] [] 0 0 (by decide)) u64 64) u128 128),XwB⟩,⟨(R Xbf u94 94),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Xbf u94 94),(R Xbf u94 94)⟩,⟨Xhk,(zp true [41,55,59] [] 0 0 (by decide)),Xhk,Xhk⟩,⟨XpZ,XwD,XpZ,XpZ⟩⟩,⟨⟨Xhl,(R (R (zp true [22,31] [16] 1 0 (by decide)) u23 23) u87 87),Xhl,Xhl⟩,⟨(R u92 (R u90 Xbg 90) 92),(R (R (zp true [14,22,37] [] 0 0 (by decide)) u23 23) u87 87),(R u92 (R u90 Xbg 90) 92),(R u92 (R u90 Xbg 90) 92)⟩,⟨Xhm,(zp false [6,57] [40] 1 0 (by decide)),Xhm,Xhm⟩,⟨Xhn,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),Xhn,Xhn⟩⟩,⟨⟨Xho,(R (R XwE u23 23) u87 87),Xho,Xho⟩,⟨(R u30 Xhp 30),(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),(R u30 Xhp 30),(R u30 Xhp 30)⟩,⟨(R Xhq u128 128),XwF,(R Xhq u128 128),(R Xhq u128 128)⟩,⟨Xhr,(R (R (R XwG u16 16) u64 64) u128 128),Xhr,Xhr⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,XwI,(zp false [20,39,54] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Xbh,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u23 23) u87 87),Xbh,Xbh⟩,⟨Xhs,(zp true [26,28,62] [] 0 0 (by decide)),Xhs,Xhs⟩,⟨Xht,XwJ,Xht,Xht⟩⟩,⟨⟨(R Xhu u78 78),(R (R (zp true [7,22] [32] 0 1 (by decide)) u23 23) u87 87),(R Xhu u78 78),(R Xhu u78 78)⟩,⟨Xbi,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Xbi,Xbi⟩,⟨Xhv,XwK,Xhv,Xhv⟩,⟨Xhw,(R XwL u16 16),Xhw,Xhw⟩⟩,⟨⟨Xhx,(zp true [26,55] [32] 0 1 (by decide)),Xhx,Xhx⟩,⟨Xhy,XwM,Xhy,Xhy⟩,⟨Xhz,(R (R (zp false [9,63] [40] 1 0 (by decide)) u64 64) u128 128),Xhz,Xhz⟩,⟨XhA,(R XwN u16 16),XhA,XhA⟩⟩,⟨⟨XhB,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u23 23) u87 87),XhB,XhB⟩,⟨XhC,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u23 23) u87 87),XhC,XhC⟩,⟨Xqa,(zp false [23,39] [46] 0 1 (by decide)),Xqa,Xqa⟩,⟨Xqb,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Xqb,Xqb⟩⟩⟩,⟨⟨⟨Xqc,XwO,(zp false [23,39,54] [] 0 0 (by decide)),Xqc⟩,⟨Xbj,(zp true [11,38,41] [] 0 0 (by decide)),Xbj,Xbj⟩,⟨XhD,(zp true [28,31,59] [] 0 0 (by decide)),XhD,XhD⟩,⟨XhE,(zp false [3,17,20] [] 0 0 (by decide)),XhE,XhE⟩⟩,⟨⟨Xqd,(zp true [11,41] [32] 0 1 (by decide)),Xqd,Xqd⟩,⟨(R u90 Xbk 90),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R u90 Xbk 90),(R u90 Xbk 90)⟩,⟨Xqe,(zp false [5,9] [40] 1 0 (by decide)),Xqe,Xqe⟩,⟨Xqf,XwP,Xqf,Xqf⟩⟩,⟨⟨XhF,(zp true [31,55] [16] 1 0 (by decide)),XhF,XhF⟩,⟨(R u62 (R u30 Xqg 30) 62),(R (R (R (zp true [19,22,37] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u62 (R u30 Xqg 30) 62),(R u62 (R u30 Xqg 30) 62)⟩,⟨Xqh,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Xqh,Xqh⟩,⟨XhG,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),XhG,XhG⟩⟩,⟨⟨XhH,(zp true [7,28,41] [] 0 0 (by decide)),XhH,XhH⟩,⟨(R u36 Xqi 36),(zp true [21,41,62] [] 0 0 (by decide)),(R u36 Xqi 36),(R u36 Xqi 36)⟩,⟨XhI,(zp false [30,54] [40] 1 0 (by decide)),XhI,XhI⟩,⟨Xqj,(R (R (zp false [17,18,63] [] 0 0 (by decide)) u64 64) u128 128),Xqj,Xqj⟩⟩⟩⟩,⟨⟨⟨⟨Xqk,XwQ,XwR,Xqk⟩,⟨(R u49 Xql 49),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R u49 Xql 49),(R u49 Xql 49)⟩,⟨Xqm,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u23 23) u87 87),Xqm,Xqm⟩,⟨Xqn,(R (R (zp false [39,63] [40] 1 0 (by decide)) u64 64) u128 128),Xqn,Xqn⟩⟩,⟨⟨bk65.2.2.1.2.1.1,XwT,(zp false [33,39,51] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Xbl,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Xbl,Xbl⟩,⟨Xqo,(zp true [31,47,62] [] 0 0 (by decide)),Xqo,Xqo⟩,⟨XhJ,(zp false [3,23,57] [] 0 0 (by decide)),XhJ,XhJ⟩⟩,⟨⟨Xqp,(zp true [14,31] [16] 1 0 (by decide)),Xqp,Xqp⟩,⟨(R Xbm u28 28),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R Xbm u28 28),(R Xbm u28 28)⟩,⟨XhK,(zp false [6,17] [40] 1 0 (by decide)),XhK,XhK⟩,⟨Xqq,(zp false [5,39,53] [] 0 0 (by decide)),Xqq,Xqq⟩⟩,⟨⟨Xqr,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Xqr,Xqr⟩,⟨XhL,(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),XhL,XhL⟩,⟨(R u109 XhM 109),(zp false [17,53] [40] 1 0 (by decide)),(R u109 XhM 109),(R u109 XhM 109)⟩,⟨Xdi,(R XwU u16 16),Xdi,Xdi⟩⟩⟩,⟨⟨⟨Xqs,(zb 35 4 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),Xqs⟩,⟨(R (R XhN u84 84) u87 87),(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),(R (R XhN u84 84) u87 87),(R (R XhN u84 84) u87 87)⟩,⟨Xqt,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u23 23) u87 87),Xqt,Xqt⟩,⟨(R (R XhO u84 84) u100 100),(R (R XwV u64 64) u128 128),(R (R XhO u84 84) u100 100),(R (R XhO u84 84) u100 100)⟩⟩,⟨⟨XwW,(zb 61 1 (by decide)),(R (R (zp false [51,57,63] [] 0 0 (by decide)) u64 64) u128 128),XwW⟩,⟨Xbn,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xbn,Xbn⟩,⟨(R Xqu u100 100),(zp false [3,6] [40] 1 0 (by decide)),(R Xqu u100 100),(R Xqu u100 100)⟩,⟨Xqv,(R (R (zp false [3,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xqv,Xqv⟩⟩,⟨⟨Xqw,(R (R (zp true [22,38] [32] 0 1 (by decide)) u23 23) u87 87),Xqw,Xqw⟩,⟨(R u92 (R u90 Xbo 90) 92),(R (R XwX u23 23) u87 87),(R u92 (R u90 Xbo 90) 92),(R u92 (R u90 Xbo 90) 92)⟩,⟨(R Xqx u100 100),(zp false [9,17] [40] 1 0 (by decide)),(R Xqx u100 100),(R Xqx u100 100)⟩,⟨(R Xqy u64 64),(zp false [6,20,39] [] 0 0 (by decide)),(R Xqy u64 64),(R Xqy u64 64)⟩⟩,⟨⟨Xqz,(zp true [7,14,59] [] 0 0 (by decide)),Xqz,Xqz⟩,⟨XqA,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),XqA,XqA⟩,⟨XqB,(zp false [18,57] [40] 1 0 (by decide)),XqB,XqB⟩,⟨XqC,(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),XqC,XqC⟩⟩⟩,⟨⟨⟨XqD,(zb 41 5 (by decide)),(R (R XwY u64 64) u128 128),XqD⟩,⟨XqE,(zp true [11,28,31] [] 0 0 (by decide)),XqE,XqE⟩,⟨XhP,(zp true [26,31,47] [] 0 0 (by decide)),XhP,XhP⟩,⟨XhQ,(R XwZ u16 16),XhQ,XhQ⟩⟩,⟨⟨XqF,(zp true [7,31] [16] 1 0 (by decide)),XqF,XqF⟩,⟨(R (R Xbp u84 84) u87 87),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R (R Xbp u84 84) u87 87),(R (R Xbp u84 84) u87 87)⟩,⟨XqG,(zp false [3,33] [40] 1 0 (by decide)),XqG,XqG⟩,⟨XhR,(R Xxa u16 16),XhR,XhR⟩⟩,⟨⟨XhS,(zp true [28,31] [16] 1 0 (by decide)),XhS,XhS⟩,⟨XqH,(zp true [14,38,41] [] 0 0 (by decide)),XqH,XqH⟩,⟨XqI,(R Xxb u16 16),XqI,XqI⟩,⟨XhT,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),XhT,XhT⟩⟩,⟨⟨(R XhU u16 16),(R (R Xxc u23 23) u87 87),(R XhU u16 16),(R XhU u16 16)⟩,⟨(R XhV u100 100),(R (R (zp true [21,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R XhV u100 100),(R XhV u100 100)⟩,⟨XqJ,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u128 128),XqJ,XqJ⟩,⟨XhW,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),XhW,XhW⟩⟩⟩,⟨⟨⟨XqK,Xae,(R (R Xxd u64 64) u128 128),XqK⟩,⟨(R u30 Xbq 30),(zp true [11,41,59] [] 0 0 (by decide)),(R u30 Xbq 30),(R u30 Xbq 30)⟩,⟨XqL,(zp true [28,47,55] [] 0 0 (by decide)),XqL,XqL⟩,⟨XhX,Xxe,XhX,XhX⟩⟩,⟨⟨(R XqM u87 87),(R (R (zp true [13,19] [32] 0 0 (by decide)) u78 78) u84 84),(R XqM u87 87),(R XqM u87 87)⟩,⟨Xbr,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Xbr,Xbr⟩,⟨(R u43 XhY 43),(zp false [5,17] [46] 0 1 (by decide)),(R u43 XhY 43),(R u43 XhY 43)⟩,⟨XhZ,Xxf,XhZ,XhZ⟩⟩,⟨⟨Xia,(zp true [37,62] [32] 0 1 (by decide)),Xia,Xia⟩,⟨Xib,(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Xib,Xib⟩,⟨(R u62 XqN 62),(R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u62 XqN 62),(R u62 XqN 62)⟩,⟨(R Xic u64 64),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R Xic u64 64),(R Xic u64 64)⟩⟩,⟨⟨Xid,(zp true [7,31,37] [] 0 0 (by decide)),Xid,Xid⟩,⟨(R u36 XqO 36),(R (R Xxg u23 23) u87 87),(R u36 XqO 36),(R u36 XqO 36)⟩,⟨Xie,(zp false [33,39] [40] 1 0 (by decide)),Xie,Xie⟩,⟨XqP,Xxh,XqP,XqP⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 23 1 (by decide)),Xxj,bk1.1.1.2.1.2.1⟩,⟨Xif,(zp true [7,47,55] [] 0 0 (by decide)),Xif,Xif⟩,⟨(R u36 Xig 36),(R (R Xxk u23 23) u87 87),(R u36 Xig 36),(R u36 Xig 36)⟩,⟨Xih,(zp false [33,57] [46] 0 1 (by decide)),Xih,Xih⟩⟩,⟨⟨(R (R XqQ u84 84) u100 100),Xxl,(R (R Xxm u64 64) u128 128),(R (R XqQ u84 84) u100 100)⟩,⟨Xbs,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Xbs,Xbs⟩,⟨XqR,(zp true [31,37,47] [] 0 0 (by decide)),XqR,XqR⟩,⟨(R Xii u126 126),Xxn,(R Xii u126 126),(R Xii u126 126)⟩⟩,⟨⟨XqS,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),XqS,XqS⟩,⟨(R u90 XqT 90),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u90 XqT 90),(R u90 XqT 90)⟩,⟨Xij,(zp false [5,33] [40] 1 0 (by decide)),Xij,Xij⟩,⟨(R u62 XqU 62),(zp false [5,23,51] [] 0 0 (by decide)),(R u62 XqU 62),(R u62 XqU 62)⟩⟩,⟨⟨Xik,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Xik,Xik⟩,⟨Xil,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),Xil,Xil⟩,⟨Xim,Xxo,Xim,Xim⟩,⟨(R Xin u128 128),(R (R (R Xxp u16 16) u64 64) u128 128),(R Xin u128 128),(R Xin u128 128)⟩⟩⟩,⟨⟨⟨Xxq,Xbt,(R (R (zp false [17,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xxq⟩,⟨Xio,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u23 23) u87 87),Xio,Xio⟩,⟨Xip,(R (R Xxr u23 23) u87 87),Xip,Xip⟩,⟨XqV,(zp false [51,57] [40] 1 0 (by decide)),XqV,XqV⟩⟩,⟨⟨XqW,(zb 55 4 (by decide)),(R (R (zp false [33,51,63] [] 0 0 (by decide)) u64 64) u128 128),XqW⟩,⟨XqX,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),XqX,XqX⟩,⟨XqY,(zp true [37,47,55] [] 0 0 (by decide)),XqY,XqY⟩,⟨(R Xiq u87 87),(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xiq u87 87),(R Xiq u87 87)⟩⟩,⟨⟨XqZ,(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),XqZ,XqZ⟩,⟨(R u92 Xra 92),(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),(R u92 Xra 92),(R u92 Xra 92)⟩,⟨Xir,(zp false [6,24] [40] 1 0 (by decide)),Xir,Xir⟩,⟨Xrb,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xrb,Xrb⟩⟩,⟨⟨(R u92 Xis 92),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u92 Xis 92),(R u92 Xis 92)⟩,⟨(R Xit u87 87),(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),(R Xit u87 87),(R Xit u87 87)⟩,⟨(R (R Xrc u16 16) u64 64),Xxs,(R (R Xrc u16 16) u64 64),(R (R Xrc u16 16) u64 64)⟩,⟨Xrd,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Xrd,Xrd⟩⟩⟩,⟨⟨⟨Xre,Xxt,(R (R (zp false [20,24,63] [] 0 0 (by decide)) u64 64) u128 128),Xre⟩,⟨Xiu,(R (R Xxu u23 23) u87 87),Xiu,Xiu⟩,⟨Xiv,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u23 23) u87 87),Xiv,Xiv⟩,⟨Xiw,(zp false [3,5,51] [] 0 0 (by decide)),Xiw,Xiw⟩⟩,⟨⟨Xix,Xxv,Xix,Xix⟩,⟨Xbu,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xbu,Xbu⟩,⟨(R u45 Xiy 45),(R Xxw u16 16),(R u45 Xiy 45),(R u45 Xiy 45)⟩,⟨(R Xrf u64 64),(zp false [5,6,39] [] 0 0 (by decide)),(R Xrf u64 64),(R Xrf u64 64)⟩⟩,⟨⟨Xrg,(R (R (zp true [22,55] [32] 0 1 (by decide)) u23 23) u87 87),Xrg,Xrg⟩,⟨Xiz,(zp true [14,26,41] [] 0 0 (by decide)),Xiz,Xiz⟩,⟨XiA,(zp false [9,33] [40] 1 0 (by decide)),XiA,XiA⟩,⟨(R (R XiB u28 28) u64 64),(R (R Xxx u64 64) u128 128),(R (R XiB u28 28) u64 64),(R (R XiB u28 28) u64 64)⟩⟩,⟨⟨XiC,(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),XiC,XiC⟩,⟨(R u113 Xrh 113),(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),(R u113 Xrh 113),(R u113 Xrh 113)⟩,⟨XiD,(zp false [20,39] [46] 0 1 (by decide)),XiD,XiD⟩,⟨XiE,(R (R (R Xxy u16 16) u64 64) u128 128),XiE,XiE⟩⟩⟩,⟨⟨⟨Xri,(zb 42 4 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),Xri⟩,⟨Xbv,(zp true [11,28,55] [] 0 0 (by decide)),Xbv,Xbv⟩,⟨XiF,(zp true [26,41,47] [] 0 0 (by decide)),XiF,XiF⟩,⟨(R u62 Xrj 62),(R Xxz u16 16),(R u62 Xrj 62),(R u62 Xrj 62)⟩⟩,⟨⟨Xrk,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Xrk,Xrk⟩,⟨(R Xrl u26 26),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R Xrl u26 26),(R Xrl u26 26)⟩,⟨XiG,(zp false [3,53] [40] 1 0 (by decide)),XiG,XiG⟩,⟨Xrm,(zp false [5,17,33] [] 0 0 (by decide)),Xrm,Xrm⟩⟩,⟨⟨(R u90 XiH 90),(zp true [28,55] [16] 1 0 (by decide)),(R u90 XiH 90),(R u90 XiH 90)⟩,⟨(R XiI u94 94),(zp true [14,47,55] [] 0 0 (by decide)),(R XiI u94 94),(R XiI u94 94)⟩,⟨Xrn,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Xrn,Xrn⟩,⟨XiJ,(R (R XxA u64 64) u128 128),XiJ,XiJ⟩⟩,⟨⟨XiK,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u23 23) u87 87),XiK,XiK⟩,⟨(R u43 (R u36 XiL 36) 43),(zp true [21,26,59] [] 0 0 (by decide)),(R u43 (R u36 XiL 36) 43),(R u43 (R u36 XiL 36) 43)⟩,⟨Xro,(zp false [24,53] [40] 1 0 (by decide)),Xro,Xro⟩,⟨Xrp,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xrp,Xrp⟩⟩⟩⟩,⟨⟨⟨⟨Xrq,XxB,(R (R (zp false [17,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xrq⟩,⟨(R XiM u78 78),(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R XiM u78 78),(R XiM u78 78)⟩,⟨Xrr,(R (R (zp true [22,28,38] [] 0 0 (by decide)) u23 23) u87 87),Xrr,Xrr⟩,⟨Xrs,(zp false [39,51] [40] 1 0 (by decide)),Xrs,Xrs⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 53 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R u30 Xbw 30),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u30 Xbw 30),(R u30 Xbw 30)⟩,⟨Xrt,(zp true [31,38,47] [] 0 0 (by decide)),Xrt,Xrt⟩,⟨Xru,(zp false [3,20,23] [] 0 0 (by decide)),Xru,Xru⟩⟩,⟨⟨Xrv,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Xrv,Xrv⟩,⟨(R u92 (R u90 Xbx 90) 92),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u92 (R u90 Xbx 90) 92),(R u92 (R u90 Xbx 90) 92)⟩,⟨Xrw,(zp false [5,54] [46] 0 1 (by decide)),Xrw,Xrw⟩,⟨(R u90 XiN 90),(zp false [5,30,39] [] 0 0 (by decide)),(R u90 XiN 90),(R u90 XiN 90)⟩⟩,⟨⟨(R (R XiO u16 16) u28 28),(zp true [7,11,37] [] 0 0 (by decide)),(R (R XiO u16 16) u28 28),(R (R XiO u16 16) u28 28)⟩,⟨XiP,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),XiP,XiP⟩,⟨(R u45 XiQ 45),(zp false [17,24] [40] 1 0 (by decide)),(R u45 XiQ 45),(R u45 XiQ 45)⟩,⟨Xrx,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Xrx,Xrx⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,XxE,(R (R (zp false [18,30,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.1.2.2.1.2.1⟩,⟨(R XiR u26 26),(zp true [11,14,47] [] 0 0 (by decide)),(R XiR u26 26),(R XiR u26 26)⟩,⟨Xry,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u23 23) u87 87),Xry,Xry⟩,⟨(R u36 XiS 36),(zp false [53,54] [46] 0 1 (by decide)),(R u36 XiS 36),(R u36 XiS 36)⟩⟩,⟨⟨Xrz,XxF,(R (R (zp false [39,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xrz⟩,⟨(R Xby u94 94),(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Xby u94 94),(R Xby u94 94)⟩,⟨XiT,(zp true [38,47,55] [] 0 0 (by decide)),XiT,XiT⟩,⟨XrA,(zp false [3,39,51] [] 0 0 (by decide)),XrA,XrA⟩⟩,⟨⟨XiU,(R (R (zp true [22,28] [16] 1 0 (by decide)) u23 23) u87 87),XiU,XiU⟩,⟨Xbz,(R (R XxG u23 23) u87 87),Xbz,Xbz⟩,⟨XiV,(zp false [6,39] [46] 0 1 (by decide)),XiV,XiV⟩,⟨XiW,(R (R XxH u64 64) u128 128),XiW,XiW⟩⟩,⟨⟨(R u92 XrB 92),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u92 XrB 92),(R u92 XrB 92)⟩,⟨(R XiX u87 87),(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),(R XiX u87 87),(R XiX u87 87)⟩,⟨XiY,(zp false [18,33] [46] 0 1 (by decide)),XiY,XiY⟩,⟨XrC,(R XxI u16 16),XrC,XrC⟩⟩⟩,⟨⟨⟨XrD,XxJ,(R (R XxK u64 64) u128 128),XrD⟩,⟨XiZ,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u23 23) u87 87),XiZ,XiZ⟩,⟨XrE,(zp true [26,28,31] [] 0 0 (by decide)),XrE,XrE⟩,⟨Xja,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),Xja,Xja⟩⟩,⟨⟨(R Xjb u78 78),XxL,(R Xjb u78 78),(R Xjb u78 78)⟩,⟨XrF,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),XrF,XrF⟩,⟨(R u109 Xjc 109),(zp false [3,18] [46] 0 1 (by decide)),(R u109 Xjc 109),(R u109 Xjc 109)⟩,⟨Xjd,XxM,Xjd,Xjd⟩⟩,⟨⟨Xje,(zp true [26,31] [32] 0 1 (by decide)),Xje,Xje⟩,⟨(R u30 Xjf 30),(zp true [14,28,59] [] 0 0 (by decide)),(R u30 Xjf 30),(R u30 Xjf 30)⟩,⟨Xjg,(zp false [9,53] [46] 0 1 (by decide)),Xjg,Xjg⟩,⟨(R u92 XrG 92),(zp false [6,51,53] [] 0 0 (by decide)),(R u92 XrG 92),(R u92 XrG 92)⟩⟩,⟨⟨(R u30 Xjh 30),(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),(R u30 Xjh 30),(R u30 Xjh 30)⟩,⟨(R u36 Xji 36),(R (R (zp true [21,22,26] [] 0 0 (by decide)) u23 23) u87 87),(R u36 Xji 36),(R u36 Xji 36)⟩,⟨XrH,(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u128 128),XrH,XrH⟩,⟨XrI,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),XrI,XrI⟩⟩⟩,⟨⟨⟨XrJ,(zb 44 3 (by decide)),(R (R XxN u64 64) u128 128),XrJ⟩,⟨(R XbA u87 87),XxO,(R XbA u87 87),(R XbA u87 87)⟩,⟨XrK,(zp true [28,31,38] [] 0 0 (by decide)),XrK,XrK⟩,⟨(R u62 XrL 62),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u62 XrL 62),(R u62 XrL 62)⟩⟩,⟨⟨Xjj,(zp true [11,31] [16] 1 0 (by decide)),Xjj,Xjj⟩,⟨(R u90 XbB 90),(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),(R u90 XbB 90),(R u90 XbB 90)⟩,⟨Xjk,(R (R (zp false [3,63] [40] 1 0 (by decide)) u64 64) u128 128),Xjk,Xjk⟩,⟨Xjl,(R (R XxP u64 64) u128 128),Xjl,Xjl⟩⟩,⟨⟨(R u90 Xjm 90),(zp true [31,38] [16] 1 0 (by decide)),(R u90 Xjm 90),(R u90 Xjm 90)⟩,⟨(R u30 Xjn 30),(R (R (R (zp true [19,22,26] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u30 Xjn 30),(R u30 Xjn 30)⟩,⟨(R u109 Xjo 109),(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),(R u109 Xjo 109),(R u109 Xjo 109)⟩,⟨(R u62 (R u30 XrM 30) 62),(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u62 (R u30 XrM 30) 62),(R u62 (R u30 XrM 30) 62)⟩⟩,⟨⟨Xjp,(zp true [7,26,31] [] 0 0 (by decide)),Xjp,Xjp⟩,⟨XrN,(zp true [21,38,41] [] 0 0 (by decide)),XrN,XrN⟩,⟨Xjq,(R (R XxQ u64 64) u128 128),Xjq,Xjq⟩,⟨XrO,(zp false [17,18,39] [] 0 0 (by decide)),XrO,XrO⟩⟩⟩⟩,⟨⟨⟨⟨XrP,(zb 24 4 (by decide)),(zp false [17,39,54] [] 0 0 (by decide)),XrP⟩,⟨(R u49 XrQ 49),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u49 XrQ 49),(R u49 XrQ 49)⟩,⟨Xjr,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u23 23) u87 87),Xjr,Xjr⟩,⟨Xjs,(zp false [39,54] [46] 0 1 (by decide)),Xjs,Xjs⟩⟩,⟨⟨XrR,(zb 54 0 (by decide)),(R (R (zp false [30,51,63] [] 0 0 (by decide)) u64 64) u128 128),XrR⟩,⟨XbC,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),XbC,XbC⟩,⟨(R u36 Xjt 36),(zp true [31,41,59] [] 0 0 (by decide)),(R u36 Xjt 36),(R u36 Xjt 36)⟩,⟨Xju,XxR,Xju,Xju⟩⟩,⟨⟨(R XrS u16 16),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R XrS u16 16),(R XrS u16 16)⟩,⟨XrT,(R (R (R (zp true [14,19,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),XrT,XrT⟩,⟨Xjv,(R (R XxS u64 64) u128 128),Xjv,Xjv⟩,⟨(R u90 Xjw 90),XxT,(R u90 Xjw 90),(R u90 Xjw 90)⟩⟩,⟨⟨(R (R Xjx u16 16) u28 28),(zp true [7,11,55] [] 0 0 (by decide)),(R (R Xjx u16 16) u28 28),(R (R Xjx u16 16) u28 28)⟩,⟨Xjy,(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),Xjy,Xjy⟩,⟨(R u109 Xjz 109),(zp false [17,39] [40] 1 0 (by decide)),(R u109 Xjz 109),(R u109 Xjz 109)⟩,⟨XrU,(R (R (R XxU u16 16) u64 64) u128 128),XrU,XrU⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,XxW,(R (R (zp false [18,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.1.2.2.2.1.1⟩,⟨(R XrV u23 23),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R XrV u23 23),(R XrV u23 23)⟩,⟨XrW,(R (R XxX u23 23) u87 87),XrW,XrW⟩,⟨XjA,(R (R XxY u64 64) u128 128),XjA,XjA⟩⟩,⟨⟨XxZ,Xya,Xyb,XxZ⟩,⟨(R XbD u94 94),(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),(R XbD u94 94),(R XbD u94 94)⟩,⟨XjB,(zp true [41,55,62] [] 0 0 (by decide)),XjB,XjB⟩,⟨XrX,(zp false [3,51,54] [] 0 0 (by decide)),XrX,XrX⟩⟩,⟨⟨XjC,(R (R (zp true [22,31] [32] 0 0 (by decide)) u23 23) u87 87),XjC,XjC⟩,⟨(R u92 XrY 92),(R (R Xyc u23 23) u87 87),(R u92 XrY 92),(R u92 XrY 92)⟩,⟨XjD,(R (R (zp false [6,63] [40] 1 0 (by decide)) u64 64) u128 128),XjD,XjD⟩,⟨XjE,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),XjE,XjE⟩⟩,⟨⟨XrZ,(zp true [7,14,26] [] 0 0 (by decide)),XrZ,XrZ⟩,⟨(R (R (R XjF u16 16) u28 28) u64 64),(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),(R (R (R XjF u16 16) u28 28) u64 64),(R (R (R XjF u16 16) u28 28) u64 64)⟩,⟨(R XjG u128 128),(zp false [18,53] [40] 1 0 (by decide)),(R XjG u128 128),(R XjG u128 128)⟩,⟨Xsa,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Xsa,Xsa⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 2 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨XbE,(zp true [11,26,28] [] 0 0 (by decide)),XbE,XbE⟩,⟨XjH,(zp true [26,31,37] [] 0 0 (by decide)),XjH,XjH⟩,⟨XjI,Xye,XjI,XjI⟩⟩,⟨⟨(R XjJ u78 78),(zp true [7,28] [16] 0 0 (by decide)),(R XjJ u78 78),(R XjJ u78 78)⟩,⟨XbF,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),XbF,XbF⟩,⟨XjK,(zp false [3,24] [40] 1 0 (by decide)),XjK,XjK⟩,⟨XjL,(R Xyf u16 16),XjL,XjL⟩⟩,⟨⟨XjM,(zp true [26,59] [16] 1 0 (by decide)),XjM,XjM⟩,⟨XjN,Xyg,XjN,XjN⟩,⟨XjO,(R (R Xyh u64 64) u128 128),XjO,XjO⟩,⟨(R u62 Xsb 62),(R Xyi u16 16),(R u62 Xsb 62),(R u62 Xsb 62)⟩⟩,⟨⟨(R XjP u16 16),(zp true [7,21,26] [] 0 0 (by decide)),(R XjP u16 16),(R XjP u16 16)⟩,⟨Xsc,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u23 23) u87 87),Xsc,Xsc⟩,⟨Xsd,Xyj,Xsd,Xsd⟩,⟨XjQ,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),XjQ,XjQ⟩⟩⟩,⟨⟨⟨(R u36 Xse 36),Xyk,(R (R Xyl u64 64) u128 128),(R u36 Xse 36)⟩,⟨Xsf,(zp true [11,38,62] [] 0 0 (by decide)),Xsf,Xsf⟩,⟨XjR,(zp true [28,31,62] [] 0 0 (by decide)),XjR,XjR⟩,⟨XjS,Xym,XjS,XjS⟩⟩,⟨⟨(R XjT u87 87),(zp true [11,55] [32] 0 1 (by decide)),(R XjT u87 87),(R XjT u87 87)⟩,⟨Xsg,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Xsg,Xsg⟩,⟨XjU,(zp false [5,9] [46] 0 1 (by decide)),XjU,XjU⟩,⟨Xsh,(zp false [5,20,30] [] 0 0 (by decide)),Xsh,Xsh⟩⟩,⟨⟨XjV,(zp true [31,62] [32] 0 1 (by decide)),XjV,XjV⟩,⟨(R u62 (R u30 Xsi 30) 62),(R (R (R (zp true [19,22,38] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u62 (R u30 Xsi 30) 62),(R u62 (R u30 Xsi 30) 62)⟩,⟨(R u62 Xsj 62),(R Xyn u16 16),(R u62 Xsj 62),(R u62 Xsj 62)⟩,⟨(R XjW u64 64),(R Xyo u16 16),(R XjW u64 64),(R XjW u64 64)⟩⟩,⟨⟨Xsk,(zp true [7,28,47] [] 0 0 (by decide)),Xsk,Xsk⟩,⟨(R u36 XjX 36),(zp true [21,47,55] [] 0 0 (by decide)),(R u36 XjX 36),(R u36 XjX 36)⟩,⟨Xsl,(zp false [30,54] [46] 0 1 (by decide)),Xsl,Xsl⟩,⟨Xsm,Xyp,Xsm,Xsm⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,Xyr,(zp false [17,51,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u113 Xsn 113),(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),(R u113 Xsn 113),(R u113 Xsn 113)⟩,⟨Xso,(R (R Xys u23 23) u87 87),Xso,Xso⟩,⟨XjY,(R (R (zp false [39,63] [46] 0 1 (by decide)) u64 64) u128 128),XjY,XjY⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 55 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨XbG,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84),XbG,XbG⟩,⟨Xsp,(zp true [31,55,59] [] 0 0 (by decide)),Xsp,Xsp⟩,⟨XjZ,(R (R Xyu u64 64) u128 128),XjZ,XjZ⟩⟩,⟨⟨Xka,(R (R (R (zp true [19,22] [16] 1 0 (by decide)) u23 23) u84 84) u87 87),Xka,Xka⟩,⟨(R u92 XbH 92),(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),(R u92 XbH 92),(R u92 XbH 92)⟩,⟨(R u43 (R u36 Xkb 36) 43),(zp false [6,17] [46] 0 1 (by decide)),(R u43 (R u36 Xkb 36) 43),(R u43 (R u36 Xkb 36) 43)⟩,⟨Xkc,(zp false [5,39,54] [] 0 0 (by decide)),Xkc,Xkc⟩⟩,⟨⟨Xsq,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Xsq,Xsq⟩,⟨Xkd,(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),Xkd,Xkd⟩,⟨Xsr,(zp false [17,53] [46] 0 1 (by decide)),Xsr,Xsr⟩,⟨Xbt,(R Xyv u16 16),Xbt,Xbt⟩⟩⟩,⟨⟨⟨Xss,Xyw,(zp false [20,23,39] [] 0 0 (by decide)),Xss⟩,⟨(R (R Xke u84 84) u87 87),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R (R Xke u84 84) u87 87),(R (R Xke u84 84) u87 87)⟩,⟨Xst,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u23 23) u87 87),Xst,Xst⟩,⟨(R (R Xsu u84 84) u100 100),(zp false [3,5,6] [] 0 0 (by decide)),(R (R Xsu u84 84) u100 100),(R (R Xsu u84 84) u100 100)⟩⟩,⟨⟨Xyx,Xyy,(R (R (zp false [53,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xyx⟩,⟨Xsv,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xsv,Xsv⟩,⟨(R Xsw u100 100),(zp false [3,6] [46] 0 1 (by decide)),(R Xsw u100 100),(R Xsw u100 100)⟩,⟨Xsx,(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xsx,Xsx⟩⟩,⟨⟨Xkf,(R (R (zp true [22,41] [16] 0 0 (by decide)) u23 23) u87 87),Xkf,Xkf⟩,⟨(R u92 (R u90 XbI 90) 92),(R (R (zp true [14,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R u92 (R u90 XbI 90) 92),(R u92 (R u90 XbI 90) 92)⟩,⟨Xsy,(zp false [9,18] [40] 1 0 (by decide)),Xsy,Xsy⟩,⟨(R (R Xsz u28 28) u64 64),(zp false [6,20,51] [] 0 0 (by decide)),(R (R Xsz u28 28) u64 64),(R (R Xsz u28 28) u64 64)⟩⟩,⟨⟨Xkg,(zp true [7,14,62] [] 0 0 (by decide)),Xkg,Xkg⟩,⟨(R u92 Xkh 92),(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),(R u92 Xkh 92),(R u92 Xkh 92)⟩,⟨XsA,(R (R (zp false [18,63] [40] 1 0 (by decide)) u64 64) u128 128),XsA,XsA⟩,⟨XsB,(R (R (R Xyz u16 16) u64 64) u128 128),XsB,XsB⟩⟩⟩,⟨⟨⟨XsC,XyA,(R (R XyB u64 64) u128 128),XsC⟩,⟨(R XsD u23 23),(zp true [11,28,37] [] 0 0 (by decide)),(R XsD u23 23),(R XsD u23 23)⟩,⟨Xki,(zp true [26,31,55] [] 0 0 (by decide)),Xki,Xki⟩,⟨Xkj,(R XyC u16 16),Xkj,Xkj⟩⟩,⟨⟨XsE,(zp true [7,31] [32] 0 1 (by decide)),XsE,XsE⟩,⟨(R XsF u87 87),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R XsF u87 87),(R XsF u87 87)⟩,⟨XsG,(zp false [3,39] [40] 1 0 (by decide)),XsG,XsG⟩,⟨Xkk,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Xkk,Xkk⟩⟩,⟨⟨XsH,(zp true [28,31] [32] 0 1 (by decide)),XsH,XsH⟩,⟨(R Xkl u94 94),(zp true [14,41,47] [] 0 0 (by decide)),(R Xkl u94 94),(R Xkl u94 94)⟩,⟨Xkm,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Xkm,Xkm⟩,⟨Xkn,(R (R (R XyD u16 16) u64 64) u128 128),Xkn,Xkn⟩⟩,⟨⟨XsI,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u23 23) u87 87),XsI,XsI⟩,⟨(R Xko u100 100),(R (R (zp true [21,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R Xko u100 100),(R Xko u100 100)⟩,⟨XsJ,(R (R XyE u64 64) u128 128),XsJ,XsJ⟩,⟨Xkp,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Xkp,Xkp⟩⟩⟩,⟨⟨⟨XsK,XyF,(zp false [23,53,54] [] 0 0 (by decide)),XsK⟩,⟨XsL,(zp true [11,41,62] [] 0 0 (by decide)),XsL,XsL⟩,⟨Xkq,(zp true [28,47,59] [] 0 0 (by decide)),Xkq,Xkq⟩,⟨Xkr,(zp false [3,17,54] [] 0 0 (by decide)),Xkr,Xkr⟩⟩,⟨⟨Xks,(R (R (R (zp true [13,22] [16] 0 0 (by decide)) u23 23) u78 78) u87 87),Xks,Xks⟩,⟨(R u92 (R u90 XbJ 90) 92),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u92 (R u90 XbJ 90) 92),(R u92 (R u90 XbJ 90) 92)⟩,⟨Xkt,(zp false [5,18] [46] 0 1 (by decide)),Xkt,Xkt⟩,⟨Xku,(R (R XyG u64 64) u128 128),Xku,Xku⟩⟩,⟨⟨XsM,(zp true [41,47] [32] 0 1 (by decide)),XsM,XsM⟩,⟨XsN,(R (R (R (zp true [19,22,59] [] 0 0 (by decide)) u23 23) u84 84) u87 87),XsN,XsN⟩,⟨XsO,(R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u128 128),XsO,XsO⟩,⟨Xkv,(R XyH u16 16),Xkv,Xkv⟩⟩,⟨⟨Xkw,(zp true [7,31,38] [] 0 0 (by decide)),Xkw,Xkw⟩,⟨(R u36 XsP 36),(R (R XyI u23 23) u87 87),(R u36 XsP 36),(R u36 XsP 36)⟩,⟨Xkx,(zp false [33,51] [40] 1 0 (by decide)),Xkx,Xkx⟩,⟨XsQ,(R (R XyJ u64 64) u128 128),XsQ,XsQ⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=branch1part0) (a:=branch1tab0) (depth:=6) (init4 good) branch1check0) branch1part1 branch1check1)
  · have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
    have u17 := (R (R (R (R (zp true [22,61] [16] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126)
    have u81 := (R (R (R (R (zp true [22,61] [16] 1 0 (by decide)) u23 23) u62 62) u87 87) u126 126)
    have u33 := (R (R (R (R (zp true [22,61] [32] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126)
    have u97 := (R (R (R (R (zp true [22,61] [32] 0 1 (by decide)) u23 23) u62 62) u87 87) u126 126)
    have u14 := (R (R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u23 23) u62 62) u78 78) u87 87) u126 126)
    have u20 := (R (R (R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u23 23) u62 62) u84 84) u87 87) u126 126)
    have good : Claims4 f s12729 := ⟨⟨⟨⟨⟨Xps,Xiz,(R XbO u126 126),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126)⟩,⟨XgT,(R u36 Xcm 36),XiJ,(R XvW u16 16)⟩,⟨Xcd,XfY,(zb 48 3 (by decide)),(R Xyv u16 16)⟩,⟨Xbs,Xfd,(R (R Xyc u23 23) u87 87),Xbs⟩⟩,⟨⟨Xlm,(R u30 (R u14 (zu 29 0 [31,21,13] (by decide)) 14) 30),(R XeC u87 87),XwK⟩,⟨XiU,XdD,Xel,(R (R Xyu u64 64) u128 128)⟩,⟨Xdo,(R u43 (R u36 XgG 36) 43),Xtw,Xxh⟩,⟨(R Xby u94 94),XdS,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Xby u94 94)⟩⟩,⟨⟨(R u36 (R u20 Xms 20) 36),XbX,XhZ,Xwf⟩,⟨(R u90 XiH 90),(R u36 Xgy 36),XxB,(R (R XxP u64 64) u128 128)⟩,⟨(R u90 XcT 90),Xfj,(R (R XtC u23 23) u87 87),Xwr⟩,⟨(R (R Xbp u84 84) u87 87),Xea,(R (R (R (R (zp true [22,28,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R (R Xbp u84 84) u87 87)⟩⟩,⟨⟨XqW,XhC,Xhn,(R (R XvK u64 64) u128 128)⟩,⟨(R (R XiO u16 16) u28 28),Xhv,XxJ,(R XwN u16 16)⟩,⟨(R u20 XbE 20),(R u45 (R u14 (zu 45 0 [44,41,13] (by decide)) 14) 45),(R (R Xtv u23 23) u87 87),(R u20 XbE 20)⟩,⟨Xbe,Xja,(R (R XvU u23 23) u87 87),Xbe⟩⟩⟩,⟨⟨⟨Xme,Xfi,(R Xcn u126 126),(R (R (zp true [37,55,61] [] 0 0 (by decide)) u62 62) u126 126)⟩,⟨(R XjT u87 87),Xjr,(R Xic u64 64),Xvp⟩,⟨XcF,XeT,(zb 57 0 (by decide)),(R (R (R XwG u16 16) u64 64) u128 128)⟩,⟨Xak,(R u49 (R (R Xgn u17 17) u33 33) 49),(R (R Xtc u23 23) u87 87),Xak⟩⟩,⟨⟨XqD,Xga,Xjd,(R (R XtS u64 64) u128 128)⟩,⟨Xdz,(zu 38 0 [39,36,54] (by decide)),XeM,Xwo⟩,⟨Xid,Xhm,(R (R Xto u23 23) u87 87),(R (R XuI u64 64) u128 128)⟩,⟨(R XbD u94 94),XbM,(R (R XvJ u23 23) u87 87),(R XbD u94 94)⟩⟩,⟨⟨(R Xky u84 84),(R XgH u87 87),(R u90 XiN 90),(R (R XvR u64 64) u128 128)⟩,⟨(R Xdm u78 78),XiT,Xyr,Xur⟩,⟨(R (R (R Xke u81 81) u84 84) u87 87),XfJ,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Xxd u64 64) u128 128)⟩,⟨(R u90 Xbc 90),(R u20 XgE 20),(R (R Xxr u23 23) u87 87),(R u90 Xbc 90)⟩⟩,⟨⟨(R u14 XnV 14),(R (R Xko u97 97) u100 100),(R (R Xgl u28 28) u64 64),(R (R XwV u64 64) u128 128)⟩,⟨(R (R Xjx u16 16) u28 28),Xen,XyA,(R (R Xtg u64 64) u128 128)⟩,⟨(R (R XaF u81 81) u87 87),Xez,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R XaF u81 81) u87 87)⟩,⟨(R u92 XaB 92),XjI,(R (R Xwm u23 23) u87 87),(R u92 XaB 92)⟩⟩⟩,⟨⟨⟨XpX,(R Xkl u94 94),Xfx,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126)⟩,⟨XbP,Xip,(R Xin u128 128),(R (R XsU u64 64) u128 128)⟩,⟨XhB,Xfy,XtH,(R (R (R XtP u16 16) u64 64) u128 128)⟩,⟨(R u30 Xat 30),Xdg,Xvm,(R u30 Xat 30)⟩⟩,⟨⟨Xpl,XgC,XfI,(R (R Xyh u64 64) u128 128)⟩,⟨XgL,Xdj,XjQ,(R XwL u16 16)⟩,⟨Xif,Xcb,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),XuO⟩,⟨(R u20 XaC 20),XcO,(R (R XvN u23 23) u87 87),(R u20 XaC 20)⟩⟩,⟨⟨(R (R Xla u84 84) u100 100),(R (R (R XjF u16 16) u28 28) u64 64),(R Xdt u126 126),(R (R Xtd u64 64) u128 128)⟩,⟨XdQ,Xdy,Xaa,XxT⟩,⟨(R u20 Xiu 20),XcM,XvM,(R (R Xxm u64 64) u128 128)⟩,⟨(R Xbr u81 81),XjA,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87),(R Xbr u81 81)⟩⟩,⟨⟨(R Xjb u78 78),(R u43 (R u36 XiL 36) 43),XhA,Xvj⟩,⟨(R u92 Xis 92),Xdl,Xwq,(R Xul u16 16)⟩,⟨(R (R XaN u81 81) u87 87),(R u45 Xhh 45),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R XaN u81 81) u87 87)⟩,⟨(R u92 (R u90 XaK 90) 92),Xkj,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 (R u90 XaK 90) 92)⟩⟩⟩,⟨⟨⟨XkK,(R XiI u94 94),Xeb,(R Xxw u16 16)⟩,⟨Xka,Xiv,Xas,Xvb⟩,⟨XiK,Xed,Xam,(R (R (R XtD u16 16) u64 64) u128 128)⟩,⟨Xad,bk49.1.2.2.1.1,(zp true [14,37,59] [] 0 0 (by decide)),Xad⟩⟩,⟨⟨XpP,Xjy,(R XcJ u128 128),(R XtT u16 16)⟩,⟨Xhx,Xkq,Xkp,(R Xxa u16 16)⟩,⟨XeR,XeK,(R (R Xxc u23 23) u87 87),(R (R XxK u64 64) u128 128)⟩,⟨XaM,Xdq,(R (R XuJ u23 23) u87 87),XaM⟩⟩,⟨⟨Xok,(R (R Xce u94 94) u128 128),Xcy,(R (R XxQ u64 64) u128 128)⟩,⟨XfZ,(R u109 XgK 109),Xux,(R (R XuT u64 64) u128 128)⟩,⟨(R u20 XiZ 20),Xdn,XuP,Xyb⟩,⟨(R u92 (R u90 XaZ 90) 92),(R (R Xei u84 84) u100 100),(R (R Xuc u23 23) u87 87),(R u92 (R u90 XaZ 90) 92)⟩⟩,⟨⟨XdF,(R u36 XbL 36),Xkn,(R XwZ u16 16)⟩,⟨Xho,(R u43 XhY 43),XvH,(R (R (R Xxp u16 16) u64 64) u128 128)⟩,⟨(R u30 Xbq 30),(R u109 XhM 109),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u30 Xbq 30)⟩,⟨(R u92 (R u90 XbI 90) 92),XjS,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u92 (R u90 XbI 90) 92)⟩⟩⟩⟩,⟨⟨⟨⟨Xrq,(R u30 XgM 30),(R XdV u126 126),Xwz⟩,⟨Xjj,(R u36 Xeu 36),XhG,(R Xxz u16 16)⟩,⟨Xek,Xij,Xxl,(R XsX u16 16)⟩,⟨(R u30 Xai 30),(R Xhq u128 128),(R (R Xue u23 23) u87 87),(R u30 Xai 30)⟩⟩,⟨⟨Xnu,Xib,(R XgF u87 87),XvD⟩,⟨XcY,XfE,Xgo,(R (R Xwk u64 64) u128 128)⟩,⟨Xft,XiV,XuV,(R (R XyJ u64 64) u128 128)⟩,⟨(R Xan u94 94),XfS,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Xan u94 94)⟩⟩,⟨⟨(R u36 (R u20 XoJ 20) 36),Xeg,Xku,Xvd⟩,⟨(R u90 XcK 90),(R u36 Xjt 36),Xwx,XwP⟩,⟨(R u90 XeX 90),Xhz,(R (R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R (R XxN u64 64) u128 128)⟩,⟨(R (R Xah u84 84) u87 87),Xgc,(R (R XtV u23 23) u87 87),(R (R Xah u84 84) u87 87)⟩⟩,⟨⟨Xnn,XdL,XjE,(R (R XuQ u64 64) u128 128)⟩,⟨(R XcQ u16 16),XjK,Xvi,(R Xyi u16 16)⟩,⟨(R u20 Xaw 20),(R u45 (R u14 (zu 45 0 [44,37,13] (by decide)) 14) 45),(R (R XtL u23 23) u87 87),(R u20 Xaw 20)⟩,⟨(R Xau u28 28),Xdb,(R (R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R Xau u28 28)⟩⟩⟩,⟨⟨⟨Xqk,Xhy,Xew,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126)⟩,⟨(R XdO u87 87),Xdp,Xkv,Xym⟩,⟨(R u30 (R u14 Xjh 14) 30),Xhd,XuR,(R (R (R Xyz u16 16) u64 64) u128 128)⟩,⟨(R u30 XaH 30),XiD,(zp true [14,26,59] [] 0 0 (by decide)),(R u30 XaH 30)⟩⟩,⟨⟨XsC,Xil,Xhw,(R (R XxS u64 64) u128 128)⟩,⟨Xkf,Xgp,XgQ,XxM⟩,⟨Xkw,XjD,XuL,Xvs⟩,⟨Xav,XdU,(R (R Xxg u23 23) u87 87),Xav⟩⟩,⟨⟨(R XmD u100 100),(R XiX u87 87),(R u90 XeU 90),Xxs⟩,⟨Xfr,XcW,Xtq,Xtn⟩,⟨(R (R (R XbY u81 81) u84 84) u87 87),Xkm,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),XsT⟩,⟨(R u90 XbB 90),(R u36 (R u20 XiS 20) 36),(R (R Xtr u23 23) u87 87),(R u90 XbB 90)⟩⟩,⟨⟨Xix,(R (R Xcj u97 97) u100 100),(R (R XiB u28 28) u64 64),(R XsZ u16 16)⟩,⟨(R (R Xdu u16 16) u28 28),Xgr,XuB,XvY⟩,⟨(R (R Xbb u81 81) u87 87),(R u45 XiQ 45),Xws,(R (R Xbb u81 81) u87 87)⟩,⟨(R u92 XaU 92),XdE,(R (R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R u92 XaU 92)⟩⟩⟩,⟨⟨⟨Xos,(R Xcg u94 94),XhJ,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u62 62) u126 126)⟩,⟨XdW,XcU,(R Xcr u128 128),XvP⟩,⟨(R XjP u16 16),XhK,Xvf,(R (R (R Xti u16 16) u64 64) u128 128)⟩,⟨XaP,Xfn,XwM,XaP⟩⟩,⟨⟨Xri,XiP,XhR,(R XvF u16 16)⟩,⟨Xje,Xfp,XdN,(R Xyf u16 16)⟩,⟨Xcl,Xej,(R (R XwE u23 23) u87 87),(R (R Xwh u64 64) u128 128)⟩,⟨(R u20 XaV 20),XeS,(R (R Xxk u23 23) u87 87),(R u20 XaV 20)⟩⟩,⟨⟨(R (R Xng u84 84) u100 100),(R u92 XdB 92),Xkc,Xyj⟩,⟨XfP,XfA,XxW,(R (R XtX u64 64) u128 128)⟩,⟨(R u20 XcB 20),XeP,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Xvt u64 64) u128 128)⟩,⟨(R u92 (R u90 XbJ 90) 92),(R Xdx u100 100),(R (R XwA u23 23) u87 87),(R u92 (R u90 XbJ 90) 92)⟩⟩,⟨⟨(R Xff u78 78),XgY,bk45.2.2.2.2.2.2,XwJ⟩,⟨(R u92 Xcz 92),XjU,Xvo,(R XyH u16 16)⟩,⟨Xbj,(R u109 Xjz 109),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Xbj⟩,⟨(R u92 (R u90 Xbg 90) 92),Xem,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 (R u90 Xbg 90) 92)⟩⟩⟩,⟨⟨⟨XmO,XcL,(R Xge u87 87),Xtx⟩,⟨Xec,XeI,Xbt,XxR⟩,⟨XeQ,Xir,Xyy,Xwv⟩,⟨XaA,XgZ,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),XaA⟩⟩,⟨⟨XrJ,Xdv,(R XeN u128 128),(R Xyn u16 16)⟩,⟨(R u14 XjM 14),(R u36 XbN 36),Xck,(R (R (R Xtf u16 16) u64 64) u128 128)⟩,⟨(R Xhb u78 78),XgN,(R (R Xth u23 23) u87 87),Xuh⟩,⟨Xbi,Xfw,(R (R Xwb u23 23) u87 87),Xbi⟩⟩,⟨⟨XkD,XgP,XeF,(zp false [30,33] [46] 0 1 (by decide))⟩,⟨Xik,(R u109 Xjc 109),Xxt,(R (R XxH u64 64) u128 128)⟩,⟨(R u20 Xap 20),Xfs,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u20 Xap 20)⟩,⟨(R u92 (R u90 Xbx 90) 92),Xiw,(R (R Xvy u23 23) u87 87),(R u92 (R u90 Xbx 90) 92)⟩⟩,⟨⟨XfG,(R u36 XdT 36),Xci,(R XyC u16 16)⟩,⟨(R u45 (R u14 (zu 12 0 [13,14,44] (by decide)) 14) 45),Xkt,Xae,(R (R (R XxU u16 16) u64 64) u128 128)⟩,⟨Xab,(R (R Xgh u16 16) u64 64),(R (R XxG u23 23) u87 87),Xab⟩,⟨(R u92 (R u90 Xag 90) 92),XfM,Xuq,(R u92 (R u90 Xag 90) 92)⟩⟩⟩⟩,⟨⟨⟨⟨XlF,(R u30 Xjf 30),(R XfX u126 126),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126)⟩,⟨Xdk,(R u36 Xgx 36),(R XjW u64 64),(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16)⟩,⟨Xgm,Xex,XwT,(R (R (R Xuw u16 16) u64 64) u128 128)⟩,⟨(R u30 XaY 30),(R XjG u128 128),(R (R XwX u23 23) u87 87),(R u30 XaY 30)⟩⟩,⟨⟨XpI,XbR,XcX,XuD⟩,⟨Xhl,XhP,XiE,XwD⟩,⟨XhH,XcZ,Xwn,Xxj⟩,⟨(R XaJ u94 94),Xie,(R (R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R XaJ u94 94)⟩⟩,⟨⟨XqK,(R Xit u87 87),(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26) u62 62),XtZ⟩,⟨(R u90 XgV 90),(R u36 Xgd 36),Xvr,Xxf⟩,⟨(R (R Xhi u81 81) u84 84),XjO,(R (R Xwu u23 23) u87 87),(R (R Xyl u64 64) u128 128)⟩,⟨(R (R XaX u17 17) u26 26),Xcs,(R (R Xys u23 23) u87 87),(R (R XaX u17 17) u26 26)⟩⟩,⟨⟨(R u14 XpA 14),(R (R XfK u97 97) u100 100),XfC,(R (R XxY u64 64) u128 128)⟩,⟨(R (R XeV u16 16) u28 28),XdG,XwI,(R Xuj u16 16)⟩,⟨Xbv,Xim,(R (R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Xbv⟩,⟨(R Xbm u28 28),Xfe,(R (R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R Xbm u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 XoW 65) u81 81) u97 97),XjN,XcP,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126)⟩,⟨(R XfN u87 87),Xfv,XbS,XvI⟩,⟨(R u30 (R u14 Xdf 14) 30),Xjv,Xwj,(R (R (R Xxy u16 16) u64 64) u128 128)⟩,⟨(R u30 Xbd 30),XcG,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u30 Xbd 30)⟩⟩,⟨⟨XkQ,Xcp,XjL,(R Xvv u16 16)⟩,⟨Xca,XiF,Xdh,(R (R XtN u64 64) u128 128)⟩,⟨XbK,XdA,Xvc,XwR⟩,⟨(R u20 Xbn 20),XfV,(R (R XyI u23 23) u87 87),(R u20 Xbn 20)⟩⟩,⟨⟨(R (R XoR u84 84) u100 100),Xfc,(R u90 Xhe 90),(zp false [18,30] [46] 0 1 (by decide))⟩,⟨XhF,Xhk,XuN,XuK⟩,⟨(R (R Xeh u81 81) u84 84),Xch,(zp true [7,37,59] [] 0 0 (by decide)),(R (R Xup u64 64) u128 128)⟩,⟨(R u90 XaO 90),(R u36 (R u20 XcV 20) 36),(R (R Xwi u23 23) u87 87),(R u90 XaO 90)⟩⟩,⟨⟨XcC,(R Xeq u97 97),(R u92 XgO 92),(R XuU u16 16)⟩,⟨(R u92 Xef 92),XiG,Xtz,(R (R XxA u64 64) u128 128)⟩,⟨(R (R XbA u81 81) u87 87),(R u45 XcS 45),XxO,(R (R XbA u81 81) u87 87)⟩,⟨Xbz,XfF,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Xbz⟩⟩⟩,⟨⟨⟨Xqs,(R Xeo u94 94),XjZ,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u62 62) u126 126)⟩,⟨(R (zl 7 0 [6,5,3,15,23] (by decide)) u16 16),XeY,(R XeA u128 128),Xxn⟩,⟨(R XdK u16 16),(R u43 (R u36 Xkb 36) 43),XwC,(R XuG u16 16)⟩,⟨Xbl,XdM,Xyg,Xbl⟩⟩,⟨⟨Xlv,XcR,Xkk,(R Xxb u16 16)⟩,⟨bk1.2.2.2.2.1.1,XhD,XfL,(R Xui u16 16)⟩,⟨(R Xet u78 78),Xgk,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Xuy⟩,⟨Xbu,Xhc,(R (R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Xbu⟩⟩,⟨⟨XrR,(R u92 XfD 92),Xee,(R (R (zp false [23,63] [40] 0 0 (by decide)) u64 64) u128 128)⟩,⟨Xia,(R u45 Xiy 45),Xvx,(zp false [5,53,54] [] 0 0 (by decide))⟩,⟨(R u20 XeH 20),XgW,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),XuS⟩,⟨(R u92 (R u90 Xac 90) 92),(R (R XhO u84 84) u100 100),(R (R XxX u23 23) u87 87),(R u92 (R u90 Xac 90) 92)⟩⟩,⟨⟨(R Xhu u78 78),(R (R Xfu u97 97) u100 100),bk45.2.2.2.2.2.1,Xye⟩,⟨(R u92 XeG 92),XdP,XwO,(R XsV u16 16)⟩,⟨(R u30 Xay 30),(R u109 Xdw 109),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u30 Xay 30)⟩,⟨(R u92 XaQ 92),XgS,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u92 XaQ 92)⟩⟩⟩,⟨⟨⟨Xpe,(R u30 (R u14 XeO 14) 30),(R Xiq u87 87),XuW⟩,⟨Xcw,Xhs,Xaa,XtW⟩,⟨XgX,Xcx,XvV,XtU⟩,⟨XaT,Xjq,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),XaT⟩⟩,⟨⟨(R u20 Xqc 20),XhL,(R XgU u128 128),(R (R (R Xus u16 16) u64 64) u128 128)⟩,⟨(R u14 XhS 14),XfW,Xes,XuE⟩,⟨Xio,Xjg,(R (R XuF u23 23) u87 87),(R (R XwY u64 64) u128 128)⟩,⟨XbF,XjY,(R (R XtE u23 23) u87 87),XbF⟩⟩,⟨⟨XmL,(R u36 Xji 36),XiW,(zp false [30,51] [46] 0 1 (by decide))⟩,⟨Xco,Xdc,Xtu,(R (R Xxx u64 64) u128 128)⟩,⟨(R u20 XaL 20),(R u45 (R u14 (zu 45 0 [44,47,13] (by decide)) 14) 45),(R (R XvT u23 23) u87 87),(R u20 XaL 20)⟩,⟨(R u90 Xal 90),bk49.2.2.1.2.2.2,(R (R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R u90 Xal 90)⟩⟩,⟨⟨Xgq,(R u36 XfU 36),Xep,(R Xte u16 16)⟩,⟨(R u45 (R u14 (zu 12 0 [13,28,44] (by decide)) 14) 45),XbQ,XyF,(R Xua u16 16)⟩,⟨(R u30 Xaz 30),XiY,(R (R XtJ u23 23) u87 87),(R u30 Xaz 30)⟩,⟨(R u92 XaD 92),XhX,Xtm,(R u92 XaD 92)⟩⟩⟩⟩,⟨⟨⟨⟨XrP,(R u30 Xdd 30),(R Xii u126 126),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126)⟩,⟨(R Xfq u87 87),XcN,(R XdR u64 64),(R (R (R XtR u16 16) u64 64) u128 128)⟩,⟨XiC,Xgz,XvQ,(R XxI u16 16)⟩,⟨(R u30 Xbw 30),(R XdC u128 128),(R (R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R u30 Xbw 30)⟩⟩,⟨⟨XrD,XdZ,(R XeJ u64 64),XvX⟩,⟨XjC,Xki,XcH,(R (R Xtb u64 64) u128 128)⟩,⟨XfR,XeZ,XxL,Xtk⟩,⟨(R Xbf u94 94),Xkx,(R (R Xum u23 23) u87 87),(R Xbf u94 94)⟩⟩,⟨⟨XsK,(R XcA u87 87),(R u90 XgA 90),Xvw⟩,⟨(R u90 Xjm 90),Xcu,XwQ,(R (R XyG u64 64) u128 128)⟩,⟨(R (R (R XhN u81 81) u84 84) u87 87),XdJ,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Xuk⟩,⟨(R (R XaG u17 17) u26 26),(R u36 XeB 36),(R (R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R (R XaG u17 17) u26 26)⟩⟩,⟨⟨(R u14 Xrz 14),(R (R XhV u97 97) u100 100),(R (R Xcc u28 28) u64 64),(R (R Xvz u64 64) u128 128)⟩,⟨(R Xhf u28 28),XfH,Xug,(R (R (R XyD u16 16) u64 64) u128 128)⟩,⟨Xaj,Xcq,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Xaj⟩,⟨(R u92 XbH 92),Xht,(R (R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R u92 XbH 92)⟩⟩⟩,⟨⟨⟨XlL,XdI,Xju,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u62 62) u126 126)⟩,⟨Xks,(R XbT u97 97),(R Xgb u128 128),Xxe⟩,⟨(R (R u14 Xfl 14) u16 16),(R u107 Xds 107),XxF,(R Xty u16 16)⟩,⟨XbC,XeL,XtO,XbC⟩⟩,⟨⟨XmW,Xey,XdH,(zp false [9,30] [46] 0 1 (by decide))⟩,⟨XcE,XgR,Xfo,(R Xvl u16 16)⟩,⟨XfT,XfB,XtY,(R (R Xuv u64 64) u128 128)⟩,⟨(R u20 Xaf 20),Xih,(R (R Xuo u23 23) u87 87),(R u20 Xaf 20)⟩⟩,⟨⟨(R (R XqQ u84 84) u100 100),(R u30 Xhp 30),(R u90 Xjw 90),XwF⟩,⟨XjV,XjB,XxE,(R (R Xwe u64 64) u128 128)⟩,⟨(R (R Xgi u81 81) u87 87),Xgu,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R XvO u64 64) u128 128)⟩,⟨(R u90 Xbk 90),Xhj,(R (R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R u90 Xbk 90)⟩⟩,⟨⟨(R XgJ u78 78),Xgw,(R Xfk u128 128),(R XtM u16 16)⟩,⟨Xgg,Xjk,XuX,(R Xyo u16 16)⟩,⟨(R Xar u81 81),(R u45 XeW 45),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Xar u81 81)⟩,⟨(R u92 (R u90 Xao 90) 92),XhQ,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 (R u90 Xao 90) 92)⟩⟩⟩,⟨⟨⟨Xss,(R Xgt u94 94),XbV,(R XuA u16 16)⟩,⟨(R Xdr u16 16),Xgj,XgD,(R (R Xwd u64 64) u128 128)⟩,⟨(R XhU u16 16),XbW,Xya,(R (R (R Xwa u16 16) u64 64) u128 128)⟩,⟨XbG,(R u113 (R (R Xer u81 81) u97 97) 113),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),XbG⟩⟩,⟨⟨XnE,Xhg,Xcf,(R XtB u16 16)⟩,⟨Xfh,XjR,XhW,(R XvE u16 16)⟩,⟨(R XiM u78 78),XiA,(R (R XvG u23 23) u87 87),(R (R XvS u64 64) u128 128)⟩,⟨Xaq,Xjs,(R (R Xtl u23 23) u87 87),Xaq⟩⟩,⟨⟨Xmg,(R u92 Xkh 92),Xgf,(R (R XyE u64 64) u128 128)⟩,⟨XdY,(R u109 XcD 109),Xyw,Xtt⟩,⟨(R u20 XgI 20),(R u109 Xjo 109),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),XtI⟩,⟨(R u92 (R u90 XaE 90) 92),(R (R XbZ u84 84) u100 100),(R (R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R u92 (R u90 XaE 90) 92)⟩⟩,⟨⟨(R XjJ u78 78),(R u36 XjX 36),XhT,(R (R XvC u64 64) u128 128)⟩,⟨Xfb,XfO,Xyk,(R Xut u16 16)⟩,⟨XaR,(R u109 Xfz 109),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),XaR⟩,⟨(R u92 (R u90 Xbo 90) 92),XhE,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 (R u90 Xbo 90) 92)⟩⟩⟩,⟨⟨⟨Xre,(R u30 (R u14 Xjn 14) 30),(R Xcv u87 87),Xvk⟩,⟨XeD,XjH,Xhr,Xvu⟩,⟨Xjp,(R u43 (R u36 XeE 36) 43),Xxv,Xyp⟩,⟨Xba,XhI,XtA,Xba⟩⟩,⟨⟨(R u36 Xse 36),Xkd,Xjl,Xxo⟩,⟨(R u90 Xgs 90),(R u36 Xev 36),Xha,Xwt⟩,⟨(R (R XiR u17 17) u26 26),(R u45 Xde 45),(R (R XvZ u23 23) u87 87),(R (R XyB u64 64) u128 128)⟩,⟨(R (R Xax u84 84) u87 87),XbU,(R (R XuZ u23 23) u87 87),(R (R Xax u84 84) u87 87)⟩⟩,⟨⟨XoZ,Xfm,Xfa,(zp false [30,57] [46] 0 1 (by decide))⟩,⟨XgB,Xfg,Xwl,(R (R Xwp u64 64) u128 128)⟩,⟨(R u20 Xbh 20),XfQ,(R (R Xxu u23 23) u87 87),(R u20 Xbh 20)⟩,⟨(R (R u90 XaI 90) u94 94),bk49.2.2.1.2.2.1,(R (R XsY u23 23) u87 87),(R (R u90 XaI 90) u94 94)⟩⟩,⟨⟨XcI,(R u36 Xig 36),Xgv,(R XuC u16 16)⟩,⟨Xkg,XdX,XsS,(R XwU u16 16)⟩,⟨(R u30 XaS 30),(R Xda u128 128),(R (R Xvg u23 23) u87 87),(R u30 XaS 30)⟩,⟨(R u92 (R XaW u84 84) 92),Xkr,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 (R XaW u84 84) 92)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p12729 ok12729)
