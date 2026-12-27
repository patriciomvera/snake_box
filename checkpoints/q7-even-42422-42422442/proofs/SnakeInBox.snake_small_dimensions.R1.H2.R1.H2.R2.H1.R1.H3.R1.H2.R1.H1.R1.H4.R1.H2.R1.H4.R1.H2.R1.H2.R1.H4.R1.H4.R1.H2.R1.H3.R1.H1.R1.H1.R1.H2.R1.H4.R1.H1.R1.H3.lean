import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s31030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523833459) (lf 1098975076840013872) (lf 57349)) (node (lf 10551960982613777367054) (lf 1144021518340046878) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 1117002666804314140) (lf 1630403) (lf 1630403)) (node (lf 8389369933) (lf 130856850292846) (lf 8389369933) (lf 8389369933))) (node (node (lf 9740205143287027277828) (lf 3358995) (lf 9003074050948594499626) (lf 9740205143287027277828)) (node (lf 127555161342088) (lf 1008918479804039244) (lf 127555161342088) (lf 127555161342088)) (node (lf 8634004080183119200394) (lf 109963377180726) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443613413) (lf 8781289765007005958152) (lf 16443613413) (lf 16443613413))) (node (node (lf 927828394321764490) (lf 3457359) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852171315) (lf 7600977371862391160848) (lf 7852171315) (lf 7852171315)) (node (lf 114912858317001) (lf 900818889842688052) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057823949) (lf 8560027917512914272268) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235091) (lf 3441021) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126004372998078618) (lf 9150539907251877609496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728711) (lf 1144050653250683000) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 8781587005880947834894) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597587) (lf 14093884494345342271550) (lf 1098992669026058320) (lf 1597587)) (node (lf 106113677910161) (lf 15033983072) (lf 106113677910161) (lf 106113677910161)) (node (lf 7822338331541218279556) (lf 1080987063388209180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 950357389318963242) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3440927) (lf 9002947953457562779696) (lf 1138699)) (node (lf 352269) (lf 136350381604984) (lf 352269) (lf 352269)) (node (lf 130306155323533) (lf 136351925076026) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257831) (lf 8707655911099364409352) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605750796) (lf 3375457) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134152566751380) (lf 810731499300290584) (lf 134152566751380) (lf 134152566751380)) (node (lf 132506252353737) (lf 7822284280641524072506) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 6567833600744187363340) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691241495) (lf 878301992559493136) (lf 3691241495) (lf 3691241495)) (node (lf 532509) (lf 86869740339228) (lf 532509) (lf 532509)) (node (lf 8120967257) (lf 1004392886252634124) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320661) (lf 6567779561946705330196) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 13221568645) (lf 16711950529) (lf 7674638258362913259556) (lf 13221568645)) (node (lf 417827) (lf 878307492667850806) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 123155906297886) (lf 57729259987013) (lf 57729259987013)) (node (lf 106994141370981130044981282) (lf 950373882396278832) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1946296333) (lf 3162419) (lf 9003074071839315427408) (lf 1946296333)) (node (lf 1369155863667154960) (lf 1080943082922541072) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 100949364644900102929432590) (lf 116561923440716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175145189) (lf 639588116658765836) (lf 16175145189) (lf 16175145189))) (node (node (lf 114910844559501) (lf 3342697) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015642841239) (lf 100065759117336) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728659) (lf 1008911877969543232) (lf 1728659) (lf 1728659)) (node (lf 62129856913457) (lf 8707745985290935238668) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573011789929414664) (lf 954870333587488792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705567) (lf 837768490630152220) (lf 69823216705567) (lf 69823216705567)) (node (lf 761931) (lf 1004392886386851854) (lf 761931) (lf 761931)) (node (lf 8523800691) (lf 8781587009179482718228) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 8560081977201117233194) (lf 13355786375)) (node (lf 15503646887) (lf 1144021520219095098) (lf 15503646887) (lf 15503646887)) (node (lf 119310502109321) (lf 1008893186271871006) (lf 119310502109321) (lf 119310502109321)) (node (lf 8929278100447367282850) (lf 1071972722542493758) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204103) (lf 3350935) (lf 17043571204103) (lf 17043571204103)) (node (lf 133603213615283) (lf 9664692240) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843434569) (lf 131956428636256) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846282987) (lf 747685508469276684) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 3195253) (lf 12013707411) (lf 12013707411)) (node (lf 11511308769138242387992) (lf 8264979098121896673304) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 9002984002601856041108) (lf 927853681746493516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194289) (lf 1071944681774759950) (lf 16175194289) (lf 16175194289))) (node (node (lf 2080612379) (lf 116559171977244) (lf 2080612379) (lf 2080612379)) (node (lf 1144019871287656606) (lf 900822184887795740) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1826971) (lf 122606553661476) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 801734202898137130) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1106053) (lf 17114816747) (lf 107762877497400) (lf 1106053)) (node (lf 105014166282391) (lf 13087719478) (lf 105014166282391) (lf 105014166282391)) (node (lf 55531042054213) (lf 1080976068271767580) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305037) (lf 950352990869733412) (lf 15101305037) (lf 15101305037))) (node (node (lf 10268778631) (lf 3293461) (lf 9002812845468741419056) (lf 10268778631)) (node (lf 102266058326154) (lf 1008919579315667022) (lf 102266058326154) (lf 102266058326154)) (node (lf 100344237589254090412032012) (lf 123157516910646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547813) (lf 792721504474628104) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3375445) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852204085) (lf 918813497142902800) (lf 7852204085) (lf 7852204085)) (node (lf 123709085573321) (lf 1008905280899776564) (lf 123709085573321) (lf 123709085573321)) (node (lf 131957302051020) (lf 6272640659568023879692) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 117110136316053) (lf 3408255) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362559541) (lf 1116976278794076184) (lf 4362559541) (lf 4362559541)) (node (lf 2023647) (lf 855758701561626632) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 9003083042754686468110) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409359877) (lf 17114783983) (lf 1071986464424575084) (lf 1409359877)) (node (lf 123705863905425) (lf 1335420) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 1117024657037197340) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 950373881993625642) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 3178789) (lf 9003074054247129382960) (lf 9597722763)) (node (lf 3288637453) (lf 83572547584016) (lf 3288637453) (lf 3288637453)) (node (lf 130306960629901) (lf 123158187999296) (lf 130306960629901) (lf 130306960629901)) (node (lf 15503777959) (lf 8707718961494147710984) (lf 15503777959) (lf 15503777959))) (node (node (lf 88520417992845) (lf 3490145) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339772796967) (lf 900803493189877784) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906966728) (lf 9150539925943575281722) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203773452495) (lf 7674638245168773726220) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893319) (lf 1080971122617221136) (lf 10268893319) (lf 10268893319)) (node (lf 1024053) (lf 12482723868) (lf 1024053) (lf 1024053)) (node (lf 8120901657) (lf 950356287794053132) (lf 8120901657) (lf 8120901657)) (node (lf 136905641205941) (lf 6567806583544469602324) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 11074183301) (lf 139654621561024) (lf 9002803831672416895012) (lf 11074183301)) (node (lf 1466531) (lf 1008913531129298998) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 139648580960286) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 1062972119417978928) (lf 1876163) (lf 1876163))) (node (node (lf 81000833945388945089052676) (lf 3359031) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607889) (lf 86871082516496) (lf 132504104607889) (lf 132504104607889)) (node (lf 131405532684431) (lf 13691224140) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712081641) (lf 8707502790911056789516) (lf 16712081641) (lf 16712081641))) (node (node (lf 114910844690577) (lf 3244397) (lf 114910844690577) (lf 114910844690577)) (node (lf 1107989974220161174) (lf 116558433779736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762974726248130400632900) (lf 7600977402648716738632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 8707908114877520871436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88520954929301) (lf 1144021517937393688) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691405495) (lf 1080962874132037660) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007699) (lf 1004399483456716814) (lf 1007699) (lf 1007699)) (node (lf 17114800375) (lf 90170691354660) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 801734195918815274) (lf 11208417415)) (node (lf 11208532105) (lf 1080971125838446656) (lf 11208532105) (lf 11208532105)) (node (lf 8560226109437932765320) (lf 100067638165556) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258181) (lf 1071972723750453328) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794823) (lf 3195205) (lf 43432789794823) (lf 43432789794823)) (node (lf 6863008549520194945170) (lf 7527091316375616405520) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434513) (lf 136355548954736) (lf 62127843434513) (lf 62127843434513)) (node (lf 15772246187) (lf 87970325921804) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496403) (lf 3342709) (lf 15944596496403) (lf 15944596496403)) (node (lf 3959840811) (lf 7822284261949826400280) (lf 3959840811) (lf 3959840811)) (node (lf 729111) (lf 1144026463994871884) (lf 729111) (lf 729111)) (node (lf 16175177937) (lf 8781388847497343172622) (lf 16175177937) (lf 16175177937))) (node (node (lf 10671579275) (lf 136350381572124) (lf 10671579275) (lf 10671579275)) (node (lf 4362592305) (lf 1080966172666970140) (lf 4362592305) (lf 4362592305)) (node (lf 2056395) (lf 116010289201200) (lf 2056395) (lf 2056395)) (node (lf 13872496542763149099064) (lf 936842191719497770) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1597573) (lf 1144052310303654074) (lf 1062953976402378814) (lf 1597573)) (node (lf 8191075032088930599054) (lf 13087801408) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115943859833552900) (lf 954876376337989660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 1062965521542905892) (lf 778319) (lf 778319))) (node (node (lf 9731907717) (lf 3424537) (lf 1098975073886732336) (lf 9731907717)) (node (lf 1053944578863022218) (lf 1144030866671910996) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871749) (lf 139650191573046) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944167) (lf 1062937482117349384) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 3490133) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852171301) (lf 9150593946049359642640) (lf 7852171301) (lf 7852171301)) (node (lf 123709085573265) (lf 864791192335286326) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856929871) (lf 6494019602851450667020) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 954862087250813074) (lf 3539327) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 483381) (lf 819741997224149020) (lf 483381) (lf 483381)) (node (lf 2023575) (lf 1004417075240370184) (lf 2023575) (lf 2023575)) (node (lf 68727597867093) (lf 87970862792724) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 2483134469) (lf 17114800369) (lf 765702100364902436) (lf 2483134469)) (node (lf 1008894837821472912) (lf 17047249022) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893181639) (lf 1144050653250650140) (lf 13893181639) (lf 13893181639)) (node (lf 15101272225) (lf 1071972721200316458) (lf 15101272225) (lf 15101272225))) (node (node (lf 10403045515) (lf 3162407) (lf 8707746012778725933118) (lf 10403045515)) (node (lf 7315267597) (lf 711647907975233552) (lf 7315267597) (lf 7315267597)) (node (lf 8707854109071898132620) (lf 139650862661696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642341) (lf 8781587002582412951560) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 97317584773263) (lf 3195235) (lf 97317584773263) (lf 97317584773263)) (node (lf 31339772698647) (lf 1116976278524887064) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855446076609906933904) (lf 1080966173472718906) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1144046262788374734) (lf 9002803818478277361676) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10671546503) (lf 878288798956634136) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 13825064988) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 1004407179904008204) (lf 14564368537) (lf 14564368537)) (node (lf 1117027414004498612) (lf 6567833605142233874452) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 1105927) (lf 3162371) (lf 8707718976887310499876) (lf 1105927)) (node (lf 15369412773) (lf 107214598537270) (lf 15369412773) (lf 15369412773)) (node (lf 99135754527527676485877828) (lf 819742001921966110) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 1062965522482430002) (lf 1892547) (lf 1892547))) (node (node (lf 918813498284261508) (lf 3178809) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92484965266054652776169490) (lf 9371657637358869921808) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125265038) (lf 131955220676686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1925227) (lf 6051198665889813790732) (lf 1925227) (lf 1925227))) (node (node (lf 7674638256168252850316) (lf 3375473) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 66524279136309) (lf 10201563160) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311307415701) (lf 8855365006862502707272) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577312605488242360368) (lf 6272559595874242691086) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 119307817394325) (lf 107214463729692) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200686117047) (lf 837769590141796380) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007643) (lf 116009215361044) (lf 1007643) (lf 1007643)) (node (lf 16577880247) (lf 1062939682751217700) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40133852209159) (lf 3293449) (lf 1071950177184972842) (lf 40133852209159)) (node (lf 15637733513) (lf 927851487487967304) (lf 15637733513) (lf 15637733513)) (node (lf 5302231115) (lf 116560312827956) (lf 5302231115) (lf 5302231115)) (node (lf 7315693605) (lf 5239505895649074839560) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365063) (lf 3293511) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929061901273685835922) (lf 9371765723749927010320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192781) (lf 139654620758136) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194667) (lf 1044923083876270092) (lf 7584194667) (lf 7584194667))) (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 8265042148516679974936) (lf 105015911276699) (lf 105015911276699)) (node (lf 581655) (lf 1117005965608026190) (lf 581655) (lf 581655)) (node (lf 16174948529) (lf 9002776797980024717326) (lf 16174948529) (lf 16174948529))) (node (node (lf 837756402512576650) (lf 878300893987373086) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575601) (lf 1080969471201902620) (lf 12953575601) (lf 12953575601)) (node (lf 1810525) (lf 122608298491966) (lf 1810525) (lf 1810525)) (node (lf 16712114393) (lf 1098971778305130538) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 1204363) (lf 2089087) (lf 1098986071956291652) (lf 1204363)) (node (lf 8191210140077751713934) (lf 13825761358) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 113258019799068) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827023) (lf 1062965521677123622) (lf 1827023) (lf 1827023))) (node (node (lf 110511187435657) (lf 3391773) (lf 8707746005082144538672) (lf 110511187435657)) (node (lf 7315267627) (lf 1144037463741677664) (lf 7315267627) (lf 7315267627)) (node (lf 130306155323589) (lf 113262180548666) (lf 130306155323589) (lf 130306155323589)) (node (lf 6912794663) (lf 6494019600652427411464) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398541) (lf 3490135) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573461) (lf 1116971880747565072) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 1008906380411404342) (lf 114912724066449) (lf 114912724066449)) (node (lf 13503521126143666995278) (lf 7231889365801174908940) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080579607) (lf 878285499884830736) (lf 2080579607) (lf 2080579607)) (node (lf 1024059) (lf 927828389891653660) (lf 1024059) (lf 1024059)) (node (lf 5973385289) (lf 950340894631034892) (lf 5973385289) (lf 5973385289)) (node (lf 68727329300565) (lf 1062937482922655764) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630814725) (lf 17114734785) (lf 8707628904894762926116) (lf 4630814725)) (node (lf 1008911880453030032) (lf 1008913530995081268) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893165191) (lf 102265185058846) (lf 13893165191) (lf 13893165191)) (node (lf 942183) (lf 116010288349232) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3326247) (lf 8707908152260916215888) (lf 13624500363)) (node (lf 892941) (lf 837748699420655632) (lf 892941) (lf 892941)) (node (lf 61028331806735) (lf 123158724870216) (lf 61028331806735) (lf 61028331806735)) (node (lf 13282196222757368004680) (lf 6124958620587021942796) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 97316510998665) (lf 3178857) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123407855638) (lf 6715326495137909162008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679955) (lf 9150485886046581620800) (lf 679955) (lf 679955)) (node (lf 62129856946281) (lf 936825693676175372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 878304192119652376) (lf 1253401) (lf 1253401)) (node (lf 69823350956087) (lf 16643981340) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711885001) (lf 1062972117002059788) (lf 16711885001) (lf 16711885001)) (node (lf 1117027413064843444) (lf 801722101290909716) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 4765048839) (lf 3227907) (lf 792726996664057898) (lf 4765048839)) (node (lf 1324114369164140578) (lf 1008913531397734458) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 110514274869385) (lf 900806795214782494) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 127557509644344) (lf 1925283) (lf 1925283))) (node (node (lf 112159850864772) (lf 3326265) (lf 112159850864772) (lf 112159850864772)) (node (lf 102816619602099) (lf 116557896908816) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750412365) (lf 123159530176596) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960235) (lf 666609714423037964) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119897) (lf 6863008534118911098904) (lf 66524279119897) (lf 66524279119897)) (node (lf 134704470204565) (lf 9150666034429723279432) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 87970460139534) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972861642219094152) (lf 107214866432028) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551866527) (lf 1116992771199516700) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810635) (lf 1044951121959649300) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968363702) (lf 792724804620124198) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 9739988966106397196292) (lf 3162383) (lf 9002866885365735079978) (lf 9739988966106397196292)) (node (lf 15637815433) (lf 109964250021960) (lf 15637815433) (lf 15637815433)) (node (lf 15772262603) (lf 12080611380) (lf 15772262603) (lf 15772262603)) (node (lf 15906709733) (lf 7674476113383164837896) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124955783) (lf 3391821) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339638579221) (lf 7379562399781945344016) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750363153) (lf 8264979113515059462196) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584194637) (lf 6272631652368769122316) (lf 7584194637) (lf 7584194637))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 8855355973274968883224) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827033) (lf 9372026976508780085344) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 8707655914397899292686) (lf 7852679219) (lf 7852679219))) (node (node (lf 34636696838159) (lf 900827138461597726) (lf 34636696838159) (lf 34636696838159)) (node (lf 1597507) (lf 927851479636181020) (lf 1597507) (lf 1597507)) (node (lf 6510321693) (lf 127557510103144) (lf 6510321693) (lf 6510321693)) (node (lf 8523849851) (lf 936845490254381104) (lf 8523849851) (lf 8523849851)))))) (node (node (node (node (node (lf 155655) (lf 8523833451) (lf 97867272749106) (lf 155655)) (node (lf 88521357615247) (lf 12080930868) (lf 88521357615247) (lf 88521357615247)) (node (lf 1663171) (lf 109959484866588) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 134151156957267) (lf 6241755165) (lf 6241755165))) (node (node (lf 84122371432583) (lf 3391763) (lf 801737494453698608) (lf 84122371432583)) (node (lf 127555161325704) (lf 1080976073842098252) (lf 127555161325704) (lf 127555161325704)) (node (lf 1679437) (lf 112162400469046) (lf 1679437) (lf 1679437)) (node (lf 15906676933) (lf 720657313366704136) (lf 15906676933) (lf 15906676933))) (node (node (lf 927828394321764486) (lf 3490127) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 64324987412501) (lf 8265060158517142978576) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573325) (lf 918833288352202804) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080994218402152652) (lf 8707601870102859120652) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136283283) (lf 3506557) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372998013082) (lf 9150593950447406153752) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023635) (lf 116009215262728) (lf 2023635) (lf 2023635)) (node (lf 16846348531) (lf 9002947934765865107470) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 7158066364012550996100) (lf 17114816759) (lf 1062977066146562152) (lf 7158066364012550996100)) (node (lf 123705863954577) (lf 16107724912) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412634141899923931268) (lf 1117015860944044060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 116009885696042) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3473695) (lf 8707908134668730171440) (lf 1006739467)) (node (lf 892971) (lf 136352529088632) (lf 892971) (lf 892971)) (node (lf 130306960629957) (lf 12483264570) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911047) (lf 7674647250169005228040) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750792) (lf 3408225) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134152566636692) (lf 819738698689249304) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709085524113) (lf 9150449853951027707962) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192058063) (lf 792710503989641228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691175943) (lf 878307490117713936) (lf 3691175943) (lf 3691175943)) (node (lf 1024065) (lf 1144001175226662940) (lf 1024065) (lf 1024065)) (node (lf 6510288921) (lf 950350790235832332) (lf 6510288921) (lf 6510288921)) (node (lf 136905641320629) (lf 738671706507608084) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 10000375941) (lf 16175079617) (lf 8560081973902582349860) (lf 10000375941)) (node (lf 1351843) (lf 900827140072210486) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 131951999451166) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 1004417077924724784) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3195187) (lf 8781713156148537688168) (lf 42333143965709)) (node (lf 12953460881) (lf 1116971880478375952) (lf 12953460881) (lf 12953460881)) (node (lf 131405666967751) (lf 123158993305676) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712016101) (lf 7010402336126691033100) (lf 16712016101) (lf 16712016101))) (node (node (lf 97317584773257) (lf 3457387) (lf 97317584773257) (lf 97317584773257)) (node (lf 135802505322675) (lf 102264782405656) (lf 135802505322675) (lf 135802505322675)) (node (lf 1744981) (lf 1080969472007602240) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 8560226075896518934540) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330573028832560988180) (lf 1008913529116033048) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216672799) (lf 864790088797028380) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007709) (lf 950352989393338382) (lf 1007709) (lf 1007709)) (node (lf 8523800679) (lf 9003056024455457079316) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 10134610055) (lf 3326211) (lf 8707655929791062081578) (lf 10134610055)) (node (lf 15503515783) (lf 900827140743299136) (lf 15503515783) (lf 15503515783)) (node (lf 128106595131529) (lf 1080950780309930014) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876069) (lf 1071979319612260414) (lf 1876069) (lf 1876069))) (node (node (lf 43431850270727) (lf 3375425) (lf 43431850270727) (lf 43431850270727)) (node (lf 133602810945683) (lf 139647641436176) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535523123217) (lf 136354475212896) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943819) (lf 765699906978791436) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013756563) (lf 3228021) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 9150422813661565763608) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 8855446073854818779212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 1098966279539032078) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959660571) (lf 116561319460892) (lf 3959660571) (lf 3959660571)) (node (lf 1144019321196298398) (lf 918836583665713180) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1728715) (lf 116009886548010) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 93469226237994) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1138821) (lf 17114816699) (lf 127554087092280) (lf 1138821)) (node (lf 105014166282383) (lf 12483584058) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734143692805) (lf 1117004865827602460) (lf 46734143692805) (lf 46734143692805)) (node (lf 14832804045) (lf 1004396186398179364) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187370119) (lf 3326229) (lf 855780690384846896) (lf 110511187370119)) (node (lf 128655344099490) (lf 1008922877850550356) (lf 128655344099490) (lf 128655344099490)) (node (lf 100344827939109294114947084) (lf 131953610063926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15369543845) (lf 87970057486344) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3391829) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638464533) (lf 8265069165716397735952) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595529) (lf 9150666023434607001652) (lf 132505178595529) (lf 132505178595529)) (node (lf 130307833233612) (lf 6494001588452941152268) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117110136283269) (lf 3441023) (lf 117110136283269) (lf 117110136283269)) (node (lf 532539) (lf 1143997876692549656) (lf 532539) (lf 532539)) (node (lf 1826967) (lf 936823494854443016) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 738678309751390228) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 17114783935) (lf 1099008062188847212) (lf 2483101701)) (node (lf 123708011454617) (lf 1015875) (lf 123708011454617) (lf 123708011454617)) (node (lf 5302198343) (lf 131949717749788) (lf 5302198343) (lf 5302198343)) (node (lf 15101305041) (lf 1004417077522071594) (lf 15101305041) (lf 15101305041))) (node (node (lf 10403029131) (lf 3195173) (lf 9003083061446384140336) (lf 10403029131)) (node (lf 7315267621) (lf 6715299469142098378768) (lf 7315267621) (lf 7315267621)) (node (lf 8707854109071898132676) (lf 131954281152576) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316511015053) (lf 3514795) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508531) (lf 918817891967795224) (lf 65424767508531) (lf 65424767508531)) (node (lf 8265082710607389065360) (lf 8855446063959214129210) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9372026984762366017742) (lf 8560081960708442816524) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282175639) (lf 107212048400400) (lf 12282175639) (lf 12282175639)) (node (lf 8389042205) (lf 12885426204) (lf 8389042205) (lf 8389042205)) (node (lf 15101272277) (lf 1004399483322499084) (lf 15101272277) (lf 15101272277)) (node (lf 136905641074869) (lf 765693304271880212) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 13221666949) (lf 139654084690112) (lf 801730897383931940) (lf 13221666949)) (node (lf 1351717) (lf 1080971125167358006) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 810734802667208734) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 1071972721602969648) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787531) (lf 3424567) (lf 112709673787531) (lf 112709673787531)) (node (lf 131954281685136) (lf 6715326490739862650896) (lf 131954281685136) (lf 131954281685136)) (node (lf 8781650092566125297862) (lf 139651667968076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175145161) (lf 8781289767206029213708) (lf 16175145161) (lf 16175145161))) (node (node (lf 6493974569610265067656) (lf 3162479) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1107986125593821334) (lf 123155503644696) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762089264516544363790356) (lf 8265060189303468556360) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 8781713105571002810380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84122774184073) (lf 107212987154460) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691405471) (lf 1116991671687872540) (lf 106115691405471) (lf 106115691405471)) (node (lf 679963) (lf 122605076414478) (lf 679963) (lf 679963)) (node (lf 16712130791) (lf 882795697656070180) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 9002812842170206535722) (lf 13356032135)) (node (lf 15637733541) (lf 107215269625920) (lf 15637733541) (lf 15637733541)) (node (lf 8560262138234951729288) (lf 102266661453876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258149) (lf 1062977069569114216) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961593089371192508422) (lf 3260741) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8929061901273753084066) (lf 8264961079325340647440) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395977) (lf 16107143280) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224444023324234301610) (lf 855771899526365196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509587) (lf 3252619) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576115755) (lf 864774699660869656) (lf 34638576115755) (lf 34638576115755)) (node (lf 680007) (lf 8855446074954330406990) (lf 680007) (lf 680007)) (node (lf 16175177905) (lf 7231889366900686536718) (lf 16175177905) (lf 16175177905))) (node (node (lf 12550660251) (lf 13087244316) (lf 12550660251) (lf 12550660251)) (node (lf 4362543153) (lf 1116994970222805020) (lf 4362543153) (lf 4362543153)) (node (lf 1663131) (lf 122607358967856) (lf 1663131) (lf 1663131)) (node (lf 16712130805) (lf 1044928582776586282) (lf 16712130805) (lf 16712130805))))) (node (node (node (node (lf 1138823) (lf 8389615733) (lf 936856485370658884) (lf 1138823)) (node (lf 8191210140627843104918) (lf 13423108168) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 1008919572671741980) (lf 117111747322053) (lf 117111747322053)) (node (lf 1040479) (lf 1062972118612672548) (lf 1040479) (lf 1040479))) (node (node (lf 10268778629) (lf 3490073) (lf 8560145030894435418160) (lf 10268778629)) (node (lf 3288686629) (lf 1080987068958376032) (lf 3288686629) (lf 3288686629)) (node (lf 112713566560397) (lf 105565599039546) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274535) (lf 1098966279136378888) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398543) (lf 3539285) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852171285) (lf 1008885489690476560) (lf 7852171285) (lf 7852171285)) (node (lf 132505178595473) (lf 9371810780636921724982) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826572574799) (lf 6567806579146423091212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087049461892) (lf 107212584542232) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959857181) (lf 837756396002066460) (lf 3959857181) (lf 3959857181)) (node (lf 9076798002143725928598) (lf 1062965519663857672) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867061) (lf 882793497827508244) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 4630618117) (lf 17114800353) (lf 7010528450110397169700) (lf 4630618117)) (node (lf 1008911880453079192) (lf 878301994975412276) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15503794375) (lf 139646433460252) (lf 15503794375) (lf 15503794375)) (node (lf 15101206689) (lf 1071979318270083114) (lf 15101206689) (lf 15101206689))) (node (node (lf 11476787339) (lf 3211559) (lf 8707800059272789360708) (lf 11476787339)) (node (lf 303117) (lf 9663905808) (lf 303117) (lf 303117)) (node (lf 8707854107422429315212) (lf 112163608428616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642313) (lf 9002947931467330224136) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114909770817679) (lf 3228003) (lf 114909770817679) (lf 114909770817679)) (node (lf 65424767508519) (lf 83571205439512) (lf 65424767508519) (lf 65424767508519)) (node (lf 8855446076609772716176) (lf 1116994970491748410) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1144046262788341966) (lf 801717703244398604) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12282224791) (lf 13087473688) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 14227767324) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272265) (lf 950367282910494732) (lf 15101272265) (lf 15101272265)) (node (lf 1117027414004367540) (lf 792714902036152340) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 8781713118765142343716) (lf 1006706695)) (node (lf 1026919682161262724) (lf 1144021519950659638) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135164195684672269221896) (lf 9371765731446508404766) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 122608297689144) (lf 1892515) (lf 1892515))) (node (node (lf 918813498284261508) (lf 3211577) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031319406406334308386) (lf 100065222246416) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092016033906830) (lf 136353267253326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976939) (lf 6272559594774731063308) (lf 7449976939) (lf 7449976939))) (node (node (lf 7674638256168252850312) (lf 3408241) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 35737953558553) (lf 139648178307096) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704738771093) (lf 8855446071655795523656) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312604388730732592) (lf 6493920524759159963662) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 119307817394313) (lf 100066497314844) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200686117023) (lf 918834384642424860) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608356753915930) (lf 122606285127700) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 1071946882005975076) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13745036271621) (lf 3326217) (lf 1098971775351849002) (lf 13745036271621)) (node (lf 11879620745) (lf 954873085252239432) (lf 11879620745) (lf 11879620745)) (node (lf 7181295691) (lf 123157382692916) (lf 7181295691) (lf 7181295691)) (node (lf 7852564549) (lf 720652915320127496) (lf 7852564549) (lf 7852564549))) (node (node (lf 113809185431687) (lf 3342663) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 7527109330774125920272) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 17046683772) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722662989) (lf 1062937482385784844) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 46731190509573) (lf 3449251) (lf 46731190509573) (lf 46731190509573)) (node (lf 138001528610995) (lf 8855337958876459368472) (lf 138001528610995) (lf 138001528610995)) (node (lf 974871) (lf 9150593983432754987092) (lf 974871) (lf 974871)) (node (lf 8892402629997261095088) (lf 792711603501269006) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1946329101) (lf 819744752982736926) (lf 1946329101) (lf 1946329101)) (node (lf 12953575585) (lf 1116998268757737500) (lf 12953575585) (lf 12953575585)) (node (lf 6510321749) (lf 116011631378500) (lf 6510321749) (lf 6510321749)) (node (lf 16712016089) (lf 801737501433020464) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 1335435) (lf 14093884496544902529118) (lf 1044949473497514064) (lf 1335435)) (node (lf 88521357598865) (lf 13826023502) (lf 88521357598865) (lf 88521357598865)) (node (lf 125908377247941) (lf 1144027563506122780) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089183) (lf 1071972720931880998) (lf 2089183) (lf 2089183))) (node (node (lf 13490069641) (lf 3440925) (lf 8560226095687728234544) (lf 13490069641)) (node (lf 352293) (lf 131954482577520) (lf 352293) (lf 352293)) (node (lf 114912724033677) (lf 116560715481146) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927463) (lf 7674611221371986198536) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398537) (lf 3359067) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 1143993478646038544) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 1116992771468492854) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503584176538450182222) (lf 8560054939110678544396) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1677910023) (lf 107212047613968) (lf 1677910023) (lf 1677910023)) (node (lf 8389091357) (lf 1008893184392282140) (lf 8389091357) (lf 8389091357)) (node (lf 8120901717) (lf 116009215295500) (lf 8120901717) (lf 8120901717)) (node (lf 68727329169461) (lf 1071944682177413140) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 9463472261) (lf 17114603713) (lf 8781415881189735350308) (lf 9463472261)) (node (lf 303139) (lf 107214464319540) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 105563719991326) (lf 15503777927) (lf 15503777927)) (node (lf 942187) (lf 122607358115888) (lf 942187) (lf 942187))) (node (node (lf 7453250302387237781643) (lf 3195179) (lf 8781695128555888640080) (lf 7453250302387237781643)) (node (lf 1450033) (lf 900799095143366672) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 131954818023496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175145191) (lf 6272532573176966791180) (lf 16175145191) (lf 16175145191))) (node (node (lf 114908697043081) (lf 3211625) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104703966975552176150) (lf 7526983234382605828120) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1745107) (lf 900825486912454720) (lf 1745107) (lf 1745107)) (node (lf 62129856946257) (lf 1062926485121597452) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301641) (lf 878307490654584856) (lf 31337759301641) (lf 31337759301641)) (node (lf 69823350956063) (lf 1015836) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564270233) (lf 1098994316951322636) (lf 14564270233) (lf 14564270233)) (node (lf 2023543) (lf 1098959680723943444) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 7010555475006696325162) (lf 9597689991)) (node (lf 1324114368157466630) (lf 1080971125435793466) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912455614601) (lf 8855355976573503766558) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 129756532932664) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3195197) (lf 1171471) (lf 1171471)) (node (lf 100617462112403) (lf 123154966773776) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843434573) (lf 136353669906516) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846266603) (lf 8707529812508821061644) (lf 16846266603) (lf 16846266603))) (node (node (lf 82814444134824463330082835) (lf 3506545) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023577) (lf 7527091320773662916632) (lf 66524816023577) (lf 66524816023577)) (node (lf 9003002018649834406084) (lf 1117002667073142856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 882793497424855054) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972865490711134344) (lf 107215269134364) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 140200551833759) (lf 100063880069148) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056413) (lf 1062965520469164052) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 91270202982438) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9740205138888510980100) (lf 3293455) (lf 8707746001783609655338) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 1144024269602144328) (lf 96768164659336) (lf 96768164659336)) (node (lf 13758980235) (lf 139650057355316) (lf 13758980235) (lf 13758980235)) (node (lf 16443580645) (lf 8707493781512778776584) (lf 16443580645) (lf 16443580645))) (node (node (lf 711647915559436422) (lf 3457357) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325255864371) (lf 7527172381168909221904) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843385361) (lf 837768495059386420) (lf 62127843385361) (lf 62127843385361)) (node (lf 8389501005) (lf 6493992581253686394892) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840616371454885892) (lf 3375485) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109995) (lf 918817895189413912) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777863) (lf 1117015861212676192) (lf 1777863) (lf 1777863)) (node (lf 111830139851395719213236274) (lf 9002803819577788989454) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10551960965571011592206) (lf 954870333990141982) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 954873077803057180) (lf 565315) (lf 565315)) (node (lf 6241820749) (lf 129756533358700) (lf 6241820749) (lf 6241820749)) (node (lf 8389615731) (lf 1044931881311469616) (lf 8389615731) (lf 8389615731)))))) (node (node (node (node (node (lf 155659) (lf 8523833403) (lf 1062947379332612146) (lf 155659)) (node (lf 105014166282395) (lf 13087703092) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 1144024264971190300) (lf 1613893) (lf 1613893)) (node (lf 8389369885) (lf 134154579869812) (lf 8389369885) (lf 8389369885))) (node (node (lf 9731907719) (lf 3178773) (lf 7010564485504485965872) (lf 9731907719)) (node (lf 10994736881380117200906) (lf 112163273277516) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551661581) (lf 113261912113206) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676901) (lf 7674512142180183867400) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394254614662) (lf 3539279) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825639461) (lf 8855355968876922372112) (lf 3825639461) (lf 3825639461)) (node (lf 132505178595533) (lf 927840487606960180) (lf 132505178595533) (lf 132505178595533)) (node (lf 131957302051044) (lf 8781388846397831544844) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 99516071190661) (lf 3359103) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126002723126591642) (lf 1008889887736987672) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728663) (lf 950352988990685192) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 9003056021156922195982) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1089541) (lf 17114816751) (lf 1071984265401319528) (lf 1089541)) (node (lf 123708011454623) (lf 16644595832) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 123153624596508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348696) (lf 950363986388828202) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2885787659) (lf 3490079) (lf 8781695110963702595632) (lf 2885787659)) (node (lf 7315218445) (lf 139651063988348) (lf 7315218445) (lf 7315218445)) (node (lf 121509793800333) (lf 139650460008506) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911015) (lf 936823494652919816) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605734408) (lf 3440993) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1499191) (lf 837753097467166744) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 864793391358541882) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203907735759) (lf 7010555458514021908492) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893331) (lf 900827137522073616) (lf 10268893331) (lf 10268893331)) (node (lf 8389140509) (lf 12080021532) (lf 8389140509) (lf 8389140509)) (node (lf 8120901705) (lf 950352989259120652) (lf 8120901705) (lf 8120901705)) (node (lf 134706483601589) (lf 9002749779680795328532) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074117765) (lf 139654621692128) (lf 8707655926492527198244) (lf 11074117765)) (node (lf 1368227) (lf 918841538581725238) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 136350046027806) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 1044951123838697520) (lf 1925349) (lf 1925349))) (node (node (lf 5167521805) (lf 3277107) (lf 5167521805) (lf 5167521805)) (node (lf 16174817457) (lf 79173158928400) (lf 16174817457) (lf 16174817457)) (node (lf 131405666967695) (lf 131955086458956) (lf 131405666967695) (lf 131405666967695)) (node (lf 15638241481) (lf 7231763265011608305676) (lf 15638241481) (lf 15638241481))) (node (node (lf 114909770817673) (lf 3178861) (lf 114909770817673) (lf 114909770817673)) (node (lf 855784546461073558) (lf 112160387203096) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 64327403610181) (lf 1116998269026631744) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695761) (lf 8707800028486463782924) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028832560988168) (lf 1080971123154092056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11732417495893935570974) (lf 900818886352863260) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 761883) (lf 1004396184921784334) (lf 761883) (lf 761883)) (node (lf 8523800631) (lf 765702107344224292) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 8781442906086034505770) (lf 11208351879)) (node (lf 1035927981061849222) (lf 918841539252813888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769540) (lf 1116979577328959518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315726437) (lf 1062965524495695952) (lf 7315726437) (lf 7315726437))) (node (node (lf 43432789811215) (lf 3547567) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816619585683) (lf 810727106085814288) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192783) (lf 15033401440) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943787) (lf 792721504743063564) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341811) (lf 837753101896597528) (lf 4228341811) (lf 4228341811)) (node (lf 729159) (lf 1008918475039309900) (lf 729159) (lf 729159)) (node (lf 16175177961) (lf 6272631653468280750094) (lf 16175177961) (lf 16175177961))) (node (node (lf 3959676955) (lf 123158389325852) (lf 3959676955) (lf 3959676955)) (node (lf 1581121) (lf 927843783054671900) (lf 1581121) (lf 1581121)) (node (lf 2056403) (lf 122606956314666) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466033208) (lf 855777398426681386) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1204357) (lf 16846315707) (lf 129753110380600) (lf 1204357)) (node (lf 87421577519247) (lf 13087752250) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681079912863791333380) (lf 112158508154908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123160135106764) (lf 950356289404665892) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 13490004103) (lf 3375385) (lf 936845484885475376) (lf 13490004103)) (node (lf 128654337392778) (lf 1080980471888609364) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306155323595) (lf 136351656640566) (lf 130306155323595) (lf 130306155323595)) (node (lf 9003074085041038983332) (lf 882793497022201864) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898509) (lf 3424597) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864341) (lf 8855364976076177129488) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912858284177) (lf 1116991671956865076) (lf 114912858284177) (lf 114912858284177)) (node (lf 131957302001868) (lf 6567788564747913576460) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 810731505810817156) (lf 3473791) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362559517) (lf 10603446300) (lf 4362559517) (lf 4362559517)) (node (lf 2023623) (lf 950373879711924232) (lf 2023623) (lf 2023623)) (node (lf 66528306159701) (lf 765699907515662356) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 4630585349) (lf 17114718399) (lf 1099009161700474990) (lf 4630585349)) (node (lf 123708011454609) (lf 1597564) (lf 123708011454609) (lf 123708011454609)) (node (lf 6912811079) (lf 1144046255204073500) (lf 6912811079) (lf 6912811079)) (node (lf 15101304993) (lf 1044951123436044330) (lf 15101304993) (lf 15101304993))) (node (node (lf 11476770955) (lf 3309861) (lf 1062947375842525234) (lf 11476770955)) (node (lf 401421) (lf 7526956208386795044880) (lf 401421) (lf 401421)) (node (lf 8117504253868195217548) (lf 136352327729216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 8560226073697495678984) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059469) (lf 3539297) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638441930791) (lf 1008889885857382424) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855378520966094717072) (lf 9150593969139103825978) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1144046262788374758) (lf 8707655913298387664908) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671546515) (lf 1144021517400522768) (lf 10671546515) (lf 10671546515)) (node (lf 1024029) (lf 13422362652) (lf 1024029) (lf 1024029)) (node (lf 14564368585) (lf 950357387305697292) (lf 14564368585) (lf 14564368585)) (node (lf 134705544077493) (lf 8707628896098669903892) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221798021) (lf 1144050660901912768) (lf 9002812838871671652388) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 100063880069155) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 8264961087021922041886) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 1071979318672736304) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787525) (lf 3506487) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 6862900443329807499280) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 116562057658446) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712016073) (lf 9002650696090946486284) (lf 16712016073) (lf 16712016073))) (node (node (lf 7674566190327676371080) (lf 3285391) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974220062870) (lf 131951596797976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762974726248130400632852) (lf 8855355999663247949896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 9003074034455920082956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88520954929289) (lf 1335324) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200686117051) (lf 98964368424988) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007691) (lf 1004407180038225934) (lf 1007691) (lf 1007691)) (node (lf 16712130743) (lf 936838893184614436) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7305658333200028598407) (lf 3178761) (lf 855777391849963562) (lf 7305658333200028598407)) (node (lf 11879637129) (lf 1144021520621748288) (lf 11879637129) (lf 11879637129)) (node (lf 8560262142083443769480) (lf 109963242962996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852630117) (lf 1071986467847127148) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365067) (lf 3293509) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 9150404794865009737744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 139654083887216) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 882793497290637324) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 3375481) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 7600959361861928157208) (lf 32439015923739) (lf 32439015923739)) (node (lf 778263) (lf 1008919574550937678) (lf 778263) (lf 778263)) (node (lf 16175145169) (lf 8707628892800135020558) (lf 16175145169) (lf 16175145169))) (node (node (lf 12550627475) (lf 139651063988252) (lf 12550627475) (lf 12550627475)) (node (lf 1441187619047669808) (lf 102262903357468) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056347) (lf 14161281080) (lf 2056347) (lf 2056347)) (node (lf 16712130793) (lf 1062942981286101034) (lf 16712130793) (lf 16712130793))))) (node (node (node (node (lf 1204359) (lf 8389566573) (lf 1062957274937262148) (lf 1204359)) (node (lf 8191210140627843104910) (lf 13423370312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840344261) (lf 1080977167783411740) (lf 125907840344261) (lf 125907840344261)) (node (lf 778271) (lf 950352991003951142) (lf 778271) (lf 778271))) (node (node (lf 13490004101) (lf 3522841) (lf 8707718983484380266544) (lf 13490004101)) (node (lf 401451) (lf 123153624596515) (lf 401451) (lf 401451)) (node (lf 130305886871693) (lf 109963645616186) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927751) (lf 7674584199774221926408) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175837705) (lf 3359063) (lf 26939175837705) (lf 26939175837705)) (node (lf 99517816152213) (lf 9371954874934276915216) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 900819989354315830) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438324303) (lf 765688906225369100) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954862087250813060) (lf 107214597963811) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8389091381) (lf 900806791724777500) (lf 8389091381) (lf 8389091381)) (node (lf 1777753) (lf 1071972718918615048) (lf 1777753) (lf 1777753)) (node (lf 66528306045013) (lf 936836693356052500) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 2483200005) (lf 17114800321) (lf 7674611236765148987428) (lf 2483200005)) (node (lf 1008911880453079184) (lf 878307492533633076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490512007) (lf 98966650126366) (lf 13490512007) (lf 13490512007)) (node (lf 8302034753247350751392) (lf 1098994318964588586) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624270987) (lf 3260711) (lf 9002947964452679057476) (lf 13624270987)) (node (lf 892965) (lf 810727101253779472) (lf 892965) (lf 892965)) (node (lf 8707854109071898083468) (lf 113263120072776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282196226605860044900) (lf 5460875833932270125068) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 114910844559503) (lf 3260771) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638307680295) (lf 1143997876691763224) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 9372062984415078187066) (lf 696403) (lf 696403)) (node (lf 1144045712696983758) (lf 8707664920497642422284) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12282159239) (lf 878300893584719896) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956091) (lf 15033171996) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711950553) (lf 1044951121422778380) (lf 16711950553) (lf 16711950553)) (node (lf 9150688575524852891828) (lf 8707655917696434176020) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2617319431) (lf 3195139) (lf 9003074047650059616292) (lf 2617319431)) (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 864777998195752990) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 114354779979832) (lf 1990891) (lf 1990891))) (node (node (lf 112159850864778) (lf 3277113) (lf 112159850864778) (lf 112159850864778)) (node (lf 92487031301390908245950482) (lf 102264245534736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712209) (lf 13825441870) (lf 1712209) (lf 1712209)) (node (lf 7449960491) (lf 6493920523659648335884) (lf 7449960491) (lf 7449960491))) (node (node (lf 7674638256168252833928) (lf 3441009) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 66524816023607) (lf 8264952076524132401176) (lf 66524816023607) (lf 66524816023607)) (node (lf 134705007206597) (lf 9150593976835685220424) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 747685508603494414) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 720660063086346376) (lf 107214597963804) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911309471) (lf 927841584031383580) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827037) (lf 950352989795991572) (lf 1827037) (lf 1827037)) (node (lf 17114783927) (lf 1098968479770247204) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 40133852209157) (lf 3195149) (lf 8560145027595900534826) (lf 40133852209157)) (node (lf 15637815461) (lf 1008916280780783688) (lf 15637815461) (lf 15637815461)) (node (lf 5302214667) (lf 131953475846196) (lf 5302214667) (lf 5302214667)) (node (lf 7852564517) (lf 6272523563778688778248) (lf 7852564517) (lf 7852564517))) (node (node (lf 113810124972175) (lf 3408201) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639475) (lf 8264979093723850162192) (lf 3825639475) (lf 3825639475)) (node (lf 62127843418129) (lf 8264961099116549947444) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930637) (lf 1071944681640542220) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 9150485864056349065240) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038938879508502) (lf 1117009264142909524) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1990771) (lf 7231916388498450808846) (lf 1990771) (lf 1990771))) (node (node (lf 10478164980977407000588) (lf 878301993499017246) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953460897) (lf 105561438289948) (lf 12953460897) (lf 12953460897)) (node (lf 6510321741) (lf 116012436684880) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933528) (lf 96767761121328) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1597579) (lf 14093884496544902398014) (lf 1062963872007028816) (lf 1597579)) (node (lf 106113677910169) (lf 14228676692) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747289221) (lf 116556554731548) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826975) (lf 950356289807319082) (lf 1826975) (lf 1826975))) (node (node (lf 13490135177) (lf 3522845) (lf 8707800048277673082928) (lf 13490135177)) (node (lf 2885984269) (lf 1144046259834699888) (lf 2885984269) (lf 2885984269)) (node (lf 130306960662733) (lf 123157785346106) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577798375) (lf 8707628889501600137224) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035244958226898321416) (lf 3391835) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 99517749035156) (lf 711652306021744664) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709085556881) (lf 1144014369366966326) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735787) (lf 8707628891700623392780) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3691192343) (lf 13087408144) (lf 3691192343) (lf 3691192343)) (node (lf 4362510365) (lf 1080950779503951900) (lf 4362510365) (lf 4362510365)) (node (lf 5973385241) (lf 122606285062156) (lf 5973385241) (lf 5973385241)) (node (lf 112434676557187077582389300) (lf 1098966279941685268) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 10000343173) (lf 16712081633) (lf 9002776810074652622884) (lf 10000343173)) (node (lf 319523) (lf 1144021519816441908) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 112160789856286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942147) (lf 1004407182319927344) (lf 942147) (lf 942147))) (node (node (lf 1155085) (lf 3309867) (lf 9003056057440805912656) (lf 1155085)) (node (lf 7583703057) (lf 927820693310242832) (lf 7583703057) (lf 7583703057)) (node (lf 100948774286038799349235726) (lf 136352864600136) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712016103) (lf 6493893502061884063756) (lf 16712016103) (lf 16712016103))) (node (node (lf 97317584773261) (lf 3260777) (lf 97317584773261) (lf 97317584773261)) (node (lf 93696104730989123407757334) (lf 711652312329994264) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 927847084676726848) (lf 1728707) (lf 1728707)) (node (lf 62129856946225) (lf 1098955282677432332) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759285257) (lf 900827138058944536) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576148511) (lf 17046683676) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711884953) (lf 116009215311886) (lf 16711884953) (lf 16711884953)) (node (lf 8523817079) (lf 8781532965983954173972) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 7231916403891613597738) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 102265521143866) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035269) (lf 918821193724297246) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990819) (lf 130856044576824) (lf 1990819) (lf 1990819))) (node (node (lf 17043571204107) (lf 3244349) (lf 17043571204107) (lf 17043571204107)) (node (lf 133602945179827) (lf 131951059927056) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523155985) (lf 14228095060) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906726091) (lf 9002677717688710758412) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 3424627) (lf 10134659219) (lf 10134659219)) (node (lf 11511056563710617616408) (lf 819738703387082776) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8117540287063797563540) (lf 8265069198701746569292) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194345) (lf 936836692953399310) (lf 16175194345) (lf 16175194345))) (node (node (lf 972865490711117960) (lf 109964249595932) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 9371810785588751548574) (lf 1144014369366392860) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810587) (lf 1071972719723921428) (lf 1810587) (lf 1810587)) (node (lf 66528440393785) (lf 1062940782262845478) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 9740205143286557491204) (lf 3375377) (lf 8707908131370195288106) (lf 9740205143286557491204)) (node (lf 127555161342116) (lf 927853686511222860) (lf 127555161342116) (lf 127555161342116)) (node (lf 15772278987) (lf 102266795671606) (lf 15772278987) (lf 15772278987)) (node (lf 15638241477) (lf 6493893499862860808200) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600770206283894702214) (lf 3359055) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3557187621) (lf 8265042144118633463824) (lf 3557187621) (lf 3557187621)) (node (lf 62128917192721) (lf 864790092823658548) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016824881924623630630988) (lf 738667308461096972) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 83418980840616371656237060) (lf 3391869) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 855786745484361882) (lf 8855364980474223640600) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023641) (lf 1144037459111149664) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 936826793187803150) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399830) (lf 1080971123556745246) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 1008916274136809500) (lf 581699) (lf 581699)) (node (lf 8389369941) (lf 129757338665068) (lf 8389369941) (lf 8389369941)) (node (lf 8389615723) (lf 1062946279820984368) (lf 8389615723) (lf 8389615723)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17114816755) (lf 104464342564920) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 12215148598) (lf 88521357582479) (lf 88521357582479)) (node (lf 46734412161093) (lf 1008918473160097820) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305045) (lf 134155385176180) (lf 15101305045) (lf 15101305045))) (node (node (lf 110510650499207) (lf 3195157) (lf 8707664940288851722288) (lf 110510650499207)) (node (lf 129205167022219) (lf 1144026468625399884) (lf 129205167022219) (lf 129205167022219)) (node (lf 100344827939109294114947140) (lf 116560447045686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547845) (lf 765699906710355976) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3211601) (lf 1187857) (lf 1187857)) (node (lf 3825639445) (lf 9150503874056812068880) (lf 3825639445) (lf 3825639445)) (node (lf 114912858316945) (lf 9150593965840568942644) (lf 114912858316945) (lf 114912858316945)) (node (lf 1080994218402152652) (lf 9002749775282748817420) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117108257235077) (lf 3383707) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227823600260169882) (lf 1080947481775046680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827015) (lf 950356287525617672) (lf 1827015) (lf 1827015)) (node (lf 16846315699) (lf 8781713106670514438158) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 872488965) (lf 17114816703) (lf 1099005863165591656) (lf 872488965)) (node (lf 106113677861009) (lf 1015843) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172895966150788) (lf 1144037459110920220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348688) (lf 950367284923760682) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885804043) (lf 3522847) (lf 8781713125362212110384) (lf 2885804043)) (node (lf 401445) (lf 684626310076760080) (lf 401445) (lf 401445)) (node (lf 130305886822541) (lf 113262583201856) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 7674701293364533772296) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 3473761) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930803) (lf 864774695634042904) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353681) (lf 918836586887086138) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773485263) (lf 7231916387398939181068) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671562903) (lf 918841536031588368) (lf 10671562903) (lf 10671562903)) (node (lf 434205) (lf 12214255644) (lf 434205) (lf 434205)) (node (lf 5973286937) (lf 1004396184787566604) (lf 5973286937) (lf 5973286937)) (node (lf 136905641205973) (lf 6494019607249497178132) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13221601413) (lf 139654621692096) (lf 8781442902787499622436) (lf 13221601413)) (node (lf 1400995) (lf 954870335600754742) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 10604216350) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 1062965522348212272) (lf 1990885) (lf 1990885))) (node (node (lf 5167620109) (lf 3309875) (lf 5167620109) (lf 5167620109)) (node (lf 16174686353) (lf 1143993478645252112) (lf 16174686353) (lf 16174686353)) (node (lf 113813078204559) (lf 136353133035596) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905372803273) (lf 7674485122781442850828) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114910844559497) (lf 3195245) (lf 114910844559497) (lf 114910844559497)) (node (lf 1107989974220161190) (lf 113259898847256) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 64327135043605) (lf 1144019866925105216) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 9002947933666353479692) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028832560971784) (lf 107212585271320) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11732696719620923932726) (lf 1008905279020367900) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 680011) (lf 950356287928270862) (lf 680011) (lf 680011)) (node (lf 16712130803) (lf 792723705108496420) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 9002803834970951778346) (lf 13355835527)) (node (lf 11879637157) (lf 954870336271843392) (lf 11879637157) (lf 11879637157)) (node (lf 7969930299079227113608) (lf 1144001175227432990) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852597349) (lf 1062972121565462608) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789794827) (lf 3178821) (lf 43432789794827) (lf 43432789794827)) (node (lf 133603213631667) (lf 6863008529720864587792) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412305) (lf 139653010145376) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846250155) (lf 801728703997820940) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 3309941) (lf 1220629) (lf 1220629)) (node (lf 4228341803) (lf 7379562404179991855128) (lf 4228341803) (lf 4228341803)) (node (lf 974937) (lf 1117004866096398412) (lf 974937) (lf 974937)) (node (lf 132507057856721) (lf 8707601871202370748430) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671579283) (lf 131954482479132) (lf 10671579283) (lf 10671579283)) (node (lf 4362592313) (lf 1008908577555300380) (lf 4362592313) (lf 4362592313)) (node (lf 1728667) (lf 96767761342512) (lf 1728667) (lf 1728667)) (node (lf 13872496543862660726840) (lf 882798996190953514) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1335429) (lf 16846250171) (lf 134151156957240) (lf 1335429)) (node (lf 105014032031887) (lf 12886237248) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115941660810297348) (lf 1144026463994478620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794719) (lf 1004399484933111844) (lf 794719) (lf 794719))) (node (node (lf 84122371432581) (lf 3408153) (lf 1062946276330897456) (lf 84122371432581)) (node (lf 1053944578863022218) (lf 116561319788628) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724082829) (lf 12214829110) (lf 114912724082829) (lf 114912724082829)) (node (lf 1892455) (lf 936836692550746120) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854089) (lf 3473749) (lf 26939175854089) (lf 26939175854089)) (node (lf 3557072917) (lf 8855446040869469945872) (lf 3557072917) (lf 3557072917)) (node (lf 132506252353743) (lf 837769594571014198) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 8707610877302113878028) (lf 1957999) (lf 1957999))) (node (node (lf 954846693886673028) (lf 3506559) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389140539) (lf 810734797835190300) (lf 8389140539) (lf 8389140539)) (node (lf 1630359) (lf 936823495659749384) (lf 1630359) (lf 1630359)) (node (lf 68727329415253) (lf 792721505279934484) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1409392645) (lf 9408965512754617893054) (lf 6494019616045590200356) (lf 1409392645)) (node (lf 864779649745617040) (lf 17046986878) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 98531217785703672605851654) (lf 136347764326428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101272273) (lf 1062965521945559082) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624254603) (lf 3326245) (lf 1098976173398360114) (lf 13624254603)) (node (lf 892977) (lf 684626316519211024) (lf 892977) (lf 892977)) (node (lf 8707800064226900869260) (lf 12885917760) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642343) (lf 8707800026287440527368) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 88520417992841) (lf 3162467) (lf 88520417992841) (lf 88520417992841)) (node (lf 65425170178103) (lf 1080947480969052184) (lf 65425170178103) (lf 65425170178103)) (node (lf 8855446076609906966672) (lf 1008908579434659898) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1080995317913796814) (lf 8781442889593360089100) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282159251) (lf 107212584484888) (lf 12282159251) (lf 12282159251)) (node (lf 11658900736126495391772) (lf 13690830876) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 16711885013) (lf 116007872430092) (lf 16711885013) (lf 16711885013)) (node (lf 1117027414004498644) (lf 9002776801278559600660) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 7231862348606289805445) (lf 136355549806784) (lf 1098968476816965668) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 100063880175670) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 9150404802561591132190) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 1098994319367241776) (lf 1990887) (lf 1990887))) (node (node (lf 79174300680324) (lf 3522871) (lf 79174300680324) (lf 79174300680324)) (node (lf 32439284441139) (lf 711647914283483152) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125297806) (lf 123159127523406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150666052579048063176) (lf 720657313635139596) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7674638247921714299016) (lf 3342703) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339772813337) (lf 136349643374616) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705007239381) (lf 8265069196502723313736) (lf 134705007239381) (lf 134705007239381)) (node (lf 13577312605488510795824) (lf 720657313769357326) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88520954912905) (lf 1597468) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691372703) (lf 1144013269854748700) (lf 106115691372703) (lf 106115691372703)) (node (lf 614427) (lf 1071972719321268238) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 1044925284241702948) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1122313) (lf 3211529) (lf 1062942977796014122) (lf 1122313)) (node (lf 15637815463) (lf 918844288233209928) (lf 15637815463) (lf 15637815463)) (node (lf 8560262142083443753096) (lf 113261777895476) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693637) (lf 1099008065611399276) (lf 7315693637) (lf 7315693637))) (node (node (lf 113809185431691) (lf 3342661) (lf 113809185431691) (lf 113809185431691)) (node (lf 8929061900174174208146) (lf 819734305340571664) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535388905489) (lf 16644014200) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722712141) (lf 936836692819181580) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46731190542357) (lf 3408249) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 7822320290746845429784) (lf 105015911276715) (lf 105015911276715)) (node (lf 974919) (lf 1080977168588996686) (lf 974919) (lf 974919)) (node (lf 16175145137) (lf 8781415869095107444750) (lf 16175145137) (lf 16175145137))) (node (node (lf 12550627467) (lf 13087522846) (lf 12550627467) (lf 12550627467)) (node (lf 106115691323553) (lf 1144016568389681180) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224371956932425629850) (lf 14966587448) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712114409) (lf 1071950180540858410) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 1597575) (lf 14020088513050675347548) (lf 1071964474192019524) (lf 1597575)) (node (lf 8191210140627843072142) (lf 13691805772) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 112713432342661) (lf 1117005965339246620) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 950356289538883622) (lf 1843423) (lf 1843423))) (node (node (lf 10268844169) (lf 3375389) (lf 9002866888664269963312) (lf 10268844169)) (node (lf 3288686605) (lf 123158389555296) (lf 3288686605) (lf 3288686605)) (node (lf 121510062301381) (lf 112162668904506) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927719) (lf 7674593206973476683784) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3424599) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 1080943083728535568) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 918834387863830582) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826438291535) (lf 7010528436916257636364) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1237015) (lf 107215269134371) (lf 1237015) (lf 1237015)) (node (lf 483357) (lf 918821190502694940) (lf 483357) (lf 483357)) (node (lf 6510288981) (lf 950337596096102412) (lf 6510288981) (lf 6510288981)) (node (lf 66528305913909) (lf 1044923084413141012) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 4630683653) (lf 17114734817) (lf 8560054952304818077732) (lf 4630683653)) (node (lf 8265006124671624741008) (lf 954870335466537012) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503843527) (lf 100066161770526) (lf 15503843527) (lf 15503843527)) (node (lf 843877) (lf 950357389721616432) (lf 843877) (lf 843877))) (node (node (lf 11476885643) (lf 3309863) (lf 9003074065242245660740) (lf 11476885643)) (node (lf 7315169293) (lf 819734300642738192) (lf 7315169293) (lf 7315169293)) (node (lf 1695823) (lf 116561655005256) (lf 1695823) (lf 1695823)) (node (lf 13282160193960349040712) (lf 720654015100207116) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 88520417976457) (lf 3309923) (lf 88520417976457) (lf 88520417976457)) (node (lf 34638307680279) (lf 86871619387416) (lf 34638307680279) (lf 34638307680279)) (node (lf 942163) (lf 1144016568390221882) (lf 942163) (lf 942163)) (node (lf 1974385) (lf 9002812825677532119052) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 878301993096364056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356211743) (lf 16107044892) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272217) (lf 1062965519932293132) (lf 15101272217) (lf 15101272217)) (node (lf 1103514964915290292) (lf 9002803822876323872788) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 6567833617236861780010) (lf 2617368583)) (node (lf 1324087979878400006) (lf 954870335869190202) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 99135754527527676485861384) (lf 7600959365160463040542) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925315) (lf 116012436029496) (lf 1925315) (lf 1925315))) (node (node (lf 112159649513604) (lf 3309881) (lf 112159649513604) (lf 112159649513604)) (node (lf 92487031319405306755432466) (lf 109960827043856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523156041) (lf 139651802185806) (lf 44535523156041) (lf 44535523156041)) (node (lf 109412288176133265261412394) (lf 6567707499954620760076) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 810731504132325400) (lf 66524279136281) (lf 66524279136281)) (node (lf 134705007206549) (lf 1008916276016054344) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194349) (lf 792721504877281294) (lf 16175194349) (lf 16175194349))) (node (node (lf 972865490711134356) (lf 102258473984028) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 140200551866551) (lf 1008906378532012060) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810643) (lf 950356288330924052) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 765703206855852070) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 40133852274697) (lf 3244301) (lf 8707718980185845383210) (lf 40133852274697)) (node (lf 15637717129) (lf 1080973874818842696) (lf 15637717129) (lf 15637717129)) (node (lf 13893214411) (lf 136351522422836) (lf 13893214411) (lf 13893214411)) (node (lf 6778560549) (lf 6493884492663606050824) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955787) (lf 3424585) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638579237) (lf 9371783738148436525072) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192777) (lf 7084387492795500675124) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389533805) (lf 1098966279404814348) (lf 8389533805) (lf 8389533805))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001528610987) (lf 8265060162915189489688) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777875) (lf 1080987064193646688) (lf 1777875) (lf 1777875)) (node (lf 8255348851) (lf 7674638246268285353998) (lf 8255348851) (lf 8255348851))) (node (node (lf 1302559) (lf 878307491057238046) (lf 1302559) (lf 1302559)) (node (lf 106115624206496) (lf 1144019866924613660) (lf 106115624206496) (lf 106115624206496)) (node (lf 8389402717) (lf 122609506451536) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 882802294725836848) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335443) (lf 14093884496544365527102) (lf 1071971071261786192) (lf 1335443)) (node (lf 123705863954585) (lf 15033720928) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167502018) (lf 1144030862041055260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 1004399485335765034) (lf 1843297) (lf 1843297))) (node (node (lf 7379382255801213173892) (lf 3359007) (lf 8781587024572645507120) (lf 7379382255801213173892)) (node (lf 7315218469) (lf 136347764326435) (lf 7315218469) (lf 7315218469)) (node (lf 121510062301325) (lf 131953878499386) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257863) (lf 7674638242969750470664) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389073414974177288) (lf 3318163) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134152566751396) (lf 10200776728) (lf 134152566751396) (lf 134152566751396)) (node (lf 132505178579089) (lf 7379562422871689527354) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090831) (lf 9002776796880513089548) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691175955) (lf 878300893047848976) (lf 3691175955) (lf 3691175955)) (node (lf 8389140533) (lf 1116979577059786780) (lf 8389140533) (lf 8389140533)) (node (lf 6510288969) (lf 950349690724188172) (lf 6510288969) (lf 6510288969)) (node (lf 112434676557187076642734132) (lf 6493992585651732906004) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 11074084997) (lf 16712081601) (lf 792723698129174564) (lf 11074084997)) (node (lf 352291) (lf 878304194132918326) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 113260301500446) (lf 1646665) (lf 1646665)) (node (lf 942115) (lf 950367285326413872) (lf 942115) (lf 942115))) (node (node (lf 15944059559941) (lf 3178801) (lf 8781713142954398154832) (lf 15944059559941)) (node (lf 62126769446929) (lf 1008885487810871312) (lf 62126769446929) (lf 62126769446929)) (node (lf 100949364644900102929465358) (lf 13422788680) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638257865) (lf 6567680478356856487948) (lf 15638257865) (lf 15638257865))) (node (node (lf 114909770817677) (lf 3309929) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015642841255) (lf 98966247473176) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990867) (lf 9150593972437638709312) (lf 1990867) (lf 1990867)) (node (lf 62129856913489) (lf 8707718963693170966540) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330428896601853558792) (lf 918841536568459288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823216705591) (lf 819754091852234780) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150593986187708924056) (lf 122606285078542) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8121147447) (lf 9002893894868871446548) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11208302727) (lf 3293443) (lf 7674638261661448142890) (lf 11208302727)) (node (lf 12282290311) (lf 107214866972730) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 9150593953745941037086) (lf 114912455598217) (lf 114912455598217)) (node (lf 1597603) (lf 1062972120357503038) (lf 1597603) (lf 1597603))) (node (node (lf 43431850270731) (lf 3244351) (lf 43431850270731) (lf 43431850270731)) (node (lf 102816485367955) (lf 136349106503696) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412361) (lf 139652204838996) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726059) (lf 738678309214519308) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403094675) (lf 3178869) (lf 10403094675) (lf 10403094675)) (node (lf 11511308769138242404404) (lf 7084387477402337886232) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9003002018649834406036) (lf 8855365009061525962828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194321) (lf 1062937482520002574) (lf 16175194321) (lf 16175194321))) (node (node (lf 1269787) (lf 112163272884252) (lf 1269787) (lf 1269787)) (node (lf 1144019871287689374) (lf 864793387331960860) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2056415) (lf 1098994317488193556) (lf 2056415) (lf 2056415)) (node (lf 66528440295481) (lf 792727003643379754) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 9740205143287027277830) (lf 3522833) (lf 8781713122063677227050) (lf 9740205143287027277830)) (node (lf 127554490237064) (lf 954875284275494988) (lf 127554490237064) (lf 127554490237064)) (node (lf 13893197963) (lf 105565330604086) (lf 13893197963) (lf 13893197963)) (node (lf 15638241445) (lf 7674485120582419595272) (lf 15638241445) (lf 15638241445))) (node (node (lf 927820697673220230) (lf 3440975) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3557187605) (lf 900799098633388048) (lf 3557187605) (lf 3557187605)) (node (lf 101553901283135817486237712) (lf 9150485879449511854132) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057873101) (lf 7674584201973245181964) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998078634) (lf 8265096191712208519192) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777815) (lf 1117024657305698416) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 9002893891570336563214) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613777399822) (lf 107212987924510) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 1080973869248479260) (lf 1614019) (lf 1614019)) (node (lf 6241820701) (lf 130856044986478) (lf 6241820701) (lf 6241820701)) (node (lf 8389615675) (lf 1071953479075741744) (lf 8389615675) (lf 8389615675)))))))
set_option maxRecDepth 524288 in
private def p31030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3acc344824306620d8c1b28ea3062e4492198c3af1d360ccc73c84411d2e3a941488ea7065a00147598689047a198c7428243001602cc1298e7f04ea0c5c02b8ead1d4611bc0ac833088972174462444184860a3436f82b91d5d0cce74b8ea505223a9c19680051d661a2411e86631d0a090c19943af9d4a0a447538e97065a00147598689047a198c742824306ce0a8473c8333808a094c13a83171d5a3a8c349815906650cc689982d085230a44757833105463a6a198c0051d660a443448e97047a198c7428ea504860cc41298275062e3ab4751815906520ebc05080b3015a39fc73c8057005e11bc459885710aa230c003863d05a90ebe7428ea302b21a4c11e828906c60cce16888c310ae22cc12c43319d5e011415c8e788523001475986890ed6032474d80051d66090c34482a11cf2011412983171d460da474b823d1d4a0ca43318e8502b20b444618857116609d4756869307e245048914237918225dc46840c98dbe1c12002ce970da6001413a8eac800b3a941968ea7047a1a4c00288151d5e1a141f8876b0e0a1b4436f8e9b228239fc053911d1166215c45d83990509001675286930fc2199c3318e8505221ae421f87750f3e257c42988b11d4a1f8433386631d0a1a4c14886b9087e1dd43cf896710c222244b2885d11d6258c42d88dd10ee1ad41998331065a44dc751878b000a05ec0648eaa82f70ffc026868b084503263318e85087e1dd43338d8f1b160fec01b844b088210442ba891710ce23fc4c580c90df23aba064c94b125e1cdc3498667047a363c34287070da21b6436f86411d623a6c3bb911d103a1c6c23884bc800b198c7428483000a3aac1fd8037082100162418ea5065a3a9c3318e85048636346c883ff009a1a2c212860b0abe16bc2d585b110ea3abc2538491075e39e43c3802f03e617bc0bd80051d1e0fc40648205020e08da43ac7370e723ac41f8882d10991dd62a185471d5618ee1ff804d0d161092148cea50fc2199c1968ea7226e3a8c3318e85048624ec42b8875110e236c4a389610f3e1e742a185470c761dd475583ff009a1a2c2138483075e3abc37e82b905461ce473c8e9b1d6202b41b78290875f120c19284a71cf207cc49e83af06c60a841788e9b003244f636f828e927b07cc0178ea507ca0d4c0bb876b000a032408382ca8da73a5c11e86631d0a3a9413a8ead0cce1f84349913d0a86151c75583ff009a1a2c2138425090610fc35c8939127624f4429885710ba22c44a388d508de015c73f91430e6e1dac3b08eaf1d62205436986fca27b3a5c13a8ead0d263a943f086670f16198c7428d8d227a3aac1ff804d0d16451435a86b90e6e10fc21284230c16157c2d785ab1d1e0fd442751458fc2199c11e8939127624f4429885710ba22c4443896111aa11bc3cf835f0002451289ec2751d5a1a4c75287e10cce08f43318e85006e44f439b86b5127224ec49e885310ae2174458888712c22354237879f06be451600183a502f544f63318e85006e09d475686931d4a1f8411e913d10a622c412c51439d4a0d7c1f29141a26a3a3a89fc5af0ac144f61fd866711ce24e44af84110d6a1e7c24186f50e123aba89dc1792273218444451379d4a0ca411e87790cc63a140ac82d51186215c45988c110a624e446882751d5a199c3f0869308de0d7c35a80571d1e0f9439b8e7f226b04c416546639d4a090c02486631d5e1a14129826704ea0bcc18a831b1d2e3ab47518eb3047a1a4c19487790ed61c1436f8e9b06d209641699133916644c64bc88c28cc744c415c8e7900923a9412182530cc619fc34482671d5a3acc74b91331d360c2475987e1226a033c09e8e8ea26b1a4c00c80a91cfe447445888531272257c35a81930dee150c3cf51338486431c15c8e79015a0a32898cea505e60c5418d8ea31d66205412087790cda099c13a8e971d5a0ca43f0879d12be214c45888c108de000c16a512f80260a3225ac57f069912be25a85d9095d44b62dd846ca2571e0417751298dd202e414751278d1244963c082ef001a094a891d11d1cfd24ce42d89330c814486059911f8dca0a32386c6070b5618d2384c7090c8a1c3288ec23f00ae096a88dc987113d040e2ba88a112e6245a080c1010026040a88cc781062e1ed288bc4ed0d6642e288ac0550d26096a889c28104f619fc3675111817217ba887c0b50bdd443635286d90e69442e30b85b30a4618d2884c0ad019d441e372872ea20b1b9c1465103a1ee1caa880c38521ff203c4068660a1fb437410c90fb83d2008a87cc3eb05ea0d72237c69304b911a6237857b08d143de37186e10bdd43d62dd81d8a1e716ec0ed50f1924643be4bf890aa1db07a405d50eb83ea24344b9889aa1d317e40fa862321cf22644bf8922891311c4244490388fe134a434c869120543960c481d88adb15cc2b6881ca1c7186421884770a021332399c3cd18910a4637282908e631ccc3268730a1c3227c4c3888ca1bf16f40ed4907903a0776452892b131d07560ee857f03a90dfe4748979120d0df61bf85ed06f943760d681e70431436e39380fea1b319ec36750d38c2a078486950d783d6084a86ac5a906ae1f92869c3b7219d434630785970be61892867c1a103f9433630784fd0b4618a2865c5a30c41432605580af0bdd431e32c86450092094a862c16105d9) (ReplayFast.packedGroup 6 0x44a286ec61d21b9086630e8218a45307ec2e784bca197168c30781c522ce432a913c5a310ba4342912c4770961217642e892ca447457c0115221a36a1f9290fc3db22c5487630c84310b25486e0eb81db0302020a8afc61d22bd48662a38e4ea42f185c30485150c6948560f081dca42724444c15211835607628a7c60f229d483e07680f10045470e2d48605238548360d3919e8c4b183c312520b8c12140c2555209843e45428e5c1892395481e30a819903f923de0b3917691cb25cc47b489d91ca2272902c7e712da26164c38613130a2072901c8050c260efc3e2881ca40317e440281e3078244de89b85690ace241a8ffc13f095545ee30e84310a1a45ea8fec7bf0fcd47ee06680228a9714d42a551f982da17fc3cb9140a3ef05bc8a051f58ae61f9a8f9c42b08a9475630191d4a3e3090c18f485f800e247c42f512187ae44828f7c5f903c2462630a9188a3db0df48f5c1ef223f091c88f51e98332070a867c6150786433a8f3c53502ce1532488c92b122121fe472887e91fb261c47e43318076033a0e3c247066106fe0e38569037d479629a859b02ea1e5c2ff854c8ab714ec2ad51238a76448a8f1c047019d255e4ac8956a2430b6489348e38faa44848be43ed91c60fb28d3c59d234d25f60d3861d043608440ed81d701da05fc041455f8a76157a1a3c34712f9448640583d703d644848ec51e18782241e3098906a3a316a48e851df8b52181429a816f0f2215348eed1b90fc9470e29a816f2385476e0c581830045476630e81b303d608628ebc58f0b1a0d228eac0c303e9474e23b85eea343183c2fb87f92341242e2fe890aa3a3070c44987e4868f25fc4b74345868a16441a3490b8ff21ef429a859b0f22242a8e7c5ff02de06648a051cda32a1f8a483c90703f9472e0d591c98b62075a8e3c5db0bba0e028e2c53523871e442a651518c3a45428e0c6b30dea408a8b1c5dd0baa458a8dfc3d722ad46f604c90f292171534485891112fe24ac4b7898913061f8c40d91bb8e72205a8dcd0ef12dd020e0478083004523264c388c8a36f25bc3f251b5a2b625b28d9c42b122b261c48a8574a3631f3c3e98660a35f17448a951ad931a24064ac8900a35705bc3c89140a35301dc0e251a782de070a0eec615078607728d2c5a10bf218928d1c60f0f7e20141df91a1903a45743125121a2420e0a8cfc61d07b2435a2afc1890abd46762d2919b8d661f9a8ccc2d9064118862cf84f70c41465e29f85eea32b15bc22a51938ff2454a8c8c0770381462e30e918a83bb1fe40ee90cea31f167c27c8622a31b16242c8918b8796435a8a7c5f9229d364629d8d90a313453c0cc892d03fa229e47288a6a30f182428e8634919725cc46551858bf2168c8a781c322cf2494448c97311211f1e3e587c70cc107760ee9152911b15d444689871229258e4b58962913f459c44f51839012201c3305181808606348bfc01901ad44fe29d913ea2fb186c40583d9105d45ee07a84cca2f314ec305855ea2ef14ec2af455b8826156a8bac6790e0945ce29d855a925324ac494488f9132223a8b8d0e103851e8e3d187a90cc145be16c837ca2db0b641c0516b8b7a075a8b4c34f067144de3099136a2cf261c49051658c3a0f3c8b1c1b3042544de3128921130e227c4c29136a2c316f4897515f83d203b410851418b3a14d48a048cf91ca233a8a1d14312154576490915b930e26128acc10903e9455e16c8348a2ab184c3e283b91039454e30987c5078620728a8c3d50366435a8a7c5a30c494536218846ca29725fc4be5149818601dc739514781861bd477948f5921625fc47a490d92e624328a2c5350b2e153487890d0a28725fc4c451418a9a070c89ec90b12fe223a89bc1fd0ae62072897c1ab03ad229649588a4913325fc44c512b925224ac4ba512783561f541a4470d8c2e1c32892c1e90425448e30584130ab93ac61ad85a903893ab6056911e8d4f1aa435385929d371b943964e958086035a449c9751256224a73cc12b019d25a6352872c912b02dc2f740d9800a3a5414d8e9b12d239e412480051d2a02b415a889481ab035400580d89d57063c0dc83609d4f1a94372912f04c93a9636f828a9cff092473f4e9f816a131c07d80630b253a5e34d872c9cff058418c912a9b23181c2af4d8f8f9a36362dc86cd0fe9362e059828c892717bc864849301ad23b648f88ec92d300141598e9492cf1b4c454496581ae252e24a84a90bdd251e0b0893d8086063246ec6930d71236e056913c918b10d401148c387f6151c20748c18b5a164a432c86512d122fe36c8704917707bc0f68022916305840c6485190a2001a44ac3311d5d2226032828d0c9a099243bc1ed070121d611e832905a5215642a800690d71a143824005800a3a7c12182ad052a0abc73c8e9b1d5e02b4198446f92c225e449d42c188de0b02213c3ff094e109a208c3fb0ce6151c2084867894612442f7486192ee230242ec1c510b721ac44a48578fe61fb42c9485387fe109a3bbc06b0b251dd6475871b929a259236ec243224d1b4e4bb88b08993100403384c90d4610f2331c6db0dba17ba31ec6d90e5911be4588977117d11060da834c875f090c344878104a6003417640059d4a198c742830700090cce4bc88ba800b099c00243318dbe0a32148c15905a100161488ea7000a)) (q (ReplayFast.packedGroup 6 0x20ba97cc58d08d94bde0d581daa5eb10c426552f38b9a122a978c4710ba54bbe0238420a5db1a1c21252eb81e6008a487c90f0a994ba6212868309614b9e3f0900ca5cb025c0ea52e3812e076a970c57b0b1e076296fc7c524ad4b763618660a4d7239447c926aa5b711dc26952d98d16214a96bc59103b54b564808926a5a7069c0ed52d18ae212f2967c4d922894b361de81e52465173e2e781faa59710c429752c98db21c1a963c05f04f94b16202878b22e543a68b390e8a58706741ab91a6a5830f6c10952bf9202263441051dda3ba1532914c07724514af60238422a427484c40b52bb897646b426052b992ee0a0a95bc19901ca070495ac89125014ace21580e525664a0289ed13d0a994ace472845488a7239422952b18bfa05c43cd854ca55f06cc3ea83db069149f62d3878b0ac6101422b927d08a54ab62f484b2a55709843eb86aaa553010404f52a78faa0f6c417524f83ca493a94ec7f90f7a4a72952c9011145479e3c591e6a5471fe426052a186b2070c94fc5730fc94a7638984c0a53712ac0238424a3c712ac05491e2a533010c067529788f2198294ac5cd09814a4e04a841908cd4a4688d915b235f46bc867471f88fa1c7c265528f83d60b641ea838106fa203c6c5528d8ff24a2e3de84c0912749bc44991fca51307ac10c528780320632942c64f0f5d4a0e059911ea503228447f895ca4ff49bc44990d4a4fb15c43f081c4a4531acc914527b8076034c009809ea453115c22a84050ae215bc0e087e302ce48a293cc6ed0e9d49de40292758f7a207247bc78b11ed47f61ab91fca4e710c4266527188f612b2937c19d06ae0712936c7bd234149ae3c891cd8d664732934c57f0431499e3408704a4cb11e42f741af836a06ba875c60502de43ac8e15263833207840fd52618bf218940f0925f9242446c0fd490fa1de248c31248fb91f6243a924c5f30f2e492292ec54b21de248c311486989761d34434895aa4b706b401152598f7a495e3fc881ca4ab1bd43a752538b721b34928cea708d546de34384228f7311dc26547b38f72191c3d951418b3a1e442fe854d228243bc2b991b6a49f20141de890692df1efc2ce85350f2217f486a896d12de245487784430a9149362e784bca49717cc3c892498c4643c42a65247835a059247ac8f508a549162b1924382f60c8a920c85f122d48fe2228914a47b19f421151f5912223e42d491f5234d48ee2d4816f238644f689e81c08883097c2205239815a035a8c2c8f9230a1fa420292298f16158a90dc79121a9463e8c781c4a34b01343458252a31f22448c751a3a25618a23f4c6b30fd1463e4928628a30b239447c86b308a215bc3f3514588e212ea87ec31504d60d2a874c5f92461439616c83449d4f16343fa4ea58096108a246c48d0bdd261e3e687f490ab2154437497f886211924bcc78b102d25de01e80410ab925ce0da897180c2164a20dc41b22e525ae3c581670ac125860248560835f06bc011495d8c2248a24acc5b12435253e3079184929b187487e49438c1e43a24a0c5f3228924de2d091a2926b183c8c749318c1e4692444c247111124be1238ea49257091c753429184820a4240fc5b121c91cce1e5873283ff18540ff4257847a095a314c60f0c510b5612082d485a7090416942d784820b5a168c24105a1096e11e825a84b308f412c4285847e0a12206c3fb0819103e1fd840e897b184425e454d8a6a15322a4c5350a91189e3078626903b184c40e41fb8c2a07ea100c6150401206e309881e8983184c40d44bf8c22130225dc6110975093630884be847708ec12648839256220a42cc96b10b123ce4bc88f290ab25e442a491f92f22582474c97911d1221e4bc8886915725e445546d792b21b5a47dc95911f51dee4b9877a8aeb25cc2ba48f992e625c2478c97f11e1218e4bf886291c325fc47c45d3930e174a0adc98702b522064708880923b23844a7491b91c22502477c8e111dd10be48f842e90f7247c43d4871923e21c246ac94d11a924664bb891890a325dc428487992ee21e23bdc95d0ef51b5e4a186d68c8324d43204919925e190248bc9370c8123ce49886408ba7246c2e948f1923a174a2bac9170ae9220e48c8574885f23c4217488191e610ba0adc88102b5218e441815a800f218c003485990b2001a91bc7bd23c320140f291e0a46b1a4c12ec23d04b918863078620a46706840fec61503f948c62d186238c1e188a917c01905dd156e2d6860b0ab548b60d382129043184c41050d58f7e43528c3c617230d449630e9124882300dc2084d8b848e362a756c2471d59446634491188dbb0c5c36e43af862e0eba915c6a5220d441612391049207186448142538486094a20fc3ff083d10961ff84248f1314fc3c441658a820592132c24504c90a2612382888c6b185c31a45638a76158a2aec53b0ab9158629d85608903100c240442187fe1082211c3ff0845133630c84cc887b100421e428b848e0a2a147c247051d0a36123828c899f186426744cb8c32132a268c61909a1134e30c84d2905f186c4174ea381b23a8a177c24905dd0bc612482f085db092417642e984920ba2175c24905d5431612490c4a42f06ac86f42178c3a085a108c61d0421435e30e90d68427187410942158c3a08528ecc5b3242d0f561ea91d891b7091c46d5129848e) (ReplayFast.packedGroup 6 0x16dc11581d69ab316842cf8d58a8471e041764d519aa2353426f8d5e9a9313c46a4542189b613846a54d4989ca13dc6a44d5189b213ac6a847238e4610dc265446388c619f40208424a4a316e4928530d89ba4c32a0fc59f09be188aa0ec15f0162008a9ebc59f27ad506e2cf8628a83301949ab541783660f3c1108216a82b139438994150982159c2b7862325aa12eaa0ac98d131e240449484bb0aca188aa09c59f09ee4daa361c6c30fe950463bc8874a81f1fd40ec80410cfa118c211540d8dbe1c1e3428706a04b40a47ff87472049502e02280d6a3ef04dc0a284ac94972a3452589c523ee279aa04c957124d501e007801b019d50160a2852ea80741241598f30a087410c14a82a7206d410e821829b20c15006a008f2b054e3c02a00c2b3055a410a9ffc32302c20bc29fed3fd05420acc81c53fd9e3a0a6c78153fb801600640c753f9801200540c74203840602c407d4a8983e217ba53aca9314ea138454453f790fe24b29f9c21d04252bce9f980c701822bca9facee305363b7a9f9cab9018a2f8a856cae9156e03145e94ae9818e03045744f3385260a6414b904b215a4edc7995055a1924a6281ed03d20aa0a64824535fa6be1f9a9f8c6e505154fbe0448022a7db00640c953eba1924eec067401f803e00848d853e98b4218929f3c24d27cb170431153538d964d4a9f1c5f50c454f861e9920e81f303e407b8022a7bf168c27c80770c52459c93753dd8092158a9aac5dd26aa15829edc049009a15729acc6510cae1cba9abc2650fa61a94417533183421efc2d083c326b2468e998862491ef23e444888f6a337168427b91a32335448e2d6855b22461e2c0b393569a071bdc37c8d02a7b30df41c081ef05194f5e2fb86228b8f228c48088a10c2a039421585750b8e12f29eac5a90385224e2d4889291ef16a447b90d4890f180424352c58b9a12ea47bc8f70385121e3fc86f50b56181c38684d508e24a744c488e122964b1424353d3a2b61302962d2c5102d4d5e3df9356a7a31a043d853cf8b56181c9e4d173279245da9e6c1eb04614f2e8bb917302c24f26025818ca78f176c2ee8382a78b1494365846c9b131fe43f291b50981047e06184ef023d2236308819d0f7e16a421580772702362444653c38a624efc29753c188fe008a9dfc5ad22454ef632686cea777010c023855ca41f4e7490790fba73a085c10a81b121f54ee6048808500454ede0229368a34f02a407f50e9a1d2469a979c817018a4bca9dac5a30c494ece40a848aa76320149b553af9fe60da47ef53ad879607ac1c053ab83d608529d4c57f0b1e11aa9d3d0d52256453a9d2c199268d03ce21c80f309994e8e04d8466a74319543da537b81364dea9cfc7c523414e760f381ad04254e6e27e8c28a7331e6c4a0490f8be6243a9cbc30106711ca6394840ca48f079c9235395879608529c9c1ad23154e46438893ea71f079c2f7538d833a253a9c5c471049947463c591d0a71307b417653878f0e0bb292dc1b124b52dbe2cd85a516dd4e160ce819917214e0e3df87bd17b946ce30891b2a3ef17fc0ce91f6a70316a403b926ea6ff01bc23348838856220a9bec4810bdd35ce2158d72a6f71b2c2928468a6f31efc3de8d1ca6ef4ddc153829b05663c429bbd3771df60a848175377852a0ab477c415d82ba06da9bacf310542419a9b9c04926e31a2412952b7a56e30dc1e08c7ca56f0efc1e18c388d3f168434f5171833245c49034d7380ee4ada5bfd15d0c451a7e2cd85a916fd1a7634f869d0b252dc62cb859d0b322dc25c0cb810b4635ca9b7c8e109154db62f984fd26d7261431153698d0a094a9b3c7bd0f7e2bc28eec5f323b94d960ce81c2a6c7101c2a552218ff2488440e53618fca4d7e8958622a6bb16a447c88910fce15cc0e1535b870244141be53598b8a170c48348cf919e26429abc19d23a14d562bf8212a6a710c4285846ca6a313f4313534f8b42250a9a6c09d269706ac879532da65a119299cc3c323dd43c60b69338930b26144904195a1e247920c8c195001a06429a4c4f30186250a9a3c16f129d4d163c887e48d8f16e43638464a6871a8413251598a3e053a89ec00b013d22760cc81e10b3a05bc2ff913d0a9a2424489911b113a45640fd50e1a58643848675341808a033a99fc0b3004522260598888a51f0f3c94751eb85b2202c98887d506fa47ac417533d8dbe21aa99dc26b063d4ce61a781c2a66f1e2c47c90d4a66b02b41465333a1a24cc69488920a65f1414267532d8082214a995c4030bdd4ca634487aea437486c89590d0a64f065c1a453258be6188a991c725099549fe3c8927ea643164410c489380ee1acc449531f8dd24c7605c828c919b15fc2be83c922ad229646688cb114a4c6e4c591aea63307941e08805226d4c5e0228252812b023404a80228d8b1afc3628660a62b1b643305313a2564352476c91711da1032988c2d9261f202c1c045cf81ca173c126530d81ca047a985c0e503f50cee4928891124223240ce81c3038a059c037832105020b3412a833a8e5323bc45747278e521c9c33050cf83c2433a984c1e103f9493e21e859291f7068492744898bf6122447d8548a37346e43f152d1a5a207ea983c67b21b24c1632787b0a6071a1c20f50e7a1ce1892980c77f0f614bfe05480cea5fb0d443f252fb9016))) (q (q (ReplayFast.packedGroup 6 0x30ec14a82a71c1530ee707829b1c3d30de61b82a7056a392261bce0f055e384a213c0470d06109a578c2af1bf90d9e6f582ad1b39050e57b83bd15e104f62f085df027a050c1d8838318924adc8b68c37058a0b0c1338c3b06ce0a6c6e04c3b8c32186c398861d1b8a38cc61d944919ae1c4c1e08c3e986f186430e8c7e8287050c09e8c3728760fbc30c861d1b7e31fe1618100986f186430e8dcd020204c46f84143827a513c0a18c370972329c3898c7f0ed61dc473382a31c55329e1ee861b19620b0c66b4c7f87ba30ec1618caa986f0f7430c8ca707e231fa514ca29145a1982426c0e5199d050e09e8e6328760fbc700413d827a21346dc94510dbe0a2c2ef93d905c20a3400e8143015a0fd4a30414384ea050a426c13d07ea37f46f082b91b3a011416191088b0f0c541c0413d9b7204f41ee8c371be1050e36f82470b0e162413386850d56198209ecdb928de04f40a18c49051636c436f82b91cbd050ea51946f028604f46dc82470bc2177c30d861707020b84a3683150632368436f828d003a372413f86790cc21af44264dc98b12186c30b857904de51f26dcc61b0c3a37241f783df28ee51a46e483ef28ee099c18f946f027a368436f8681058e1c126d0d4951b420ad46dc4dc99c760fc46e44e3b87e251643b58de087bb186c30e83e507ba38ec71e946b222a51d4a2c82c707c250ec16c831d0086442288ace3d28d60f94a488e3d28d6099c71d83e5062e51a26f0cdfd056a378271ed4331c7a195c71d85e10bbe44541468384a22b4454a3c8e3b07ca186c30e94a4a8674454a3c83dd07ca02b4a1d4e3da8ba4454a3c8e3b28660f741f286170b1618742bc8e3d026e04a4a338023008650f2a33c5870c36162c30e806d04be0f82a2ece3b07ca178430b858b0c3a0b7ca338164a86717842ef8249048e0e12a18c0ad038d44561ee813d1c7908f611e91149c770f9430d861d07be38ea007c00f01ad38f61f2946e9c7751d41ee83e50c2e1874a3c813d0469372e05682889b93186c30e826728650f761ee8e3b1b9236fc6f883e50b12186c2c5861d28ba0f8416c834b286250ea6e4ce3b07ba0f94a4c8dc9291651b471e85e10bbe186c30e8dcb062a51741c29431286752241f04dcba86650ea6e4cdcb07d6372271dc3dd07ca51cc71d946f02620f9c6e55461a9263672a1bc131020137be6f78dab054e36826f7c2b3055a383a1eecdef2932528406d83e507ba5184a1b946f0c2e1874a4e946f0b12186c30b8579029e51b43b4831b28fb1fd4426546d8c2e162c30e85792879518606d8def294252641ee83e528de0f9430b861d293e50de3b2945887bb0f94a53945928de51b41ee876d04ee053a1eed45928de162430d86170b1618742bc9461062e0c6c1a583dd046650dca3e546da8b251bc30b858b0c3a15e4a36833f04d652a43b98145292e51862c4861b0c2e15e4a3054a98c361874a1b83dea94f0f9430d861d294e0f94a3794592952051430d861d07be0f94a2c94370ee609c4a3454378bbe17841c2943728d152a60a7876d050552561599494a94f5174a52c2d907c1528e163946ea943526471d94991c79527e141949d812e08caa4dd49b115952661f2949928dd526e4388078a9330f941639458a92f0c6ca1e54958572384a6f7c3e51b3a51ac6f7949507ce37c2a4ac2b305720a846f08dfd1bca099c497836f28d1524e1598de0a923162430d86170af22124425876f0fe9523e23887f9282952365588ab715862b1c9988abea91704bca3754898b12162c1a6834b28ee50eaa43ccf319d61c4c66a54658e262ec28b6c5890b160d32624cc49186f186c30e8cb128ca45b461b4c7f87ea37c261dc6190c3a2b7462180e519a130de63f8c3b077230da63fc3bb078631fa624c61b0c3a312465283bb1871312630d861d07660ed4624545387822e3295bc61b0c3a4adc624945319215216652948387362ef2a40cb8d177a4c645d4547f976a0e6c64e516d8bc2177c8b6547d8ee605140ec547b80a601eaa19c0b3286523ee3e288faa8ab17542bc8315062e45daa19c6190c3a50c413d812f2865259e4b39454a8f338f471dc3e907ce38eaa3bc61b0c3a0dbc1ef54759be251ce1f38deea8e317dc98c4e538ef21e7271ece3d07d6394aa37c6170c3a08d2a36c61b0c3a0f82a35cdeb07d637baa34c5e10bbe162430d858b0c3a0e041a583e0a8cf05fc11954658c3618746498c3b078232c2a31c055289951863fa8848a8bf0cb412c545d8c3618741ef545b80aa0972a2cc61b0c2e212aa2bc7ef1089515602b944ca877186c30e943b07c1514e1de8ca4a8a3186430d875b0e61513e30c861b0ec21cc2a26c69704b550eea1d83de99af186430d861d1892335c0728ae286cf0d9ca24544b844e4b8a95bc61d256d512630c861d187232640728ad4a88f02a407e544580ae1a4c12d54378c32186c3729436a8871d7c398544183c217e40fa543f8fb62112a1ec1d9046550ee2f085df28754c962cb9324a8770b641c249858ff2261431354398f8a165c8d054378d4a1cd2a1ac91b117150ce02d80fca863186430e80b3020b019408241cba1ba0fcc108415d83960572a17c31f0ab20c72a16c6850e1550ae36f8d8a9f7323bc43942ff85fe3ee4187904a85ff0bfc17e8fa2a85316dc1149186a84f10ac26f84bca84b) (ReplayFast.packedGroup 6 0x187c424438d871a2f32a94cba5167f05bc59f552786aa0d6c5ae55258f2e31e2a91c75725f517ee203859b0bf61522a8cd5190bdd4d4e04e9352aa431f541eb92faaa3f4bec7568382aa3b027487a551b81ca2d1aa8cc80b2222545e1c184818dd21202a8ac79127a9544e35991fcaa231e4c3c88c709b2316ac6c854959c9e0abc73748c588022312996c87d024123c628484310b664cb4a4a456b8ad623c2a87c6cb0ee554363df83550fc9542e33c86ce9d630d6c47c8891119647f486a8de11d620ce419e877902b20b5c899823caa130c8c340944eaa0f10ec35546f3a236456c3795505813611b2982c6432609540e187904eaa03192432d87b0a9ff099421b86a509a553f63528280a9f7194432d87d9291553e632486510d9d445632884010cae100c88a475f89a61d7c26654f780b603ea96cc45f08ba0a0c20fc04d25b10106210841f02f6010433e8282a9eb1be43a954f382ce0b32838c29520e153c604d82809d2706f474954ef80924da29ffd3ff063d53b605480faa9d719143238810a9d30f2417654e782c20bbaa72d37329c705ec96e54e1a5ba1df43d886430fb1537e91e817b258d46de2d58d91236e36c2a6ec45f12ee108aa6dc6f9057a031479654d98dbe0a3aa6bd15b24e95356141827b0d424362803c3f1200d534e1fb83cd108953461fb83d1108948f622e923ca99f05841c051c58b364712a66c6db105d532e2be857f069153263bf8810886b10d4046846aa98f191432a87b0a98b039425e54b7a96e4f420a1c14307820f0c57353d58ff24f52429c8532019530e32286550f5d214e7cc81bd1d21017e13e805f05051a1e343804710a553060cc930aa97f0af457553d5a7aa4962a5ec5790bdd52ee3c094a4a9731a043418562a96f191c32a8702a96b0e645b054b3886a11b2975c4d927c5034e05680d281df03bc97554b199ce0f0464e54af8a26133aa56c6810f5d1a6619c833d05ae1a64040531b91424c6a166c3570f7e23e446590d506721e2c1668320a9571ef48f054a98c3210c4460549187c60fda963d2c7050512d62be84b4a58f4b1c04f507da92241f2979c79125e5529e3218264a5431684312892511f2224495052cb88d64b2c2344dc98862372297ec7bf25f9529634487b0a947133c26984310a6552863628280a223186c4059111070549168bb85ad2489017e02f8264a5e7452c47086010df64bca9d0c6452741527e121831ca93b16a40e287e700de52663568280a2cf47a48b393b4a3c306648f054978012002c07d54958b6614248a654939ffa18cc84e46f3a4ea174490346ef8de61bbc4794347868e205a7b6d0450536418a689c7bf0f7a344a7b3cf6705363db2a48d06f0fc24202a45c4010a7a164aa44c6f90e9d51e6a3c84d917f151f62fa8620a8f3135c2758c12a8ef0b7c0b2503da07a51dc1558293210151de854829f20cd51d679885471da905960d28164a8e70924122834a961713d427884db1615278629a85fb11e1274e4f089e3004519064ea89d30045112e0c492e48103112c320407f80fe000404052e383564b8a4fac323063a1e0417849f393e627d401152738a1a49ca3e7c7d50f9e0bb2434c6f50d6613b4238842b10d151be2bd8634a8db144431a857b0afe13342f58210a6c717ec9b1546b8bf2468a6c4c7bd1b1143c60ce90f0a493168492447e98b3e1fa26a8cd491aa150862729420a8230beca0853118dbe50b20e5c1ad03952e0634f8b80a52716b4949526f87ae4c428fec5a923f9218e2d4926e8ef714e4431415b8a72056a29bc5370ef522061fe8880885f0ff4217543b8c3650ea6d0c6871b4151a63fc9154a7e7069c9f9415d80ba0572a05c0ad28152dbe2d48b6ea8cf02cc14452c183664b02958c59d2561242e309890aa4bb165c2f9925ca8b3069ca2c4db18b5636c29b9c31b26e546ae30291aaa8c306aca1253c18e264b1440d51378ff20eec89b44d189a2133c21c93c0a8bb188427b892712ae1d4a6e6c2d904a2093c6e65459843a462a460c53b118112ee26f842b097546fe3ea91bea8a306ac04e881e80c3018422c843ca89f0c8c18e87810f5d51260f58210a87b086c0d381db22be020aa1dc53d080216f43e48592a7470ffc20085ad274550ce9ec8a850df22a6a51dd433146e1e4451d54338f2e1e4c54753d98df61bdc54153d59312452c40b520b87fe100c90552dd8b56181c8b9516d8806195c20086510a2245b295bc3ff0806182428e84aaa4ab0ffc20085b30a464e8a925c5191c75484e1ff865b0c9216c42ae917303121ec285dc8050ff2297a724c09d1c9142e685c909b0e7a42ea8b6c72d0995445639684d29ccf288c731c7131461397e2f9936a9c930ffc20085bb08d538f62b981fc9bfb092c15a93fc86eb0dd42f74a7d8faa37f2538ca7d09b213ac5384a7d94fa137c5374e3b87fe100404c8e138b76119a707c40308024c8a363c3ff08021b1a705c5af0ab938062de853d08021f346fec1ab0b2537c60d9834c9bc30d6c9ea4dcd868a097c13088bb21fe0e026e4c0ef08fe13326e2c5fd242615326e0c4f524a936e6285897e9b63181c2ae4da18ab2109235ec6bd25b9367634d86e10cc1335e15e8cb18dee1d3a653c5a1249531fe8a7915d24053126313889f03fd170e2e185d1231130fe09e8c3b1bde02b40e38c369877)) (q (ReplayFast.packedGroup 6 0x8440a981e7010550660298027021201ea9abc669047a103447488b29fab577c7ea50af87b207ac405861b2a3106c69ab9419036208620ddc5a70ae206ec22a455f8b62157a827c3c9209a0b641be8345063a0c7c130825f23b61eb43d282870cc141361e48dcc85fb0bf48268305215d0bf617a82fd209d37de6fa8df70bdd57a62d08628abcf23f48ad824cabcb4a0c37286a5223e1cd474d847f0ebd578e36f86db0705578626584cf087203eaaefc2a7056a0acc7964fd59faa0abc15c8efa9fab41141568f029f973f547c585471f955776353924e867b1f1419e55db8dce0a2a4bfc50112fd57662fa84f30c4d4bc630885f525e157160af818ca52b1f54417424d897e09342b79294a8db03d4a3682230bb21774266858f0421241627393e71242571448255d7834e087c10b55d5804e199424295d3889a1032ae8c64f04c93e8e7dd83111f4525f64be81e72879573e11392e2a6534ca419055cd83b609b41fb558d8bf218927b0c167037a49f21ddc7131ec108061dd915b223608029f3c8fd223656322b2c8a327ce24042b284be920b189c31485c1120949362fb86268f4f139c2e2d24d1242171220dc7a70b5e106aa36c22328d905960f68164ab2f165cacb55618a4a55829b1c59926c5072e0f381ca91ef0d5c47b4dcd848637329f5c53b27d549ae2cc926a92df06744b751378bee44da891c3572245171e27185c6a4ff166c93f51dd8b364772ab1d5630959572e23c86eaab9301bc366846aab870c5c3c087b6a98b039466952a5834256aa2e2c0e509ce570c31485c50b8215940ff92a52989571e0598418920b15a448255c58b8a189a482c0e5120a09322e7c0e509ce570c31383b1124220bc88d88fd0e1e173aaddd2912b7515b6273924c840307fc10085d10ad9506e27c941aab87139c313924d124124d63b68765095d12f627380e50b3e24d42158921097a23f44ae55c1836e493aadfc519095d38f688d915b103620842e88e3cab7b1a243db55bb9242189a44fc89f0c4d56e633f95b78092094a48bc559122d56d6406880f0d7a43fc3e587f4ab67100c1ff84b29eef0c2440b4ec79d8e04547bb55b19b02170c68d55af8a8214fc17653c1904215bc9e055ad80de494a6bac4370999241e2fb85f31ae9170e2d1819907861f148d185c30b8a241aad5c7c5120d56a62d79178a2cf168c8b34917a4ce12ca3c7c78f0f32245a926c8fd2236039410081ff0ae24932a99c09d2b511bce2e181990b421ef437995329b9314346e440d3808a034aad4c5bb27520762ad3c47b01754cae29e932aab4b073c1405329a6520c72ad1c6b30e99568625984af08ee14c2acfc089242105961728164a93f0924a4f559d811643d2acdc477099d56663cb92fc96b30d6c5ac55978be61522acac5410a7e0bc2a37c47728de134aa79c06f03b14cbe3658464a5a311dc99751d38c32474a2e6c4e701ca23f488d85d10b9a4b4220ec41d0ab94746a798924a31f13e403b918e9cff4efc73f855aa30b059c8e8513b8b421accabb84f7124a44ec8c2558b87ea0a0a2e7d58b0b9d564e35b840d2b2323a449d558f88f20a322e7c4e70b9d5636072958ca9eb0af4a7a51cd80ee473293cc70f24f156362e7958b8ae212faac4c6f72b0f0af43a9433b8d5a0cea499c93311bd46ee8dd87e2a7cb1e443f152f588ee140497a44bd9146446c480892127ca12f2ac2c6190e46465aac1c4e70bea188c490911b11fa51728cbc66121fe465aa2ec47101ca4b42918c1fb0b9e171447e892124614f9e451911b120224849f353238a264c8a229c4df08a6507a924c4f7249146e6359945ca1cf17e487394408a9b46e42a64195832a434295fc713257e451296bc57d25ad56060b7854ca3f306641ac91f8aaff45dc2b185ad02f555f60b0957b8092064a6d0c04b1b4155e615b8ffcaae713dcab951ed8faa47b2abbc4f70c5155d69988b22aae72484a0d52cf8e1e4b3a48ec91d11714b3e215941b124223f496752058f7a4812a3bc17f28ed0ede0d083b70401013e2dd8187009d4d2e04c934aaae305cc920556f8e4e20baab6c249048e0df2ab5c065004555a6341868122e5559e3c992fcaacb010c0c74905920a229c0fd51ed87ae49bc16c91ed25f5558e3418704aac316342be86cb2a0932a6aa28ca8aabf557caa28caeaabf0eb4aaed54517555566326870492eb55644ba555b91f21f8aaabc0972aad450e92c914323895566494953caaaf0b1c0aa55558cb21c12aa9c519082612b28c4c5f72311459e2fb9166aaa3016c01153458b364d12aa7c59b2a9b1e44a86554b833206845ae55498342323aa3bc1ed28ed4ba697484aca5df126c97755458742551228ec51d0e19551e66a80e515c155161d18bbaaa87147c25748c785220564463535d88ee141c258513b82ce4d724bbc5b70c0e06248db897703a9146e304851b0c69231e89d88c6aa83026c0aa441980ca03ea027c41912ee4eec9ed804eaa7f21841485533924254cc483553d8b4254c28e2c5fd238951be2c085ee810f104c2d688c5010e119a3dcc6090a0651bc3dc553b8a0618d2a9cc5230e1954de2db863488a7114c492553581520552a99c5c50c4954c62fb8624a6c316849b0552f82e2450294fc72f25f533ee2b4929e871b0e3467d552d874a0e3c5e04389873a0e7c1c48becaa57) (ReplayFast.packedGroup 6 0x10fc02a8b751f1a00a40de807d10e6246c1578fdf04ea3fac3f088dc9f7305647dc4b758cda58747e2804d0d16094c0bc843f062a3f8415783291fbe09d47f587e10d26591c91a4179ac3a3f1437696371d0e58e413a82671fd63f5c7f186650d2659447f3868b009a1094129854305e605e47f887e116ea0c547f0881506521e7ca2d965d8da6257a5bac04d0d16094c0bc8ff10fc210940bd860b0abe3e34ad481bd16ea113c7f4849b2c7d05e6179804d0d1610942a18da1062e3e347f08029037a05640bc8fb911095946b1c961d1f8a09d47f582671fae1a4cb1b8e8700aa3f8c016844d2ca20bcc7298ff126e60c5cb2dcf8d1fc206f40ac965980fa3ee44364e5385e6113433287e1102a103c35c8f8d12760c5448f8e531fc15946376961d1f8a58dcb1c82751fd63a1c2268fe3014a3fc418488151a01591630593dcac6f58dcb1cc2af1fbd58deb0e82731f8958763769654abab027c73cc013019d0a9634980572c3908fe0548e78814b4dcc3449371262e0094026803f2c6e58e4b28827504ce0a947f68f99202a591481188531fba08fc05283fb0d26015403e886d0da62144a2d8159064a0ebc80242a5854a3e347f38feb1fc63f5c22695d5037a0154477887300f958de76796371de63bb4739827504ce19bc7788ee11dd211343498055037a01f4437887311d2246c20686f90d6d58feb1f8ee305463bcab2bcfc505463f42b2ac2b505363fb2b29c6932c39594674882a51d0d593e1508e86ac9b2c140638ac0ac970a841598fc4ac9319543db53918d724e4403e5647a86a1ae2556caad018a031c5534aad955a03045954b07960e03040628c0aac8b408c2269014ac870a847f552e7a0564b9c811563f85720a847f6563d81aa58fcb1e5641956a1e4c5624b07960e031c561563f855a0a54771563d81aa3f7c1508ee4ac7719543855639ac720ac41528fdeac733fb414b8ffcac6f3b9477982991dc5450604b90de920305bc8a048a3833a23da126c8a71322228c48080e50e2609329eec04d27b958d696085ed254d58ce11c8235034e4a22a88d25b0b2523ae3ea834c91cf0b0c04b814a8e37544463b463f87f619cc20688e711d61c6c3ce863f0ef21dec42853b18f8a4ec2b18c59b24431e443de92209c2f38e471b83291c2d4c4e98993e8ac5f05bc2a5419b80a6066c0e055818f22243aa2ec22107ed4c360f585ee9bc317fcac04cfb86b633ec6f0487d8186517443e930cac5b1eacad4527d8bfe05bc0fa41bfa4fa059c0df81c10fc206ea89bc1e1226d58ae2de897c92ef08ac4bb562981260762b13c4f926d5508e1be838303da508aaa9d3f70c4d535ea2e889683cb07948c44087a9ae2422027d6270bd6177428c93bf2aa6013c0af95c50196021c8ed56278bd6177428c8417019a12b210fc1a7043d589612482450689574e33495d2ac4707ac40583d90705588631c825cac3f587c27684d719a1587e65d84db1969587612d94350d69586e3058413095543ce04e90f2ac330b641e490e5063e585e13383f6ac2b44a436f8895051d584e08481c0ac2314bc2ad8530ac1f069c108556fa30655ba53ec61b14f95836152902eaab3190caac5525a986499aa88d5112a4a33721b5c36b066a31f2114c5b704524b8aaf5c0f5282d56ae0d282f0aa070f2c1e782f09f4706840f095aa86273e8c1899502a0970c44825559186020bf2906c21b241950de1059436881f00a4333844d0a8e103cac886b8a72b08949ca51ad8e2646b494e541d8f9a0d229f1c5a323414c86304953aa5e30d5c8ce526d8afa50728abd5eb042d401e2d0926c843f087c2db90072bad402e3e69156a00f5074109408b8352022c87941c3833a0d5c0e14fdba64220ba745c5850aee0762476c7010cc1114e2cf842b08a50cce26c93e325e2248211ec3fb11d902860508ff5052a0abc156823c814302847e482b505360acc11ed00d1fc650c477440a1872e0e9c8038f9103e63ba4022826704e609d416182c51fb63a2c80580d52212033c11e8fe3014222cc151833311d24034142960d0da2499c807500780924dcc807960f04a60c54133827304ea400c7ed8e8b20161de411e88b322620b4c19a9006ac1f1914342900d05460ae47f193351dd14af6a5c856322ee129c2d692bcac1b120c25384112011582eb058f9106123e72b05c3070626403a3bac6730ee9582633e84248eeb151c46187750f3d259e4b3823aac0f033c0558210a7fb043477248bda7fa0ae41518ef882f305640bc487b81d621ec45e56058cd608ea7dcc3291f71580e0d992950bda08629b2c35326c946a62d391a8ac0316ec46280230116119aaffc90926c557f60f38210a65b03949f3932ca8bb23f488d81e128b951b6288946cabf706a410d80f10421013e04c85bb0c16104c9df8519009e119c0c088c5019649c20bbc15902ed11f623e84d2abf3005400c80fea57f136c95f55f782be07c292fc1e124be189aafac243048a09eaaf9c6030c0a35929afc5a126bd51062fc94411132248c31355f18b424982624c1e11891442e111910aa7ef4fdc0904fb98da62184a2d863905a901fe334844d00fe3ee420655ef8b421acc310912ba2561f8aaf6c39b18f157ae2de941d83b6075c02d803d2839577e2a0853b0325546641788449e871f847a151ada35a12fa041c1a722be)))) (q (q (q (ReplayFast.packedGroup 6 0x329464f87c51082328c6509257131623e45038c950d6646742d291fd06a21f8c5a18c6b0f22069c2e98c9a940f476464b86f50c024f543c88c9b0e1a121c2848c9883c7210c0f149379996331c660914319910fb61ab922083c70fcc1e583d3076220fc0f18ca5193a32848038ca283c7078c41f8937034e020c1e783d307da0ec45038a19977a0e6c6794a078ba620148798a0717722acc5dd8bad0b421ef42fb9626940f281c6778c8d2872336a2e9c18923910fb61d885d307da286450fcbbb072a2e9250cd203131e24a41c98c792a7a31da2e9c5d31779281e2fc927522ba4fa20f1c83f07960f3c1e981e292fb0ec480341e383c624de5da839b19c9078e1d881e316a62d448038b4e83c7168c1d881e307da4e7c4be43ed991e401c64641e3876232445de8cf107da281a043d5310ace495a041c1e30796020c64e893707362ed2041c083126e0f2c0438a139086282e1cd8c9e810f020c4218bb6810724dc1e583cf010e24dc041822107a60ec41d68bbd0f8a4b7c4c588f910822ee42d48357233a48845d69539176524de1e98cf30796328c0f189371082339249bc1e319ca210c4028083079e33bc67583b10f7a49d44c588f91196323c0ce835723fa0cf48ce86ad04aa1c7465f408381062d4404183cb126d281e65285d3872631ea0f1c1e301060f2c1e985d316a2328c679897d98fe2eea2e9c0830796174c49bcb4307362c7a2e9c3d3079652142d181e307624e7a1f6c19d06ae453c8e8894e83c70f3c64783cf0796021e63e839b174d020e1e583cf07a60ec463780870106078c1f685d318fa32446468a09100a1ef42cd897d0b6e397c64445d3810631bc1e583b10ba617cc2cb89370f8a4ec49b587f9194524de1e982210106078c2e98c6f19e24b940b38ca719e5174e0438c6f18da08842e992e487db020c0d38221237a31bc1e583cf07a60ec45178a071416284c4e687c5100a16642ff936b1432287a0f1c083034e08848de8c6f07960f3c1e983b103c628bc5038a0b142627343e288050b3217fc9b581e31082287a0f1c221034e45ac0b38087010646f463783cb079e0f4c1d8962b141228345188a15139e1f1440285990bfe4dac510946d2852078c50d408784420fb41e5808718d62ea41d58ca2810f31bc1e783d3076224dc6488c8d18d220145d3808723c924de49b8c7707262ee249bcc81126e31b4639493798de32045d285ff07a624dc63d4c8187a60e4c5de8c6f0b36480c8da959898df31bc11081a722be0f2c1e783d30762020c640859f196e321c66f8c9b0f8a20149b585f9176532de0d38cb58b62512a640d1bd142628544ac8cb698df08840d3915f18da287c510895919b131b60d38a198b6e512a2e9ca21143e58ac67183d319ce0ec40b3914319c9078e2ff85350c2228345188a172176078c2e94083834e08848de915f07961354a1e9343143257fc50f8a21193a32e41f88ccf0106135c078812719860754066802302fe0e446394a19a87a069c11091bd14320b246368cb509ca32ea636c4f709be334250cc221034e457c8de943d19a6286426a83cf010603c496291bd19a628644ac812703aa076c0b380430b7a008c65e817f18de137c6408cb723ba31b2637cc85199a47746374a199426137c50c543d89aa069c11083cb01ea08442f581e7099a15ec200943d14160e5c4e655ff89aa08841f892c4a68713540d38221237a0f4c3869429284a210442181672c3e33146658cc9198e242c66052c5812e0552669ca1509be286a65eccbd09be334a945c27b26860a0a8a0c2c307ed0fb60d39140859f0efc3e282cf24050afe15f83b910fa0fb220bc46d08d2105c462523f8856138438992c5251545a60b79190919f002c12942cf919e0b3a891c19d0f7e47f491f8862a15f14ec89190ae859f0674167916885cf1f441738348a78306242b051dd8f2e1efc1a891dca577573487251eb879a47aa94ec1892c5921f68ad88fd0e2613a49e0456b89ba21f226dc7f90f7a136c238929d0e2615ac95d55dd8f16157a2b5c56b131145fe021917f031d24061ad890091eb05bc48545cb8bfe169c47a962e8b8f171c2ba85cb2615174e23885d32bfd574e2e58574a9af07848ead4d723a946462d39190a9e3163426552b581ca138c2158199256a46a2a62d3db26e1516e2d392b380ee4acaa1ac245048609f29c7c20b02011dde3bb95dca63b15049c752538c3a0f2c0f585ef263a0e0a91ec275063d1c7616194f08dd71c743755171802e00840db948aa1e30f441a6456983f624842b486229fe314642584e8d8b4643c2729c1e122e1342e33c87550e0921ee10780b1097357840804493893648f2142c0470925029e05384b910f60a125bac1bd1d19237634986b7286a44723b8c5b122e519be3b8884e82f3531462240a585463f8c46e8fe702f210fcb0e8fc50dda0abc7ef827304ce3a1c7eb802d00aa19bc0529373062e0bccb2d466fac3a3f141578fdf04ea3fac1338fd70d2623747f382731d0e00b40bc84690cde10fc7f892530612394c3f086b912761dc44748d0b0df2574a461c03711852376b0e8fc511ba3a1c139963891bb3f8cb0e8fc5009a1a2c12982f302f210fc46e8ff126e60c5c7c68fe1005206f415781591fbe099c7eb80552cb12376b0e8fc511ba3f5c133963891bb19b4b0e8fc502f2) (ReplayFast.packedGroup 6 0xf0c3e289eb0ff24dac2cf8fc0945f27cc30f89e5113e286c81a8aa514a251ac94885c30b3e2484517924b14f140d64f981e1113e28c40ee8a0893e7187c4f2889f1cc6286c0088021003a005c4e58a0113e61f1481a89f713fe40ec41f89fca0771c4c951898f1252453c31089b1249627e281ac7c5077240d492589f90b3e46844ff489f9cc6227c4f75035939626c44c2819d06a64d1c4fd498587fe004401085af0c1645cc4c28f938c16382a44fc8310c3e279441a8a1b26b2548450889cf1412288c86984e5113d398e50d8f93126e45445048981139e195c32d86510c9240d47318a28a06b29b4813c3cb2281398e3e287f9142251644d9914f1242456c2608e6318d13f064ee85a3249626ba7c9c2211cbf26044ed83ad14d526061d08980947b453c5174981874627aa0b6c16d130228f22b2c19901ca139c2b292308ad317e40f084e701ca15949f385689c93007400b8dfd81fe0f52676c3cf0366085c8a080fe99bf286c32b86510e562a943898f9b0c663f0266dc6570cb619443248a2899b31e445454cd18e0a12aa666c16702de4efc5474ccb939e195c32d86510c920e6c5144cc787a64fca2b5c9e315b229cc03b856a998305bc7c94cbd81ca11344d24cbb93821e444e34cb995221e445524cb7951a1e4454d4ca58f2229e2650ce631539327e83282a72075326e82f82a7206932664d492551525325e3568e48992b42f431990269923182c9094c878a7a10042d88a7c990b088c293870d14d6477c5334c839b624dcc96e4c8187b6580a290c3ff080216cc290932e98ff03fc10c40d9820e004400b8a51090e0f3c0d985b9283a027c63b80d9107e14c263dc16f143931de4e3807714f126061ff816702de26045484c7389be13944ee89e113cd31be26f89a4917b37f445e42fd85fa412c636c30905f931a641f8a229433137c9b549e5943227943028a96943317dc50c4b478446461a5a2c84114212b76532822d134d28bea0f8627137a135427286c7138928662fc89ea9427069ca1d4a07837a114a4f0c5250d8d26363898f9a930b1eac0c649818b5e1eac2b049378f9245f4418935892231eac2cc48f78b621572460c61d03d64caa402d3592a411c462d095808ddf08ac008802128c258640c946d78c0e484a2e9c78b0b3316c49e04549acaa595a243c7cd0c3a06cca45445b8bca177c2c944578baa175c34e442fa7ee188a1b6c85911bd0ce60cc945a83c7198c8ba40838d12570a02cc3f306da01641e5947f06da078c04183cb079e0f4c1d8842f29060ec41e983cf0796020c0f1836d085e16641b683b107a60f3c1e5808303c610bc3ff85f707362e9c3e293e328262c7c19c8bac885f17dc56a8c7d194a327c27e87c513090db602c836d03c6020c1e583cf07a60ec46518ce519e62b846759379100a168427e936b0bf22eea1b6c36d00b2020c1e583cf07a610bc6518ce519de33cc5708c8f2406263c49490cd16a2069c8b5818917760e4c63c442f83c633aa1b6c1e319d60f4c679808307960f3c1d8836d19462b846478cdd100a1f142cb936c86db01646724351ac863bc202cc1e3079e0f4c1d88a0706a224dc5178a1908ae33cc9bc8cc91456289c6758c8f08b6337402c8b510673069c8794059a4ee262c47c859b0a6a232c4c68989100a184c0ce835721aa47f419e83390aea1e543c686af00b2096c45988b711e61bbc21784730e221b5c1b689e088b70ec4503893703c628642d9845719d60f4c679927713160f3c6478a2f19924de43ed870d0c0e142466a845b257e2d442b888f688af286451789370fb6281c1e783d30762115c2a4845b29061c3428489811222320c2438c8488b71c342d9861d034e4b4c2e9845b08be53844604981968a121c5a34911a4b2262c30385b3114515260f183cb14262eda22bca0703c6166450387ff143228bc49b83cf07a6115c6488cdf19961efc2cd85fd0f221bd46e2881702ce260c4c0891111f215243f190d5080a1ab4a998b5288af24dc5038a2f0762115c2fe839b0f224f5437a8bae94330d445038a19197d28be1a891d9197e281c1a891d914330e6c5d6493795ba31b21a8c3d306a228645034351945e078c1e783b106a2322c64789371082323249bd2590f7a46d45a1435183c60d4467581e306a2281c2ccc39b176d0d465039203131623e43e28351033a4bc456e898b112228bc0418ae122d22eea1a8ca072406262c472898921de28bc2cc835101060f4c1d88c6918da1f6c3598b51034e16dca1292d315c2059c03784fb26c624dc8f986092a763352636c84119dd31a65039203131623e43e28a2f16862b76503839b15b92d0e2cc86b327c92b764208bb8945f0d445038cdd08af0e6c5d94351940e078c04183cf07a621041a88c9115c633c46768cf308ae224c5a9445787a6069ca128189072a31ea1a8c8410c0e281c0f183cf0762201422b8c8f19de33ac3e292030b4a1acc4c5920511f20d441ab87e318f257745a84457940e20141f8884103c6020c1e783b1145e496422b898b19162b744488b4327022d325a1c1e3034e50940c48bb7072631d2517c39b1771115e38684d50b5610fc92c85a50f7a1acc4c5920511f223943f1878b25ba3644202804b08a2115c215806f25a628bc5a0807715a528be1ab8b470a06537a503c1e307960f3c1e983b118fa)) (q (ReplayFast.packedGroup 6 0x26fc90d8a7e87bb11cc205845307b207ac00e801707ba271a229c40b07b207ac00e8017074a114a205c40b101623042f880730b421894492889111f2248447e83ff143a0e745048475a1aa25ac0e1439d9016230430583d903d615f42bf85ad22fa086438780db0739102e40588c10be201cc2d08625124a224449190ef08e6102c96191c314a111ce32f88e288170f640f5801d002e102c229c3dd1375102e40588c10be201cc2d08625124a23e420489c72a9a26da204c3d903d6007400b83dd834e483463f43c594e6277452192c313790e7650d8a71271612fc2158a6e866f0b64994432b8e0a4ada15fc1e103fd08ce0528ffc838b29444e38353057d068e1fa8f2e80e701cc5128981168a288206fc0df14bd067e2da8b4681b313642fa85670ade188c96a914480e701cc50b8a25033e036441a8e5e81b3288c518865b0c92195c3288a1b01b228a20cfca2502db20fc72f414d874a273a071ce671f01037e1d289d881b317d4a474073944a05344ce8a1b144a053430f807301b2037c071816d046a067c4f68569107e32820cfc14d01be187c06c816d046a20fc50d84bd120905b606c89ee81c720d411a40df9436036406f8017029a007407e86511b7e38041328f5513de28242738f59065a171206fc0e513dd03660fc814d1436007400b81a701b203fca2440d9945a284c5188a1328b2139c30f89e50c4e24848ad861d0b7a069ca4587bb090e0ffc3fc881d09820ec438996330aca036c1ce80d901be45544ed8a671f2606241d58a3481bf0044010801d002e037a06cc4e70022008400e801701b2037e32083a5148103662cb85350ff2187c4f286271242456c26087170e2a207447e89250b7a18441fc9155132e298c2159427122a11d419b819f0346036492e845302ce53ca06cc4090816217c920878f0a6d01ce4d98a2500e6053400b81f9046600746fe85a31436139c30f89e50c4624944488921002200844c2818f029a005c04f861101b21cdc29880df033a287429a80e313ba10ac03b91a9122a0cac75140e3833a2494448892321de24848ad816f1bc246449b28a7914c6204c41a83dd14f5037e0088021003a005c5218641148e01dc0b78e8481b30044010818f002e027c30f801d01b2322c5218641148e01dc0b78e83107e08e206cc5a309ce187c4f28623124a224449086110022008400e8017033a03644e989dd13ce14d42158831122a1f144f640d9833a168c06c816f14e62a348d48353107e299a06cc19d23224d9453b883f14c501ce51282330b46286c273861f07fe10042dc839d090e27944c28623124224948ad889100e6279c645816d033a57240e040738b46286c2738a250c3e07e4119839d0b72121c0e289e50c462494448892321de24848ad86570ca2053411c88350e560f2c1f28011004226140c7843f03ee120c66583ff0ada21f438995e701b6038c06f9289032e0f144f58ccd151e03647de81c11bc23a341ee80730ba218fa1e2c7130b460fe40088021003a005c3fc92a307ba50543e187c10c82265452383c508e637843cc89328adb168c1ff8a9113da294c0b78de1033a1e2cad681c08acb322c54e915514d1071611985b9090e0e740fc85a31436139c30f83ff00220084200801d002e27944c28623031e2484492915b112215940b689e713d619040ce86cd08d601bc0e2835313b620d42b689ec82db0e742dc85a307fe10040b78ccd151a291c0ce86cd08d601bc0e2835314ce20d40b6856d8e261f149514565943624dc9ac8e671f3512f63898a22846707e40a6861f14360044010801d002e03f44f289850462063c11985b9073a12f44e589fb02de26346e987c9100a45c225ec5a309ce187c4f286231242446c1ff80110042007400b80e50aca06642b6930b1eb63d3c38783b103c2274c4f385470e263d8c4f687eb25f508ce2d184e70c46248488d80110042063c30f8231002e027c1198199261612f40f089dc846727e44e589fb00ee08ca1eec7130f8a13021cec5170d8d08ce0b78e82829b05340fccccb141905364e789f3029a08cc2de95cf03f108ce70085d5035616f41ff840322c247dc0ec41f993e6227c1ce814d1c02175492583ff0806059c0fc84ad017a334ca2041f98c3e147c425414d9436187c731889f13ca0e744e78a3d124643bc490814d046600440108985031e27cc51881f909ca334c4f08a2283f307e43898c6883f338f4af381f9143a26cc2cb8de121d21e2c184919914090536008889f004226140c78a1b0cae19440a6851f0e56273c5188a230e263e6c63d89b2829b004444f8021130a063c30f839d13ca286c32b865107ba1cac4d88a3d1246249444c8891029a13947ca901f0e2605b44e4414d938a053454649b198e627b44f38713203d0f764c2861f13ca273c51e8923124a226444883dd029a28721eec9c9138e44dc41f89ba829b165c0f0819924fa05bc93081c1017a036c037814c873b398c44f89f31436004401089cb073a0f744d8898513f6063c0b7898d13c2147c4fc84df1f2926365008a1b0cae1944395898d13f90f762de92e2873b398c4f9839d1cc6272c4f98011004227fc11389b1130a168c4fd818f075605bc48789f10f1646621cec9cb0c3e27dc1198e0107ba0e744f849f3913e187c50d80110042007400b89e513e628bc63989ed0c82) (ReplayFast.packedGroup 6 0x7e40398a1b04121bbc1ee8a8f148e101e0ee883b15210f761ff92dd139e07e450d807301be082437786110a6a166c1ee842b080e29443df81a10aea2284867883b1549101e03980df03f2273c50d82090f2208ac41d88431436195c328872b1cce40b21eec1e114f2290c41d81dd14f508261ff92dd002200840c78209137a0f74539816f113a3e7411689a484130ffc96e8209080e210c5b780110042063c3ed8cb729f21acc270840914fe27040cc832b25662b62195c6570c920caa204c791138e05bc2298f97045a26aa203c01107fe4b74010818f07ca1f6c20186570c92101c2448609108653e425f840909aa334225fc9c7153605bc3598fc2891300441ff92dd0042063c4df816f113a2b747ce440980220ffc96e8021031e1f6ca7c8409138a06640b7923b1f7e11347e144098d663252203c3ff25ba1f6c4218a8d29f21acc204420988560ffc96e8b6f0c22135c1048407151e27041d5856b146e08b4b0c8e032042291c29387bf06ae12fc525896d25e1101e26b801107fe4b74010818f080e122480c8fbf018608b40b789988413120c0088021031e0ffc29b8791080e08244e3822d198114de24187db0cae192454789c10ad608b44218703196e53e48e04521a87e01ca25eca830e262a1a229c4e31ae510262708c94874b0a9c794439d9daa0a9c768435b818204820e2ca09266228c206fc1c5199601cc204839d14b2037c53089d91372297c1ad8a57120223d425e8a5486b7332c0e28a1b00e610241ce8a5901be29844ec89b90b520ffc96e878b074a332c1ce81c514b210244dc89ef00e6007400b835b06ae295451f822519d90e961d28d8914aa1c4c25e40df9076037a0e2c71513de007400b81c522a214dc1ea4209938e26ac4f58a8f150a29e463b84dd0856101c2e541c593de07ac00e8017038a114c10443ed802200840c78a1b138e26ac4f58a9b151e13a40b78cde84130714104898100e627bc20487db137629ac52089db134629a43df835723be224c5338a630c0e42bc42341c58412260450d8ccb00e627bc20483ed038a16442bf918724aa4d648be8e67204e29ac5328a6910d2298a104c98100e627bc2048209106e210c4dd8a4113b6344c1ab8c848413286c03989ef081207ac1f6857f199607144c0851b003a005c290820908a703fc9ca42098022005c04f801d01a226ec53289db1346452453141c5832e088c11282090e2e0714405862d118107160e289c7074a26ba0e2c3ff06b60714320845314a636c496e87bf230919060088021003a005c3c783a50c811e3e3de839f077251a4758898a838b004400b89ab14a22a940e283b91536148404f888d14f11c5e11283ff137629ac52089db0f7e0d5c8d58a671b62461496e43ed93de007400b83ed07b2467c9448537844603fa1f6c9ef0812187403987db29f616542d985ab130214dc8c590d7137629ac5208a6714da0ec41f64537844608944d189bb14d629045338a6313b601dc0ce923a881327bc30e80730fb6069c29b84090e2a16dc90494fa8e2b0e74510440993de102429bc9ef073a332c52c8ccb00e614dc06fc0df14a9174e47f898b247d14de0d3861d0b6e522c3ed865b0ca220ec53087d914be1b5ca308a5702ce242c25ec84314b50e764f7839d199612f4a2c8a0c897b332c25e8a0c897f1efc0ce8914897b12fc03985a10c3e286c00e80170796174c11087150a6e18a44908925112203fc1ea9289097a0f140cb85910e2e01cc65c88390ba11c5e21585a10c221ef448a8535143914de2738c6e897b1c542e9822100e612f429b84c08e2b174c110801d002e37f42e983f50ba608841e581eb097e01cc3ed83ff003a005c07f92890afe159438a80170022027c94547158cbe176c8e38587062e158232fd1730636157231fc315062e158a2eac18d0ac5174e1e5801d002e4eac07f83cb231a187c2e882c907ed174603987db0cae194494f8844897f07e425f83cb0acf08848a044bf8ace12fc3c581f900e6168450d83ff0022008400e80171c9217442d6855b0ac245cc0b385f10ba6188c491892511c223e444885d508ea19045288a4508e2030c9d945d58b42070c4d045d389ce13644d345d1897e0044010801d002e17444e980730f2227aa2e8c1f90ace12fc8a789251122392403985c58ada16d61d68a8e8adb1e449618a508acf12fc03985a11436266465d84e70f16156c4e389af137e17dc23892eb0186248c40a936e897f07e403987db097e16b42b285ad079607ac1ff8657003a15b42da85670ab916d618c935a8adb0ffc32b801d22e6159e14693c68acb0ffc0088021031a54042b044bf83f201cc50d89b3097e088429b8e49098114de03985a108e643444928e4911f243544ea44bf8b42454426085f308e612fc4ea899b0f7e0d5c27393608983291c9d389e2897f462c2bf83cb275645442d083ff080217cc23989d50f7e0d5c9b084d509ca1364233846513ce277c0938934897b271c1d689ae88e705bc487439d93de07e41ce80730fb654aa229ca6d15222a944f6890113910f766528a72873b202c46085f100e616841ff86251242249447e88f911220f742398453073a276c4f589d508ea559ca8689af0ba62742229c80b118217c403985a10c4a11cc1ee892511f20044010801d002e276c4f589d52a9e274a205ca85148a))) (q (q (ReplayFast.packedGroup 6 0x17e4af94489a22a01c2240d16d00e111d605c84808837182c20d44559c1e01c2229d20b00e111462b88698883b202ca8f440b8b4a4732166c19d059910262cd854c880f1864a3743f989ea53d2020d2d900810fb60f7911087bb187ca3c43c78b3e55da1e2c09b27890eee01d92fe86db06f403e436b85560ac476f432b8c161072138c73b1915093630e85ef0b0a084a0fcc6452c91077626c8b0c838b091c005801d016643ea07ed46701f905ce76c8edd05f63b5a0a6d025029a1cf43a09022829b3ff439c8ffa81fb08540f4828881d340448028fed06d63f72071c5f91891037e8cf859122f902fe0c980230352256203ac5ff017e05cc0fa40718cae196c32886491452053450889cf00e203a2039c1ab196901c6039807101be273c0f08cdb03ba28c2039c1f900ea038c524807300e2071406f407180e207e41e680fd0413089c8a040fd907201cc4e780fd1262249447c8921223617e42d081f9101601c406f81e114360824126819504e226ac56c9567190e2682138c9311242446c2fc81e10b9e4c2c1d587d503422942126c99f0b9e4c2c3ea81a114650826498892511f2248c8a58921223617e42d0880b03c21f6c89082090ad2560c2e7930b0b9a1eec0d08c8b14a229148dd8c910f22291a104c5a107fe26ac4d489a10f7e051caf787e3192e26920a3c78b0f22166456c40fd81c62882038c07301be07e44e780e303c201c407e81c5152e29240ee8a9881fb01d4074ccdb0756281203ac3c90cae007416c828d06f901c60fc807110722012038c1f9079a202c50d807301be273c071807100ea0ffc4d985a9033220e45498c8b126203a41ab89250f16253c47c889102ce11d42b1857d0b5a182c4178a7714e24b3c54140e9a74e282203ac0fd002200840c787db0cb628ec65d8147066e24c449288910b8901c607180df139e07e403987db0022196c0108071031e03a419b80fd1976051c4988925112215b452387bf06ae466c03a83c4828f336454b40fd81d20044010818f0d3e196c3ed86490f5e466410480fd08e60cac8e740e98d3e28ec0748147151e0eac51b414788e647e451c40e9938627040ca89b480eb01cc0fc89cf01c6195c03887370fb601d406f81f704620044010818f0cb619243d781e10e0a03a48cc824d028e32ec2da856d111e49f2126c3ff017a031cadf840b1501051e34f814704130eb44e3414781fa43ac2398a9681fb130454540e98c92195c38282c30136196c03987db0f5e038c0fc83ff0022100451d852104a640f41e6827b1faa48ac09f92fb0afa119a03ac73700e61f6c07181f900ea039e16194d280eb007439b8657002219240678705051a58fa038c73701c607e406f81f700e61f6c1ff80110806195c200801d00e208c403a85ad01ce534c13c80cf08ce14bc9e196110c16245a073c5ad01c60ffc00884030cae100400e84650a5e4f0cb08860b019e245a03ac0df03ee08c400b801d01fa1cdc03987db14360ffc008809f29f214c403a8e8f20363d7465e901280eb1cdc50d84e514e901c60fc824d04120f3432b80730e6e1f6c1ff801d0ca2192400b80710d9e16b404d82c323d60a3494593c70cbd01c60fc8209079a0ffc20080710b5a4e8c2358145028e0fda038c1f904120f3440c810701c601cc39b80df139e0f946658a1b04e217441dd87d514421394498892511ca24842fc85a103c218441fc83dd26be01c40d083572be226f44c980e901ce10ac2288455122a00b403c853910a901c647e911b0c220fe45218a51136e265421584550332462448a895d00ea01c41e3853901ce0db21eec931124a2244490911b0bf216841fc85730f7e1f74af89309078e26dc4ca90cb23d203a407388df005205a442c43bb80e61cdc4e781f90ba21eec51085a1225624c2195c357149109c63598a14849b07e410483cd0e6e038c03987db0aca15f42e8420981c601cc39b943e81c7286c32b865101c608b4421832b10761cac73386490cae1c0ca19902881c7196c32480730fb608243d883ff0f5e36c40b381f90dae16ac3c580df139e07840fb8a1b0cae100400e8651002e03f4421883b0e56093438683f3133a03940718a9b153a0f740ee846508ce322c13890e481c713a4071424d8cae194439589cf01be005c0fb801d01fa187c0f080731436004426a83bb0a2a027c12689a5135226b42d286b30ba61ef4aad424d81ca0fb41ee824d0e2631dc74043dd938a0f7453b43ed94f627241eec5a508a5093607291ad049a15c498543bb89aa273c06f81e100e6286c29683bb03320f7498594d7114e2a1425e8a8713224a321eec611193226ac4d389ad0c0a136a1ddc1e1133247544df420987fe4b7406f81f71436195c00e8651002e0824421925501fa0f7454d89ab01ca20ec1f68aa50e5608ac1dd43dd9076101c0398a1b01be07e44e7820907ba1e4400b81f7003a1f6c421925501fa16cc30b86570cb6194432487d90e5645c411591d91ec640b425e870301ca40ac37a89a8880f01cc50d80df03f2273c10483dd0f22005c0fb801d1086495407e83ff25ba195c328883b0dde1cac20389ad113a2722203c791080e266447a89a8880f039444e8f890e2627121eec84324aa0ffc96e81e1151e2a3456c84e907ba291c41d86ef1522270412694c087bb0784203420987fe4b7406f89cf03c2) (ReplayFast.packedGroup 6 0xbf66a087911a7d0486090847f01f50806ac882fc8243018c0338631024105b6ad08532826b0c4c183830506123e92090c6191056164a08fc3ef2269038e1bb8374804f009c08b807a81a305840c740c3a8ea3c9a010c1eb261d004606180e30042212420080710806030c51080e3144a28b406884d5004228c4090870f09a6036c2d085f70c4624b443f80110a2626742858a150a0a285c09a89cf0736047c506807728b226ca010c40100e2100c008872509a6036c068850b142a28b42828a1701c628940618a210b4213542fb8623125a21fc289899d0042047c4e74021802201c4068850b142a28b42828a1701c628940618a210b4213542fb8623124643bc0108a1d124a23e4289899d026a01bc03b89b3034e321c40f8a092ace281209ac071002203442898403080203a600e801701f61d7a071c16d002103460618a210022195c32d86510c9203440718a250d8e285427c80e91339038e32b865b0ca219240718a2881a3195c32d86510c9228a400884551462030c51080d1142201c4200840309961c3c26680db0ff2048451286c7142a4f5c490915b040251a440d89ef14120ec41da81b3141a402c1cf8a04824317dc2d08b7f2519034606886570cb6194432480e9945201c42018401099a03d44f7801108aa28c4265870f01b6030c51087f901c628943638a150b3e273cac69261124215cc9e940e3818628840088455146201c4201840109961c3c2d0928d131e24a4ac689ce81a3004422a8a3100e2100420184cb0e1e030c51080d1142a1b1c51285a1145a54c48ae928c81a326740618a210022115451880710802100c265870f2836248441f915b145a4a3451240c3802220f40388011106e28c451287bd0802100c28784cb0e1e192451687f9251a26244c590ef229623e40618a1d0f2217f440b86ed08a6166c3f18a170d5a00844788a14818701c400888371462289420084030a1e132c3878a2d251a262c44888f907fe4b746d886d710861e2c0b389b319f62842010c7910bf5004632b86490042004450b870508a500460718a25144628b437a86490cae120c381802100e2004400e8651139e17342888509133a034450a86cf01861acc7a440e381c620cc01040e38042288c03880110806195c200801d0ca2192400b872d0912120426580fb133a140c50b89811422089451687030ba2273a010ca2300e2100c32b84010ca2288409080211422038c39684891462132c06d80f50a1a27bc50a82012ae5038e51680211422048432486571446288403884030802038c4f780f522f6134c2668a150e1e135428385cb27ae285c381892712ae0f1a071c021142204845118a2100e2100c20080e9142a13dc09a8a170a0e173c26689cf141a036c1d980e2826b192432b8a23144228b40908021142203a450a84f727ae249c4ab8921223601c4201840109060e3c37a8703141a04d41db84d30e1e0f1e3a6874f080201c420184d30dea20b41f48570876f01c406d84c5076e5484504413580e20ffc2018401099a132c80e90b30e1e04bc3a6844d1d5d03a60388403026900860908a2100e2100c01089ef01d204d628692731c76036c4d985a3033249844e740e9804227bc09086510cae28840388403080228542cf80e90e5a122451884cb026a04cc2838a170bea468c98c8a09141a048e1e483f681d3288450a8a2309ee00844f7812100e2100c20080e90a0e13344e780db0a9a038c0cc83b1041226ca074ca150242192432b8a2300e2100c200870301d2132c26981350266053441a94f881d31c3c5118a21142e51f4493895709ee28b437a85a68043048403884030cae196c0108401003a1944324801701ea0884a0b805909a6133424493ab04ca0bc4283828f145a4b242e580e88243288c0388403080204841e385330246132a1e3ce5f144628844ce8121142a0f1c4938957125a21fc49284fd0b6a036c4e7835b857a0d6a2daca15144601c4201840109a612243878835144a568c516840100e2100c269870f099a224447288f9142a288c32886490fb61b3c35987510b6a171464889b28b6b28943598a2d0cb6192450e87af0f2249ac0878f848b4f568c41a8a24824716d451641219446267415e8a21133a288c27e807107fe10040908a250b72174c06d89cf13ca169caa9892d018621fc50b81230a024dfa2e9ca21133a288c03890e3142e576449389570ba628b2090ca211446267427e807107fe57a4496892710fe255c4e78a2d0ba6036c09080bd0186285c28092f524f212ba2e9c0710806100426990e30e1e370450b45d181a2451a2e7c0710806100426680f513de194432486571442132c39680db07fe28b466889cf0bba182c50e85970756498450281a124de28222e6ca25144601c420084030996194432492c9142e173492a86cf222e28522e6ca17139e004400e899d01a213d40618f448b9701c420184012646141c9ec45c589aa16a403886f5142e14043059229142916d6387899d144213f42fb85a7124e255c66b45a78c4e28822b8c3ff2162100c0388401099a49cc50a844d1d520514808456d806e1dd22b5c22127c115a6016935680ff00b403f454d8bf2497a29cc5a7231d11ce2cb8472838716a40e1453790121baa296c1ab11d5149e11388e68a431674b1744db8db2342a260c59d1bc112fe33988c2897b)) (q (ReplayFast.packedGroup 6 0x15dc40a8e2f084e389c2a3817d037a36146f1827707e638b43fa839907061f84694417d846a2054717853b084e389c2a383ad006e01f4179817d111644e447788d708220d8424187e10e121d9471641599baa38840ac8e23046a01f417980031c12090c0de8d851bc60e7c13482771b8638547168329288a22cc89882450521056612b8dd51c42056471183e500fa0bcc12c8e1506520d7446888d30da6218444382d502ee18e4000825c84b3095c11a80031c1216142bb826904d636140ec824b1c5a00945944257875a17942f3838504aa388471185830b0a38941a4832706ca343a122c36507e6389211acda500f20ab470e407d8006382429d85412af6150429f85e50bce01f41c282ed07060f241228da500f2387471183eb1baa0c1c0f98bc280fb14fc2a082ef00fa09147118da51c42000c70485830b0a0bd41a5823504d2361203ec07d048a369212ac3f31bc5092e29d85810aee11ac236849b083d091603c8e1d000638249db823b855e38ba03ec53f0a820bbc71080031c1201f46c282691c2a388c19482f5061637540f98bbe80fb14fc2a082ef1c4201f411ac06f000638242c285771c4604846ea81d903e606f459041218a761504abd407d85ea388a03cc0791b0a000c704807d26e63754014826704ea38547118e2d00aa1a4c0908e27089a0db443686d304ba0c9419483af1c41048602a80031c124dcc6ea80290a7618ec8d2843f05e60c5c1b681211c4101f603c80031c1214ec2c085830aee38d411a826704ea38547118e2d0fea199c3f0807d083e18ec2368499093638bc15c8da480fb38b43498d8500aa000c70485810aee389c235802d089a1ae449c893f0da621c412e807d069e0ca467f83151c4108d671180791b0a375401480031c1214ec0de826704ea385471680550d26199c3f0840f1c4e18ec21f939080f3000c1398e08802f1a6c00b40258a76009201ac10700f500c622685688007388c0018256802f14fc29e86792629000e0188079006a38c42f1858100060f9c6f18e25002e1d84416837e8007000c70a80351c6209b46c286a5048a14fc29e85810b0615dc15586d90cc219e434086831c5a38d43fa8e2708d61f842268d3882931d6c36c872e80f3000c70a80351c621a943b0872f0db20aaa01ac0310e1e000c70a85e30b0209b41378e2d0d2200d439b873f0e7238a4717814909a601e20a4c5e50b06378c00b8633105e212a03ccde30b0215dc31981490a5e14c424c846a806b0c146c2802b2c0a22bc48d866b0a761ad435b87e1087e113c2268e351c52389c9818499055500c61fa8de2804b10fc226844f1c4e4bbc7144003860a00d429d8025115a21c400186770ce219d43358e271c5e38d4716842708c636946c2803100aa0bdc03d8079087e06f46d08dd4800700d411a8003002e378a001c2b31b4a000c1948e21049208d41cf8255049609ea11ac2b31b4a08d411d81371bc508ee6f1823b04af0a9c70e423b846a009411d8e270072370c01a83ef04f108d6012823b1c4e00e46e189671c62015c01a82b31b4a22b44388d85046a04440878e291bc638741f78763105a0ac211ac235053201e2001c2b31b4a009445488610da6000c6c2805504ad000e12c82570c72000c02b82d51b863884124839e861700f4aef42d18a76150401e830a84770b4411d42f7821204546e18de3002e3872168c8af123622b4438853b008e0bdc71482d11c5a118cb048d85087e00ac02a807d06da0a660dc82991ba90bde023853b0926126c716868708421a4c71a843f0fc21ae2168c53b084e38bc02386930e8a1adc35a843f0fc24bb471a4025804a14ec16840358a7600d4168c6770ce2389c717842704770acc6d2403585a222cc45585830b0a09541a682f7004b08ec012802b006a36146ea83751bc50b462c1858504aa0d3417b8e25065a14ec168886111520ecc91a825d1c5a18dc11d80390056389c2318d84876714ec0008055047658146c286771c5a118c71342f785e60bdcad78e2085a3389419685830b0a09541a685e70bca14fc2a0830507060bc4710836505a20b4c0019620873f00ec29e8541015255421bfc4cd056318cc4254279859609e41588e2c86eb14ec2a0830b839e063a158c66b12ce1d8471842ab856a0a6c71742998a761504ab242939bae06f46c3423f8aee52f211ac02b061606f4a4d823a845f10341bf84fe82433ee4436411f823e0ae41518f10823f3cb41509062816b02d415482b1052e40e205ac0b51e060a4c78e40b585320aac77c4017841604c4a1b83ef292e047c11782350b6e18b4319839f02420f7c1f081ab059608fc3b58761107a48941ba80170f66530c16c8d8b07660764a7b826d016a53c41a543b3a6e622f21bac23f026208d411791b7039e0dd4a728419016622f21bad4e504fd005e3b0876b03560e7ca4b823f002e16341a1871f0996362c2f485eb0709005e00b9497076651cc39192e906ea43fc21083730d1a099c1a5412187de04c410582350c6618b411785b7286e20ac09083b38c32178c74f4375899621ec1ba4121826220b443d9437104e0dd44168131041618cc26585e3024103ee32186450e59007627c84fd1a99005e00b801d01f50e7e2dd809d22990dde1bb84f509e22bf21bbcafb09fa352a1bac6190b02131c2f74313816603ea08fc76f023d) (q (ReplayFast.packedGroup 6 0xa9c15a8f6c8ce319c479182af1e7519c615c82ad211d19ae16f88768cb7100420180710a2619022e5c0ad0b9519062659283263e13321d2c3a51dfd18e61598f9e8c0b19dc4b345fb8bf6416415390308bf70a6c14a903e814f1b5405345c588021714038400f8036003a2e9d4b1188117469ba82ad052a3c7a2e7c5cf1b560a8470f45cf852a0ab46d3411f823e0a5415782ad1e39173600c800d01ad172e01d80d68b8b144c26645b5814a40322d3d6252bd601c4907436b814a3fb2154c5a706d63f441548ef28b4f3f1cabc8ee48b3703d4a574573aa5231c214fc03b0776581a05ac0b5053d0bee14b8fb11f6e0bec7d945718ae23eac839830320d115c62b88faf05f241aa2b8c30d05f63ea22b6c28b051219144674419a98a45ca15bc6d90eaa3a5a14fc419053e0adcb06429f9df60a7c7884569801a058c4b2454d80320034067453d80164fb2147c6450c8e48bc147452d8d124c5a087c2bb0236043c763451d8c864a12287c3252b8a4df2285c3d10a59075e0eb81a513e9142639c8ef08a0b23340d592ba89ff13f43a944f9900e1df441744f586fa4e1c1c1430f89ea3f241878f9089eb0c141838f8a811f089c04781d489e306a4ace44c785c21e22249c60b0b5e45ca242c21d034e455c91644818846158223fc0090586093c945445581ea0542229c22100b24502210c22d0a39106605a904520c60a747964087a2b624a404344118e761d0c7fe40d18322034418f43ff851a4c7c14581ef0bdd0fbe8648e9487d70a2c1f6828c87d34b747528d9080430f6401043e7865a0ca484243e1816603fa1efc273093218ec13a846c878f04ac8d343b785c61e221dac60b23a50ece1d98cc509ee32ca1d9c4eb09e62b5a1cfc5b908cd0dfe5c0869f0b2e16745c1437589ee3d8489d436d826a539c1004361a5fe00248d3434f84c20d32192c00b250d0bdea5294e2856357ec9114279856209e41cd880b18d609e41d582b185ee0ac2185c5a10f2625d497e42f7974a0e5413c42b190162ea2155c35902e21e5c7dd427984f22eea14cc67d0cf645ca13ccc7910160e4c651426f844e4d2a136d5630e11096628184772536489212bc77706990956184830712810916122873d0e9239a2122ce6d0e86399211dc53f0a761eba11ac05b050107667358e6f0fc2396a0bec3291915056699e80028103178c29d85d7083e18ec22e84b080ff091c29f853d0dbe1a14330407d91aa22d203cc6d924cd0096319884e802f121403f40038006382403e8159063638d418a8e210ef2388c11a82f3048614ec040817d084e389c3398399002e0e7c13b82691b8638b470a94450fc222cc48f879c802f076404080031c1201f40ac83151c420d9471280791c3a388c1f5831b1c6a08d46c280171c5a092c3f0802504aa34e200bc0031c1201f40ac831b1c6a08d429d817d084e389c33983fb062a38843bc82411c4601e470e82430b06161413590fd002e1d9470a8e3106521a5ca318c8b11661d0c4798e290da2128438341d981020e640018e0900fa056418d8e35046a14ec0be84271c4e19cc1fd83151c421de412082f3048614fc29e85830aee1f6c3fa86bd0f3a09ac00b86d112be38547188697123105f603c823b1c39020604080031c1201f40ac83151c42388c2f285e7070a160c2c2817d04d643f470a83291a1d05f603c8e1d0006382403e81591c460fac18d8e35062a38843bc8235008a0bcc29d85411c5a199c3f0879d10ca236475540818006382403e81591c460c6c71a85830aee0eb40408e2d0fea1f840018e0900fa05642f285e7062a0e145f540818006382403e8159063638d411a853b102a38bc2138e270ce60fec34283151c421de41208e2305e6090c13580170eca3854718870510ea1a5c368808082b301e470e815907d6388a0acc24502b2000c704807d073237542f385e50b0a15dc71182571c5a09dc6c281d9037a05f412c8b5e84af08d429d80791c3a05640018e09055e38bc2138e27048616042bb86ad0cd2095c1cf82691b86385434994451172246c136843f08ca1adc25087370e1109b603c8e1d000638241218235073e370c1348e15288a22cc474853b055e38bc2138e2704da111c71484a10ed21c22136c2350a7601e470e81590006382403e82af1c5e109c7138245073237542f385e51a3e12fc12cc385062e38d212bc6ad1c4637540018e090b0a15dc6c281d9049606f40128b66848b01e470e823b000638240ac807d00f238742c185851c460fac12283171c42095c1348e1506960ca468842579baa056403c8e1d1c460fac2c285771b0a07640de8b6a848b01e470e8e2307d608d429d84271c4e05646ea85850aee38d412b85470ce62da413681d882b337540018e0900fa14ec2c285771c46056418b8e35048a095c12c8e270a8e19cc13681d9169109b611a807d05e6000c7048243073e09dc1348dc31c5a38543f094452cba1e7a12cc23500f2387429d84270475095e71a8e23046a01e470e80031c12090c29d85830aee06f46c28de3073e04dc6e182571c4e18ec231845f1c5a1fd471487e102262c6212bce3500f2387411d80791c3a000c7048243046a06f46c2839f1b86378c09b853b0a8e2b640898e29037201f417984a104ee49ec716843f0fc215b2122ce351c460f9411a80031c12179c2f2853b0b06) (ReplayFast.packedGroup 6 0x350c1d08c2a8fbf31541d08ba08c23340468283398856138c30885a90332039495a833925021f7c2e346fb8dee1bec62d406180c2074a4d8caf907422aea4d7d0010fc23fea15fc50f095d07ee0f082bf03f60ec499349ad979a30bc1ac8b3285570aac61749ab98622fac1e08b9e822b3d1c7598115214126a632293bc85572f341558b32934f0f0c64549a5a5064eaa0d7cdc9035d103e348840e93470e845db49a1822604647384117822e3af2053c0a51d21014e02980a6933f06642d19260933b01f41ae4141894205024b4c6d912d11f4632187d09337077458747d18c9a1c2a26bcd511aa6358c26b8d6a8ae715340f841718ae61f440b88b1e933352e438244ed9a9213b24cbc1ad2bf92656009913c93270f241454991801239e24c6c0ad268125c6683835716a9017602e8970930b4c7c3988e9b250626124c5c5af0b7218ea4c4c5db2559261635184cc86ef13ec1bb42eba7fe0baa4c0d547188d25de04e823083a7074c0e6859292eb1a6c74d496b92022fd24b3c811299253ac3c38321262d259630e951092c3496c10c47838f06116a469c8d30505257e48b8b8c92bb011402684b292b305c4210494f81c6372a0bbc1bd02ed1d6e36c875b125e0ffc40580fb0e0924fe000840c926f0cb4645491d827603520a0c14101a905ee22e817a8eb31d64964401d89e600720eec1dd16091a5ea31891d0d2d24ce0628c08923f0cb491a491ba8ca2ef2167c2cf178d13b6a108d4f09da3572467c8cf19cd245e55980e51761243e5ce8b9f0d662e52485cbb9163e0d5c5d3490197e61e4421048ff91fe302437d8c2a91ff1bdc37c8c0c91a323446bb86f91ac91996332965291eb03040638b0891e73b3c77685471ded23c696e84990e1923b6a3095ab284923ae32386550e09239e373881091bf348469187911a4923660c695c5299d235e01d95d491a700ec96348d18dee1bec6b148cf8e26333a466c3cf28b9232e323963a918f099c45e48c38b624694a628770918323045c386fb16f1230637b86f916f51dd605e877491730f0c95247ff88ee586a3ebc7f90ffe34d23cbc3cf2c4a18743cb434f8fae0d3a459c047095506be0d794a8915f57b4635486581822192456c0d50c164faa455c60b0abd1ea60e782828e3345e40bd44178fc241b212cc0fb04b10d561aa8b58812b1b1428a8095082d1a5e34b871889a319f4268438d8f521b0a1c4c389071922a609492fe914f1f5487848a187a2449a263c80d098d0eee09383ba84771a0411d40798eae01e22b7c317297514862ff852088a315bc228489f8b52448a0dfc5a5037d102e27d840a90f717ac43d433989c60ce244ec8c508d903de01180f71299224e0f7847b232d1c7e8d28c8283030b7c923416583020592017c02f118d120620084030e3d097ead48480836b06d412f834a911f0df49c48382911b16bc3d5818912224a74a0747cb8f961f1c87f926484af1f342d7853b1b1e095a445d1a512c1221e331870490fb15fc944487781822c6242ac855063d21d62dd935290d351ac6474865818e2c0a42fc4ef1ac921660088022882b12bc2588415252d0966304825890ab479c18e48338df21bdc6b346c18c861b0402f4185830a58a2415c6090a06489240ec1b3237d206e86e82ec87b71f541ed8df0901345f41ec85912511123e247849f0bdd201e00a81a5249d20167568fd48fa3150c3e8472f8c9e1cba3f1c1752731137e26f8b728e5f195439747d182ea15ca3e4c3c905b20cdc3e1c7d106911f060d481da8f3f54d40a947998022483a047c185011d1e5e70084848a5f528c297478f8bd217ac1c0477581b6149a282c3c90a091dbe1e783f68ec701641fb47618bf24d423afc5db0bd212b23a6c61f10891cae37f88ec8e4b024c13d471f89a601c2101c06504051c5e28b950e8e2b147c72a46f592465632287c0cb23f510862108bb288eb1efc1ab949c88430eb466e42f788ea038a154cdcb1fa90a661e7920e816b181c421822d0e1a108442085ab2a720b0c15482f70a1e1bd41f486430c8a0a64141813b0e2a5864384828b01691c56161805e8deb0bdc3d694dd29a9143e11695390b56181c21082a905ee210c42082c30e1a4b74a6a813b0e123f5217bc17b0cbd0aa611695390c0e210c42082c30e2e1c3428884210b5614ec30b87150e3e46dc287822d2a72108416188430e1a04ec17b860710821bd415442f7845a1c34a9c84210b56181c161884110861c5438f91b70e2e144429d861705ed143e14182f782f6143c17b47179086108411688410b5654e44bb87150586573c38b471fa7b64ae238bd44b012e06a414182812ba20bda38ac6070b564c1c14c83e88e0f1fe43e281a10786454c4c4898b2296232c40b8f77272d1c0e07183f68a1f4b7432a877f0a1d1bd62d594b72ad20fa2174c61d05da0ba4ad7878726190e36a96838c8ddf1bbc1d383a917e91bbe67b8cfd07362f0a2e2c5c5058e4ee40a946eb81e611dc36346d78dae0a9ca0146d7a0920ab4783469999360a6c34c46d58efa1f62367c22725c90b0616094448d8f002400980d68d6b15ec2be86aa8d4b3b5473b81bd1e45171620185c48d3f41841508f2a8d33326c14a90408d1b1a3414d82a71fbd1a367e382951f8919f62008403099601c233ac6750cfa0a5415790388cfb4114151902e8ceb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc8e181c31a390cbe868892321de165ca358c8f23862d020ffc1c10842165c2fc81bb19e251ac64641c190720b2421087510bf219f40e0808f044e51dc282880907ee0ec40ff8a0118ce314c3c887bf012e1b3c0b38ca705a7102426a86ad0f3e054cab5828083ff1d448038c46838319f421087510bf206ec3ee879108e62cda0ddc4210b2e2772051c0a313a5066e0cd90d112462494877889115be06ec9618aa883772aac8e18aee8337187c3a882310b2e17e40ad90ef0de9056e16c83c921ca585c42a40a3903207ec4e584210b2e1ccc86889212236028c075c22703c207fa051c9cb03f6277c16180a3191633a423a8b4c8147272c0fd88190586277c39980a301d611d40fa40eb8842434449190ef124a0bcc1b18b41238606ec5268a4f05a5028e4e581fb1032277c210873321a22494448892321de2264490911b03c2165c29a860f130606849199261169e05bc239927d0a424d1c0e0819b0066028c1fd8673064e0cbc0ad877b283221b4437887910a223a40758a9f066610324c1c3ad1a351dd616c89da8e671dd4113873322811dd63ba8421058627843a8867d08ea260a4f0c751189e2ce40b7871118a11dd621087510bf20b642cb8625124643bc42a904d23d628020ffc6cf2282059c1d890e70eea07fa01ec03f007a0c8a3eec7510fb9277e21085970bf2277616c90d1124643bc4edc85513ab00448264505844e141240cc8190e9a07ee41f81fa92f751ac5694869879225ea0fdc9c9139610841d6883519e617e42cb90d110d2248c8778921223620d416c87cd03f6215406d8489209927263a889a5875a311a4c1c3ad167925360b386ce925b1d4462348138736311a3eec983167a3144632835727190b4e86889251122248c87788991242446c0f0859702de11cc0cc926324fa14840e182d283771acc23981bb0fba47d23bdc19908850b4e3c681c10336028ca0c803310da218442882d30ef51cb63a88ac88cfb1d4462246578b7a573a199c813066506162d8881f030a4fba328c6510cae1cb433e42b1834e086c158475190ee1d42488c16b2ae1224e0c487ab12224a74921487f849247c243bc07728b2272a05fc3ad194500560048015017d207639c909e9013092432582430cba1ebc18f4125824a2b8203bc3ad00ee201e1d38c78876b14ec1da44df900e139426f480796fa13dc5b647c3abb64fc4953476187420e5c649407780ee1d461d0842f875a32ba1add04f0841047600891da80ef01dc1d681f506b60b1441f811c86b74a3c4e441f5875a2d420d8c2dd0f8504961cd8ad480ef01dc6758077085e04945a683d303d649bc645883501be0fd423a8ce8824b01dc505411d99de11d46474077885e06c427e83d30bf21d84496892710fe255c1cb81f500ee0eb406082bd06b6049406d806f023a201cb1180df10120fd43a848079a1e0d5c23a83f501410476496887f07a60d6c06d82bd124e255c3ea91eb036658942208c81023a297c9f8894d0e1e0fd4127874f0dda19d203bc42f03620e5c0fa8761125a21fc41a84fd020e0f4c1d68aa3154221dc69982bd06b6238c09281eb10160084b1180df01b601bc03b82e11fb6356c1fa86e5125652820fac761124e255c496887f09fa0f4c0fa81eb251e202cb1180df07ea030415e835b024a036c0378fdb0ea31c3c49594990ea111d68a785a30f7e4e9c3c5833a8363201c8a78925112223e421783d31126159c4d28ad5103a07ac40580df03620fd456f8ad3033a11d24d2c39915c1224e41a842e900f10bc1e985671551037e06f89a52c450cee49288f906ae0cec8fe442f8c3e10ba2b9c3592a5d05c62a1817089db02ac2b9447b88f6563a029c11100a5135e27684d686ef041c1bb47cb89422472375c6eb1321169e11085a688a3515461f43fd87fa114205fc0bf03191bbe2c187ca8037006c4494415ab6610522b4c0190ad1075e89781d68d7b1504403438987121bba2d3c3cf0b4d0f7e1ef841e8377453c492889111ca23e449190ef1242168c30784f70d6646740dd8442898f131c35e87f483eb0eb45b2411d818206cc1e7892d10fe248c44c9165042e02840ef80db03ea06f408e442f885e274415d82bd00b20fdc11089d3875a2b82217c84508a6272c21789d1875a33aa217c3cb075a2d442d1914f125a21fc57080c109fa10bc09280db00ee4a242c889d11b1a32fa4e8c78b0f5611cc21049cf875a0e5c698442f8bf2030427e842e93970eb44e4c3971945271e23b850121c6478c9124507814a4042221c53502de148448a8443038103ce23b850726ba03cc2874983974205bc59e44558a2611524bdc1ab20150a16252828488ff1e446564091812211fa14fc1a7053e4a640ea40ff80e203fc03289c6810f25ec0438982938f5894936834c8533088414c49c5844e472a4e1c3c31f4527067da90990a8e42a24dfc5471fed26f628f86c69377004435e49b98f5616bc4c348aba7720a0a40dc23f0fe9171e00891828b4b1e2c3c885a4898b131413645a591561082205cc6318a2544c62c41bf89f601dc47c88e5112206fa1eac375037a4654af741bf837e102a19ccc2f18322b146018339166505de1ea881a805300a40bb41038c2a06843df8103259910ae21585a50c2a06843df85c7250125be4b7927e936f30bc1d08d44936b30641d08d3c9367) (ReplayFast.packedGroup 6 0x469420cc56f08310c96a8586d908621c1419294ef0c9222aa261c399178110c636c899888334f742ea4387879258941618387108a09e4a9083b3234a10248e3856f0ac2222c46c4409a34a10621d9c8050ce90e1e384860b0aca23acaac93d12ad24f2c9e4866121fe07b436f838682cb187c07b816505cf06544e5818787322ea20b2c487002e187c11883ad02ea249c4ab83d104f24a5438783f705760ea455a8bc909fa32c208ad64b27e9005e2d895cf075a16c40d580f70a7617dc00b848707a203743ea8279243a4a54387840908620fe42d08623124e255c66b83a91569005e1d685b1035603dc243861b07a20374450850b04f222b494a801727e257341fa9377023e1b744459368802f142c29d85b114fa01ac30d81ab0faa1ddc1e880dd04f24a5426184c9115a58940dc82e702ca061c0f783b50e120eccae683f51faa4694a528269000a09ac00b8115021e3b1c0848074822b59045614017822a430485a90bd002e3d1a243c0f70e99095e2d1859f165105d62fb817481ef0eb407b818b87522e920bac7dd276a2a9a07bc5af0f9a14ec3d589b910fe05d430e83cf0366121ca0e834d0b260b6c035826b04ae0c8c0c580f682eb05d44e58835066d021e2fb87f9010e205a0f2cb3113562e7c0f28bea8caf1e5464443c18782514c5c94573aaea2c721dec65717ba0ef45d140d997d6276406c442b92e233d21c9c60b0ee10b3e1c980a3059d0cde19b94808147028c1d5439586ae477a1accb8516ba2e2c59e85a128d50c1e803816b97de2cd40f28ba281b316841ca85f70f2654f45928be9254224942b9835902ce23e421087e90fca2f840b593bf17ca03645f142ff89ee568a00ec01d08550bd617f8305060e0bd47d048999586001c58848938842001c8688921171a456c88d8bbd235e2e9a200c40115c50e4e5968b6107262d52440cab70ea22baa3ffcac30ea22c42277c5010ffd0dde56380071629007600e83771aa613bc6b143338666319237acd330dea346a43cc007177521761d58c2490ab2f340038d088edf08943b747c197a20d5c5f5471b96422efc1ab8bca886f0234a59440381121f02200c71b159103a621b890280e3100420180e900e1061e29d8c870b62008c53e8093030e4b823bdc2310ef625f41fb481397ba30c459a85a1102521465588ab7158e4cc456142cf97ae309c1678be690330c8c0b0831e902754f43dfc7bf124a4cdc19d4809985a2e7498c8be88e672e743998ba88fc7434449190ef174a4ac458f46b395722b1c3598ac28fbb4934a9884fd0b462cba1e0c3c117511eb655c8ab1158a2afca388ac68f2b339c1e18c408f1b17dca404485802212123bdcc23185e2fac5cf947118611cce2fb931917791cb640588bb07051c6e1e18ad28e3331840038ba08deb319447d8d808de32bd457b8ae726622b32359caa729562ac233ec4e71829195e1e083bf172118e631c8ba68ca3287c5d4463997520efc5de439b9a560e6c6bb43ab875634bc1c98d0887570eac1cd8cf88a1b13cc27e8c0882e305c44a04505899a133c21b8e9a88570ecc56d40e581ca10aa1a3c7bd0ff20d1a244cc3317422ccc2e18bda868f1e441a3934486172f745e7830b186111d61e18ba688e72cc42e18bd8885b10b46118d7b0756341a218cac3173e241460b442d800e2ee2204cc15173a241456043f989ca13f455e43d5866a323a19bc5f717750ccead88b88865f0624a4f81ae862306243d588932a3a16446c643018b46066442e93b483ff4c7c88f84d283f701b442c41f5862a1c642b041c1891204cc32841af8022413a0d0c3c922de55b432d904e832b47ac422417587920b641a287ab267626e206ec1890b6248440d5853b190e0f4428581b104d2514419187ad01b905ae2868431252606ba070c7511879037630d949f07a21f5453e850b242225cc354956f087902fe27b86b3227616841ea40a381460e5c1d68d36814705d490080be80eb0fd47944007874e066c0dd88390842165c05183ad139606ec41a8195224227240e084b703c214d42fc860f0c4a248449189271132255c03a81f5034249845158a2719de33ac06d80e101ba1efc48a81fb197e438c664934902d6001c44086af07f107ee0d084210b2e17e40518625124214d430787bf122a498406e80e10d6657bc21687950f1a13f42cb85f90c4a249c4ab80c12b0e439c378891083eb272c0ca81bb22420eb464741c1820e551caa49260837710842cb83ad03761d442fc8c47191e468c67941bb8842165c2fc8625124643bc3ba89ca832b272421090d10b2e028c0fa89251122248c44c8921223607840b7819924c6584c93e41758ea2204c61c40a3814606ec1d58ae081d70ab431c40a381d6028c21087e3032a33ba051c0eb0842028c0ba894d014603ac2108b3f02eb1c6c4a040eb81d6028c2108597106a06ec0ba87e3128209541888301274a07040fd822720063f24abe8f9083f72e2ca358b5c8383108407581bb04aa4e943f1865716a106ee051819b875a31e2075c421014624b43a887e31869028e05188390842272c0fd80eb033606ec0e081ff15c6165c4bd41ff879206ac0d8833702ce1c4457041c183f603ac56f41bb8e5a03ae05181fb139620e421081c121a2248488d859701d607fc0e0842121a22494448892321de17e40dd832f16a6)) (q (ReplayFast.packedGroup 6 0x244421883f10720fdc1d883c9002a023c0bf844b084206941d68091012e0b0cafa822707ee0f2400a844b10721b3c0b38843107e0ec4047817f084206940dd8ce4834b025c0c38bbb177200442f99383194e1e441694187984630948a18c26812302444e5809101cf061c5dd409181ce004404b822721be06942de8403242e4b5c16195f50d9e0054048928b04a222ec011831526e656d426382870709039e0088227012e076c16195f501ce185c2db942904520fdc201944b0e12005404881a500461e7c288862b05ee01c2073c22701cd048e13d82c3044e048c13d801705e608a41d582ff10b909ee17982c304f5167614a907c866f428c19b908e8b17192caaa41db8aee16140ed4565875a355a289c0110e59142e85182b91e550afe00882be89ff2f6461187d71862300460b87c5143113761d682fe899300442c5858500c622ec8878022898b16f43fa43038ae20c0c17d44c3985a30845ce8017134d121e2c1858912950f6e71f92191bad0c366838007179500e633b8039088e1ca4b02424d8c163e4c9e88562841b4eac126820d21ad0c0e186830307b50bee17d8172890352d45c2446185723bba20cc6fb0831116664586f90dee345a218c5570c19106663186f918b90f6e799908287835934060893283bb0f040ee83db09ba139c6b143db93360f0658583c109ca13a458143c196162c0427e8d5c83bb35ac0ee84f31abd0ee683082ad1e350e461c883a113990e461c88a0e8767091c12193768723280c123824907660df41d4839114b90ece501865d0cb2091c121864b04920fc433a8705107e4f4410043538022091c99f427b812e57d400ac22705861b3c04b801504f60d4c9454387856640da1a9d4a72b6d00560088013002909ee14095b904f50cf62ce85f30c4a24848ad88c90a6a06741a987c50772455419e9227104246cc401869686b72f645f5920318610cde3f090a8865f19d4192c3f50a910c1e183854716ea4022183ce93201d0b9623c866309550ac620f8687064506ce0d983cf042d0aae26986410a26571a14fc21b0562083c90741bf857606fc0e0426f88b211842c942559a460e845f5423d89d24cb2119cdef186e30ec1b788da84131d4465441e583ca426c851873b214907960f287450e7e429a0f2c81d2139070685c87430e92430a0dfc7410e9642fa0d0c1a10216044c79c41a19efa0464760419585463d920b8c171056a0acc77941719dbe0ae47e840ff852a3b4c2a38f1881ef0ab41508fa70a8e4172039d5f7129501c6119829506d5005e00b89cb01ed005e07f9521002e20d48f5883900e20f2430f82c302e201cc1c3857f0b5a532c1928709076646941728ead0ce2201c4d6417181fe20d48f5883900e2005c30f8007084221540b88c2f185609bc3678c0302ce49220c5c18b054e0ad47fe418b9f8e0abc7e840ff80e20f2407f916f2282062c826865b0381062e07f82d9002e187c0c5831f032a2eec3d5800683170b64038831d063e059c3c58941034210820b8c007084206443d982aa80e3005c0b891eb00e22eea0b8c3c901fe0b648eb916f21ca579494795c7090255b430f8171046258641fb878b04ce0c740b3894106b505c607f8017065e21e20b5c2550ce1056e150905a81ff01c407bc0171775037677282a71dbd01c64038017802e0f3c2b380f6802f005c003818700e2005c41a91eb000e108406e817100e203dc1e8820880e301c400b80070f1901c600b84210b2e17dc868892321de1dd403840f7802e001c0c3861f01ee03fc00b8421000e4a3c3f140ff83660f3c3cb821d28b24fcc8b19125042e17ac14f83f728ce0b1442287d507b658d4220826701fe436c26288bc81ef005c2108597000e17dc30f807101ee08c4868892321de056c0b5861f0bee03dc11880170842165c03890d1124643bc0ad8007066d03de03880170842001c07b91eb02d720d441c816b03161e44868892712ae248c8a590ef0bee2504acb803707322fa44eb86f709fa0af440b84ff25e646e43fd87fd0d5e1ac411e418b87322ae20b5c39917d503de0d580170842001c07b8bb90f22005c2108071000e25040b387c90f1903de41f861f108a005c21090d1124e255c491914b00e2001c2fb861f0b7a21a43d688090dee0af41cc84ff17de1ab43fc8979130d03763c8879b179501c600b80070315005e0df8017251e21dc0c34017837e005c06e883901ee0eb403889c503ca0c1c1e08bbc81bb03dc00b81bf075a01c4162883901ba187c118877b07ee0ec40b540dd802e06fc1d6807101ba1e32038c3c922de55b4827865b00e10bfe1d484c285cf02cc98f91050bdd0b961be93c705ca10620bcc17915bd0aa61bc931f047d06fe1d6818a82eb3f548848674802f005c154928f03660f3c2b38487114e1f0c0ba870901aa231c08f41758552005c24392af01ba0f3c2b3928f10ee03dc3058e7f02ea24941cc8beb164a2fa455c81bf17c10aa600b82a910ee1942154c017079e58944718486802f005c07b861f05cd07d69f895db2529059618b81f481b30aa433a401782ca0eb400b80f705fe0cdc1e887d504f2589494a870f073203645e042ff82ca0eb400b80f70c3e0f241c3857f0b2a16b4a659531124e255c24395210e1e0c941d48bc917962f1468182fe864b0b941e4834f2c4a0b0c30583250766) (ReplayFast.packedGroup 6 0x1aaa05dc57d0af6147c97485e90eae025e35583b708e9008e07681c70dfe1a1416380f10a3e090c24180bb0422178c2f5849509224dec32c81b1007e09dc2228097025e094c205851b04260ec410385d10d0e008c41c92c107b201de03b83a10ea20bf4210407786fe01dc60e8c25136e2ccc5ed87bf21a101de48080770f222eca03bc38f04a9008e1bf82c701ea21249298299016a008c03b89070b3713fc61742078636020c92341b181e21d9412180bb01da1bfc146851f058e081c10885e30bd612540d84207848602ec07686ff051a147c16385d70bba12a40d8c155040e0884105838303622164127838883631a14121861d001a094c14086a704ca06c423a42118c3a4c741218859098e17da05dc51f058e1a1412185db0176442c04d937b078a5584253843302aa11d42e382210efe363442440bb8a3e1a5c2f482c7048602ec3aa82770d76166c2cf840b019603b40a740bb8a3e1a5c2f482c70486187405d858f0b22102c06580ed029e43b413482110d631d5c35542118d0a17b42f485db0dfe090c180828a81771a142f482430176167c3ab859a8177147c34b85ed0bd217942ed82c70c3a193c3538211019603b405d821901c6209c47346978bd2176c02285f7809a12b2108c5ed0bd2176c121825310b20a042fb863b25d247dc1dd82108bef090c08e8165248d167e23a843d0f0514363b0850d07162fd4210914317ed0e2e1d1838b17d914363b089b707462fca277c669088e1a44ac9440fa04640548148e911f32103c81544c38b5e1eac19083230d9a05921cdc9d1176d0c461e4916e83ef179c2f085ed01564154051c33103a9024634b81f70122210441a80a30d8a31d4367801719161ac41d38ac1185a130c61587a70bee4e7c60a87072b76167c376850d09de2ffa051c1f701460c443588c8b002e0e6c61040a398ea028c367873318551b3e1d38c208d8b21a41888c8b0d63108435880070b2e17cc8d18c2c8ac3158407f46b1984235e490a8d768d5f2644067829f015a0e0a34bc6971346310c6559459139d1a5e4d18bf1173a51645f4839918551a1e22587f48cef000c14a829b1c19196632f840880530ab415c8ffd210e3a847da83f303e6425432c802886bb0c9c148823706b9198677282af1de5197632d81d5057240347cc885320220c9c0f98b228cb70ae480246518ca23c8414a8f128ca30ab415090568c97194432582ad052a39d2328c65b055a0a84328465b8d4a0a5478a81bd1da5196619383652a7e2212328d059037a3e9a325c64b1ced0e5e44c948d072e1bc2325c2a11d31192669683971845190621088990182308c5ec8c3126662e7a315c2a320b5187e1f993c681ff1084061c0c3055a0abc7a08f4d0a8e3b6a07bc0f70ba1030e4e082b9018503de07b80ff0185175619b82a30b93419c82c87e120c1170e1cb8abe8aeb0f24b0b90e48ae703343cc456b8dca03821fecd7d075a309a1e1c3ad1af502d605a816883c3023c011884482d3023c5da83ad011e339207cd4ab03c206642d487bd0c260d5c1e188b925224c6c4528e530b92200c400896d02d215d43f287e70cce0ff2008c01101f10616008818481e70044079452780222592288c01112c1006e008801a812b004404a450f80221bba263c0110a1d0a66008829888eb0044395444b80221f1a222c011277103be00880ee843f004410f404f8022013a205c01124b50eae008856a86eb0044b00430b802256d2180c011232d0bfe008958485ef00446ce42d38022373214fc011117509ee00890fa84530044362422780221c9a0edc0110f45069e00891b0834b004487f412380224402070c0110cc102d6229808f002a038400b80b5075a0d6205ac015014202d407080170ae5038605080e102460eb45c641238142038405a80170de60eb423a40e1802a005c05a848901c20d5c64740e19262249444888f91242001c2d087bd0c261f943f3878b0ab6038462c8c510816227c431851f089e3952070c0071262249447c85a10f7a1f943c5855b0fce2244472860b124217e430985c303320c048f48d15089e11141ba89150e2a322a05accf3011e339c00a80b5075a2cd205ac0170fb602d41d6830a816b17dc9da89251122239447c8015002e1f6c1d68bdd0386486c86a816708424efc3058c0506ea30b416488128143028460783ad1ad1028604780b501c23594606875101410386070808f1985038605a81a501c2048c5cb40e181c2069600b85c3075a2f4a091c751175d02d6047801516ee2dec59580170ea22d6c90a8b3a814335946068c5d002e4ce468b408f858608b41fb808f01420f244e540a1811e08b44208015016a0eb46c08d1d17160d5c05040b5816a1084047822d07ee21041d68cef00b2048c62390e1191d048e00a8b50811f08b41fb83b11086210405a8421002a023c5de812317760ec437b8bb9030f17f4a8a4123985230ac5978c8b06ae58c2047cbbd07ee0f243b78015163e2ea45c694ab1771008e4218bb510860fdc00a83ad170a35ec6be805918c252ac0508d2f06ae0f2468c40158022089c16180911072025cafa86cf07ee0694091801707c600540d3808f02fe457c14f80230a4e26f40a9412383b6089c16183f70762024441c883f1086048c3678167178e061c225842083b7272c0d2c2270586025cafa86cf02ce))) (q (q (ReplayFast.packedGroup 6 0x3d9a314c0d52c7d17f606a80cf095202ac4434387870e0a842fe462191ea03145624613a0fe0a6c8294611873623fc1d38d028c0b185c29d86070b3d17f614d8f008bef4c7c071859e8b8f232ca5645c19e0a0a9c79745bf9e2a0a5479145a9852a3caa2cfd31f2bb62254144459baab2542a2cbd1d90e1115ce5ab83ad16410e1e1c38f1a8adb01c42b682ad054e0a547e293b71dc515b67ef82a105363b949db8fc68ad715ac151829b20a115ae81982b520ed15a601d804303a914deadb86472189149e0e3800b26d1146e2cb851a8a4b15b449781708a372e3c5e791a3177d143e5e383ad1a1114365ab8ae51896184468643919076023a0cdc19b17490c2e1c8830a89df1cfc27744e787221a1a12fc5af04bd0aa61bd82a886db0bcc1b644e3820e257a163c7190fbd039627180e4837f0b1c0df43478bfa0d1a0d0c78703410afe12382be872321fc1c844e584921e0407040958b660252270c5890a1d12ee2a08568891b246c1cd434f8eae1d9423a92ab0b1e0d3a23fc0f70841115e1968c8c885f000c14a82a31c8d1056123864d0caa1b7c20a43d9820e26021e2c11f29de4dda1dbc3ad17710e86a8d8b36871f0c54a77438b826a08040c88161279d06861bd88e68233046470682af1c21046615382b51c8d045e0d08f231ee604348464111aa8a210c5d59545108610ba085c10b02223adc08c8f568223044c9fe410fa63e447caf04005822200140878116833f06642d495d3240d045e0cf8e7c8223044408b42ff88ee1c0417f40dd87160ab406e4147828e2b121c5c0dd05663f1a1c4cf45055e3ca219ec0b326b6519a180c02d09dd0b9e14f8384821f0b9c087800485fb4c7c2f742e7821e268215fc69b0ad5037e1ec80de85331f3426242618ed250ac0a842559dde0acc7e642239fc20ca47f1421b834e548a109c787102108460e7823884170f7427984d9078a2af20cfc113021a39da088c111033d045e763811b022d082627584d918ad081e27584d916d9079e24e848c82173fe4777810b1eb907966b784e7162d070633186830e1500ae0158604837f1494aa041ada34a12ca0cfc10f1d8e0424794419d8cfe09d498b811e82ff05fc84a829520ed05fe157862a82631a1445f401f88a6007a04bc7c11649007e00f80968257256c494895111fa4c9460f8c1117f61c4c31085c1097503d607a8c1309c22ff207ac4f709ca2fe205dc753281218a204bc84b033e211a03bc1e5037e1d1c0e0401f858e007c121807704460884104955c80ef147c0a880cb132e1712011c09b0c75007e076801f038e008c03b82210bba176c10583830c12067203bc0ed003e071c01184a309521bfc342860b0c1217c42ed80f50a3e090c24182c72aae4dec0aa803f04ee09a42228253040e174403b8757058e025c2258687076e15ec35580e0812f1e641d880ba80ef0b1c41c921f2c4620c403b401f8046182c07881310256025c30485d90bae03d407682430c3a0b1c128824f081621648cf817f28ce20c408f85370776129400f937b0b7e149c3bb843d08ae0a02098c1290262550c08f863b25061c5a095c0230c16147c09584a50c760b1caa0412b812e147c07880230c1618242f88243090612bc15f80cd025615cc1d880f526f606b49418070835b05fc3b986c9017721241bf8299016a07849c980070b35025e01185dd0a3e469425793170256191433f81ad0ee5008e07680f10a3e090c011809710b2013415f409780460b1c28f80970ee619fc05d800d04a502ee07880ed0046093c121885903ce18742a082e7058e047c0948070812f025c01182c701ea03b4078851f048602ec1088251049e4a0c42c811f0776084c39a80e1034e171c17181b10f11084e35d94fc8423147c05d8023042217ac0d6c0f501e2147c12191a5095e0afc98b8129035a190c109882d0e69025e01182c701ea147c36487731062025c05d87350c86469498b84ae8423147c0c0d1a5095502ee07680f10dc61b84108409781ea03b407882430c3a093c9418859023e15040f383bb21ee53f439a4023858e03b4078851f0e6e090c34281c7004615ec2be80bb107a16bc2de86c90b72262c0c0824f107e21640f3820710621d5c10d8097092a0eec140825504c208245d58ba7177a2c7c6548bb3067a2eb212ac1e70dfe1874180819c812f0b1c28f8243095a05542f48269012d086e094820b095a17a41c1819d84120e2c5ef839917e9060607681c70a3e4edc9b484ad007e1a5c2f581550442082c1c183888177008c2be82c70a3e02ec9db9369007e1a5c0aa82230442082c4248757105d02ee3b280ed01e2090c12788590362079c01185770dfe187405d84a70252252c9bd87f702fe06740c089670ac620dc2df419d8afe079c10983b10b2a1bb407a8167030616fc42188370a1a4544aa284210a6a086c6a389b5136e2dac68886130f7a49d40ce898f110634ea10dc47f1b8905fe0bf92e48177147c05d821b2aad02ee07680f10486093c42c81b1038e0b1c2e880230a3e02ec2d985ad0136055411088492c461d841c5896a8177008c12180ed01e2093c42c81b1038e1a14163851f017609a40aa8223044216fc424811d2c460824325838b164d06c618d856f248d02ee07680f110b2079c2be857b0aee1bfc30e80bb023a491c0c0856305c6219c07088110e42) (ReplayFast.packedGroup 6 0x34436c4039804e0fd401c81148257162c03c92672a4a531cb1a811d13e904364578bc680df01bc27e84fb0aca2ff2037c69b09ee2c4c1d68abe807303f40538031004e0fd436f942b00de128c305917524ce108401c883502561b1436c8167021a226467783ad2736308a086c421042a111c0868c03000e355a086c7110f222bf477b810d1ec504ae05380fd00de12740954039814e00c436f806f22ea556407e860b094612741fa942b263e120c376802705760e6c74d8505016e233c09582d30d8a3f4c80b83a7007104ae01383f504a902de1cd800705a61234095874e80df029ca15892f0dbe4c7c07e803122ea499c13685310c3201bc2f2880b0eb6211496d857b1d4d01be01880a70dbe4c7c136853109aa1c14341926722ea556447581c7016e0fd41f880190016004c07e942b125e1bb401382bb070208fc8e983b5080e160c210870f1d361b0c6cd813d19c21d3c4a9895521de01bc8f695df0db101be210826505da09fc191806f02ce05c40608899162649ac57e4171984a4714611413d884200c405388eb0dda009c15d8017000e4c9417689270646255c0b3874f18521c4461540fd814e00c438440a7804e0fd40b8407d905e4becaed4057a63e03f40e291050419014602b813c80134c7c1239467016612e40f290d70012163c26583e08063009c1fa876b02e1009e162805104e60fd401380a707ea0fc402881d5004e07d4133827304ea0dac15185b51fba0a84151848307f2141c03e803105e60c247a0852d216d0fe68d282f30a0e01f602a83e500fa04f21b5c3f500a2009c1b541f584ea0dac1519022827b0cb44ce891e804f0754241826704e609d4161805107e20fd4098813d07da0d4401381f51dea1264777873f0735009eb2783f9090600c415080551fca3f9c48f8499116e3fa4438844f004d0fe61508fd6827b04c434284830942011425393b7027a17f46fa8d831bf237cc6ff83018e7e0c021f6cfe305423ba2169c6e107f213a460942898a82057c4334215a0121f8480c41f59dc239cc77880311dd9075638481d4814b41e420b907480fb07d49b983e5014a403428380a71fba408c81592e706120cb402a869306be01f412e41f5814a214a0eac2c300a20fd431441ada6aa158a028c2c304e60144069931104ce0fc41fa81ad068a12d497b81d503ea214c5568ef283eb012418a88b083ab0fd41f881ad03aa099c25a827325ee005c02888d1107621041cd86111066106446086f90dee15d40cc8d69246e349a0ead15101f906b60d6928307ea0fc4139805101a64c4413381d505723b841fa83f104ce014498880d304e606b494181d50d0e07d4196845883ab3f748068ef303ea3a447af832d02122b4a0d6c3f507e209d402880d32622099c0d641af9e921f847a641ad8d0e07d40d682b903aa24dc77041ad9fba3bcc19690ac80a34c7c12183f107ea014441d839110820e6c8ec8609267a263425881ad12ba12cc13a8273105618bc1288425288618140d7816503ca04040ea846126e61bc20eac2b90a110146161898d03aa14ec30581ad027a01442cf41ada63e149c0d640518a7609cc13a824307e2093c12881af042a447c02842158a760a1c1f688450f5616bc2734051827a0d8c98f826704860fc41fa81c7220a1a1c33585ef10b20de4028846126e607d410a8ef51dee3b847788ef30e721f8433242158cb60ae41938fdd204640ac91a9133282107d680882b91dd5079686b81c5081507561fa83f1042a0a240f2827304ea075496b937325f607d2144c21507ea0fc413982752bb607940ea92d726e620bc0fac4c51089079610a83f507e22634139827504ce079449782890a4a1a1c9fd81f5068a1bbc32e8c8b1dd60c9c77341f585120064145865504ce0bc418b81f5096a261c42241e588420fd41f8898d04e64c7c0f285270322469425991c70106582c47985730572214a0f2c24307e2093c0f2831527f64fe414f935a83cb0fc41698251027a108410a81e507ea26341398275263e090c99e84af0a02020c1bd8587108a20bc2c185ef092e23cc15c92e7081d161e3ed8587092e23cc15c840e8b0f08fc27087f48a030fc41fa8460895f0fc41fa837908c31bbc1cd442d9be637442a38e04842b0fd41f8898d223e02dc21081c500164fc494181e504e64c7c99e8215288603ec2808253084a0b4c2598989238e161c04188f3057240447af8e910212100210ac019001609cc1f883f5104a0e0410a81d5062a14f210ac8350ade108413a83f5031e0854345825111e610b415c92e6842b0fd434388350ade09d4121825305c2089c378869705723bdc75b87e102f107961fa83f1131a09cc13a82670dc61774305933d095e1a2c02684250b724a0c4c2821521c620d439787af0de2118434b82b90e8a3bdc670881503c91bc697381791ebd16e699e85db0b7211b42c7858d105e0d34422839b1b1a4dcc04186ef8cba142477945b98afa16e4a8c46e3a63e4cf425846e187f22afa36ccfcb056623ca367cfe905363f32362cfcf05663bc234dcaff075a2aea34bc2b91de11a1e343900c86730ce45d045098a123bd2343c2b91dd10ad67e682b5203907ee2c285810a8207ea182c57b0afe01b2015c305056a3d7c8148e91202a00ac7ee46439f920ad480641959ece0ad40ca462b95620eb45674195832a)) (q (ReplayFast.packedGroup 6 0x249bb80df0bf60cbc02880310cee30ec01c810d20aa4324051410d80120fdc41394eb06e631b40ae40df80120cbc9bb8051007200c433b8c3b021a0fdc06f90550bda209c07e94eb06e60c7c2b6410d806202dc11840fd8072221a06fc3230ad902de197800926ee014401c80310cee30ec38484a1011602dc82181e30bda415401580bb8646066a05bc00926ee00e438484a10116129c34c9559073620ec33b8c3b0d5a1d2c39f828311a616cc4bf83310156440c049cc9f0536411a045c22b2a6d0146197803100124ddc06a86ff094e12a43b28839108619dc61d805106460c7c82a821306e60fdc1188073839e562a028c0d5033600ac09a83930a7a4a62023c323011500c601883230062002433b937718760cbc023831f00e620e43b280510fa2232c04993ff067e09f2049c3c900bd014606586ff01260142039c031008e0c7c00493770cee30ec197870900e6024e1b98371129501ce00a800926ee010c02380d1065e1c24253849307e600c41c888eb29a24ffa023d14100124ddc1978137008e1d941414057875a242a028c21300e5011e0049377002a010c0688137065e00249bb87092ab2129c2ad84932a160a0a018c031033500e6254870880630054004937700570bcc100894702690026161802b0c3200e4018802707e20fd415d80d5132211dc02380ad1d5a372c884910506624a6497a8569001253b408792db25a20c3c26a849f0af6163c2c685810bde0cac1bc842107360c741a48b7129fe09fc356850f10aa1bdc05d40099b96015c9d5849f0011011e01889910a9a009c1fa8093015253b494c80b70736011c0a08051061e1b3c06f80170ea213f44fa8ab481bf0fd40138031008e0504367809301524a641878051016e0e6c06a802b00720434191807925ea01ba028c03101aa011c25480b71322024ca768051005611dc2a6861900720fc41fa837d231645448c681eb108a0ba42bf8585071a221a05bc3f5004e1dac2a4409387ea009c018802b01aa01442a484770ed60504266959b0d4618f2028c02b0062035423b86190072009c1fa8839106a011c0a084a900a2438c266959b0af6160403c8825115a4154a84813501fa31d2028c03101aa129c41c83f111d620d44c8854d0072009c1fa80a929da4a6406f812b06da06b419184dd10a9011e0138324805700c401383f107ea014441a8361005615241fa83f1004e00c401c8051107220d41b0802b008e03542a688eb2ab205040a48093105e1b6c13c926706460c7c9ff8043002e338405b934d01fb01bc36740b7831e1b3c73f806e812703542c88823090e085c27640479322153406a940706fa144c02185492ab2052497d857d0f9e0caca84402b932203540568ead1b964cd4a18910906624a6403e95210c8a1934023857d04ca0cac3218421289e4e840158fca80a30b1402880390062009c1f883f5108a0e6c2a4899101aa02b46e5933522120cc494c86450c9a19540238f93012614c403782b481271b3492893a904fe1edc805826480a300e4018802707e20fd415d86ed0ed650c4384858b2ab21284253884509520d841cd8051273a121410b827b275606cc2bf858f0076010c9dd846713ea02dc1674051817a014404940a7909a3102049c2d30d9d01460288017000e272c20d8493034a1eaca114051919e0eb45898c61047a35b201cc031004e0fd4421883b1082024c02883a7280e03542a6836123b2029c0d580fd007216dc2d595652a1205c207ec36101fa06520d5c0d523b202b499a91092532191402385691b62513c0b8c3ad0a1903f61d68980814f009c1f883f504f64eac0d9804313ea22ba049c09301aa476428187b90e1a0962049c7092ab218f43dc405187ea0fc40138031108620ec420839b00a21cc406a8361091a476430488d70126011c0218db1014e03f402b93ab036618e42b540fd86721bdc4298f8707422a9a053d5092a4a04f2049c05101aa476446b8609091a0d844c8854d280e1cc430b80cf221209ec05580af06721bdc30988eb2ab200e40a084a70b3615dc2d5823f05ca09fca92818f10220994b0c808b826a066a028c5690b6e100c01c83c72bae442455984e3032900e63848609094218d2018c02707e20fd401880a7007220ec2c587092ab2022c2db821f264205240808051091a2acc2718ecb05663da2028c031014e00e404986df24ce0fd404585b7080655641f88027107621042cb8709264205240d582650b16087c08086090372166c30b83a702ba03f436283e500a20eb4a4340519c3639746e780511cc1057618f819a812700e404585b7014e00c4aac861707ea165c384932111d6210441d83f1004e05240d587d90d7a100c2c5859b04ca09fc0498859087a087c08083872b4e05c42f381ef074e22bc2c9815d03ad06ae2db87090c12185c0d595cd068a0d342c180fd022905c6080848d121e245c7658f69053a3dba07ec6df03420ffa045c3f50062029c01c8027011603f408a86df24ce586409ec38b033503f61fa8027014e24bc08a408b814e00c401c884107ea165c2cd802701fa09fc4ca808a81fb556413280130117071c08a40398072029c018802707e20fd42c588eb2ab203f4045809d269a4b5c132827f09b61b3411494cd108903f60538031007203f401383f5022a1b7c0e3870524ce002c341855b0842) (ReplayFast.packedGroup 6 0x3c01d9311031a024c11082250e121d9441f876902921ffc0ca8d7b0ea230ba0cac3ad1846302c27983a4831b00ec04982210dbe003c384870b0d0a19e43408009107e05245834093821a024a0c0c62111ea30320b0d3fb038d024e98880090e12024c36f816082e336a41538d9e82c300ec11887650e161a043d4804681271b7c007870b0d0a19e434080a3012600240a4c6d728021f84076c0ed05660ab481f40ed9e460a9c77e40a3907e1c2203ac075055a028c39f82b3208d028e159904080eb17043a0873f00e9024e38486810d0a191c00a8047012603b40c680a327fe005c32440ed8016071a051c6850d02024c02382c9002a063418f82d90d81024e023881902c208040cd403b801e00ec36f870b0d0a01ce00480dc80a30f2c497403b814601cc05183f70e121da441f8765107200ec028800f2c7a15b40df81e1002e272c12b809301da0f8a08ac865018e0282076c5f502a2055402d803f0486115407683dd10b2188c0d889210ba2456c1ad8115055a0a8482f41159e8616fa051c2c50e11014600781150e120b14039800f11961c243428171058a0fdc1e583b10e1605243b4883f1072090c3e881a52c7a06fc0aa815103c2028404282e705be03bc05180511ff105c601f80090e12003c3b481552c7905260cd90c726d220fc162800d294a17441fb94e9060505069bb93dd009a012423f40d78af616b429480ef09a501ce00a963c80770454007c70900e600ec06b80af01aa04ec09b83bb0272005405e86ed10721d5c41f84cf07ee0ec40f0809b002e016405085f5001e165405186231242248c8ad88e1091611c40a0848918362e648c98bd482830eb466a40a387ba081c8f78208801f01cc2e5800f01461a143e8803b01ae02ac3ab80d502720eec09b83f7107220fc9db81e1002e04ec05784cf01361b1c21e805907c6048c08680a1285a1b6c0b2860d0376082c6fb40a381aa01cc09c81370b960fdc3b287d100620f3c02f409397c60e64606407380e61c24a1687d101aa0b0c1c8804501ae02ac9db940b002a1b1c37688390eca20fc3b482810f3e08841f980a104ca005c0498ce70282028c3c580a519c5050630186011849029605282952126425c3f0908a825738cc14a8e4c823b160407e40738e1220fc00787d11196047406a82c900e62334018411d8dbe48e407080430d02011a039c0d50592173461d867700621da4110879f07ee054c74a83cb041e011c4fa8072821f0f341be410d90861c2207cc3071f1a0a547c740df8b06162407e40cf819e198c72182951c55033e00182951c81021e44388bf1c9501be9b4818080a30ab414a8ee30f963fa201cc2ad052a3c5a018c009065e4ddc0188039107e1d9403780510ca61f4498284a9094e033404380cb019e0474131827c819f00e441f806f065e00c4028930500124ddc3e884a9094e0334043883901961d9403c855d0af6194c14192ab063a04dc222914105be0f8a066c18911ed021e037805100720cbc0049377006220fc9828765107219dc61d8087062200244c8854d036e024613e88d30b5a1a9a043d3770fa2193c326867718762044276894a80df0cbc01c883f1072210c0188681001219dc9bb8c3b0f661ebc2e3877f095201bc82a950880df120c00a80b500de005c0038b9f08e630c2037c3c318450146004832f007220fc41c80310cee4ddc61d806f00e61e940488087090611d405a8050810f00241978c3b26ee19dc0188039108601bc41f80730122005441c86810f161bb438586630be2021c04983fd01470bcc0518a95184a35ec5c28c610f7a478407c8d2f06223462051d3d5075a308a049c3b12bc6174a043c32f006200e44218839107e002461d93770cee01bc03980910d021c2c05085cd0d8e198c2aa854f0aae17c400a878b0dda005c36a81b70b2610a4043809301464f541d895e313e9028e3de85a1002e183c2f884890c4a272c1ac8921124a4f1c989911b0762067c62840938b42005c004832f00721da434c84d909d617c43b288390c4a249404989cb075a4f1c5c58d1d07620b32049cc051b72306a043c0170dda0ccc0498087075a30c2049c3b12bc6272c4d5409181aa1e94a03847480e71a049e893011296232a037c009065e00e442180310cee4ddc61d85dd0bda01bc82a8073094e23dc04882310ad9024634086ff09ca0c72039c0d526ed01be037832f007200249bb80ab0eca035c01d828280df005401c883f10720cbc018868100124ddc24186ff019a02d4272805108ea1e940cd95c505e9014655083ad13d100e619780310d02002433b93771876162c384955901fa00e402887ef21b2013ca92405180124ddc197803100720e4438484a10d32556403c904300a2338400b800900bd00e60049377065e00c438492670db6556401c86771876415403780732a4a4efc86c88d280e70cbc018800926ee1c24250869900f21fbc8218051073501be00493770e12128434c84a7007201e447b952501221fbc82180518e961cfc0494031801219dc9bb8c3b065e00c40288039016e037c05183f30a9a01bc2fe80cf0cf202ac864810d00e60c8a086c279108a53ac14c84f480df00249bb80d509421a64253803b00864b84191813518ea562c0378e132a161a84392406f873e01ba051c0df065e00249bb8051006219dc61d85690bfa)))) (q (q (q (ReplayFast.packedGroup 6 0xfc084812d004a02046e58275085d04b601282d92349042601f95af062a1614012853b0212118c87a845d0a7e1a2c36586bf04ea03fc096810d00fe0afc122839a821b14ec001842f084e0432096c29316a103fe07f8e38821300fcad783150a8214fc17880250b0616142bb87f52a3a042409680ff001238e207fc53b055e03fc2138e5a825b14ec012841f024639646f68239022214544d982cb1cae1d2c71c41238b0215dc28c95048213009429d841f080a071421081091a362e244db8521000e24246bd91d9107608946c0929118c9042612180250a76107c02685e52a4e0424003812302de2e1442191d90736009c1c883f3155e1abc15e80c11b51048e6ef87e11bb10426688835716d500fe01f810902430abc0694109804a4694190803f0576013429d841f0a8216042bb842709320434001807f0d7e11b404e818e81ff0ab46d740d3804a0aec026853b083e1a2c121853f0a82160c2bb8e5b1ca210bc07f8db7093602b442c81b5086e1b2c13582bf1c3209140be403f804a14ec2c085830b0a15dc06991a51b1a04241ef923d04ce396c72881d9069600fc70c4109804a034c8d282f3087e14ec7278e391c6e391c3bc8427021a000c03f868f0d7e39143f086670d7211bc3ce40d38a76009420f85810b0615dc8d28d8d006e48f404dc27308da1454013866e807f0ca468d4037804a1bb4026853b083e1a2c121853f0a82160c2bb842f01fe36a424d80ad1c8221640da84370d9609ac15f8e1704e2392a012c03f006e0c6c18a8025247a16042bb81ba809303fc6db82af1b5100962c18577007e00dc18d80250fea1604232846b01a604340018315009205642a08251086a026c134835302b603fc105807e81ff0ab415c8e46804b00fc069810d000600dc18a831b009205642f385e30a7e14ec2a085810b0616142bb82770cfe0afc2338d8d0d9603fc0c790f3004a08ac29783f3067903fe29d85410a46213c00a818e81a700dc0248159048616042bb80ff027210bc06980ad021204b409d81fb04d611aa07fc5810aee075401b81590b0215dc07f846b08ca0b4409d80d32c7903fe01b803f062a05642f385e50b06161487e86cb04d650340018385052a38dc70b820c806f00fc0ac85e70bca16042c185850aee00dc18b818d024611ac87a80ff024209d40018385085e38e471b826b0d9a0034149836906962d8c1aa8b5e81ff15dc2c0812308ce11ac0c6815903ca36a408682b9000603fc72341e5824615dc2c081e4824700fc01b8317031a07d41398e370d12056412185e70b02160c2c2857704ee09a4232834b1c2e1d64355807f0246000c106c36918f907d60c682731c8e10bc15c81211b5106360c681f5055a00dc34481590b02160c2bb8121055e36dc03f827708ca09a4105c7590d5507d615681590b0215dc2358467031a048407f82af1b6d03fe3b3940c806f07d401b80ff0242000c14a8e4e83eb03fc09cc1590b0215dc13a846b0272035201bc0ff02b210fc0fa8dd71c7e12fc01b88ef10e603540838109013604b46c3947b1b8d07d607f8121031b0a54001412182b2502a07fc1210aee16040c6846b01fe09d41ed40ff857603fa0c6c27302420f6c07fc0ff055a36ea07fc3db055a03fa090c53b084103fe6cc85471b6500fe29d818d03ea0484105803f26e24da407f420b8aee1604235867f024207d40c681590a7e14ec08686cb0d9a000c3da940d01fd07d62c0857703a9079613a846a83ab09d40ddc27308d506362c08577031a11ac0d8c67f262d06360ac85810aee09dc48e846482b3042428b85e30b02175c2bb818d096606c42358273021a05620d8c275021a000c0cac6bf00fd063608485190942063413a898d085d063608484a1008a090c2a085810aee11ac139842f015a10d442c4173821a000a0adc5830b0a0d2c6dd8db31b5e36a46d68da31b6a365c33983290fc20a9415e8aec821b0a8414a8da8821316042bb846704ee1192051c01705d9025e29d85810aee366c15c82a1055a37ec0018de907be09cca158d831b7a042413a8d831be616042bb8df908d611344d84093a8be079201dc7e10eca0752007c3030ae20bec007829721120be4848400f860605cc79e400d8012025c007803b0126066c46580a327a24ddc1e285d10d0a094c00681410606187c17740978e1220fc0ca803b001e024c08688cb0e124ddc342870b0db6056c1168221002a0fcc41c8765012e309400b8488812f4ddc156818d0d3e0e640dd81b1012d07166178bdb06ae2cca0cac03b001e024c08688cb0e124ddc342870b0db6056c06388390141056e1f9818126ee20fc42180c5002e06c41cc8af2818b219460380c5157d00e601c815a831b0ab4150905882e70c0c0b982f91e6d04363848765001e024c00481d5038a00ec0ca818d0b7e1c2408683f3107e232c0dd819b0f620c242e841bb802e275432487e10ba24dcc36e8345299609a490881ba838b00ec1f981c483cb06b478441c58012024c0078195031a1c24465870b0db607120ebc651064e0d944e58bd0838b20fc0d881c483ab16a478d41c5907206cc0d541bb8c9612020d9c9cb0c7106c61be93c7111e15bc18a92450842107c07b41ad852a3c2a0d5c0391e49067e5598adb002e1d4420041958d0a0636049800f00124dda049c6df01261a0438540938012) (ReplayFast.packedGroup 6 0x3441d6948c81d710842d282c72a8e03ac2a38f75055a3b12075cf53055a3ad206cc42102f219040198eb50a8e3b12068c791075a138c019cf7f1f063b347c48f85006613ba05dc2f10032536205bc60b0c7d028e03a82e1125d02461a390d1162501d6006802b007a4da4b2294ef234a0024293847e807b4dcc3c083172b7a4694126402b801200ac01e93771faa00dc6f786df001a1a0493384e5107220fc28e81a10c160ffa01ec02b0f02002401e807507ee08cca18803107a60f2ca8180ff097501d6004818b007b00f4004800d01aa04dc363802b0f02024433d87ef01b24a2c16c87b0807b00ac3c08009007a19d461b8119015a01d41bd837900e60a32048c1372b1501ce372847900e501d6004803d1b9619d2039c645001217bc247860b0f5e1fbc41f8108807b00ac3c080090d0212a425384a1007a236c61d80310cee08842a682f100e6252c44382e510725322039c8db00620894110807907e617b405592950662562c3b29456807b00f409e81eb006100f625384a900561a041f980092bc6499c272883f0eca1474982823b019a30fc18c803d0aba00c42bf82210121011ea18818a807b236c1bd894a8057011c0068009005614ec305803d07e601cc30e822100ea4ddc25392bd008641548b992ff0bda49a203ac03d00e60fcc023800d0056182c09e807522e615fc05d40738056011c018807300eb04f4006860b0a76002425384911bde17bc1bd892e80e700c40da802b008e003430591730af200c436f853b07fd00f6023800d0056182c29d80090ec600c436f803d22e615e41fb817706de1e1cb0a403d894e0372015c149016e011c0048075007a01cc1fb802b286200c42fd83cf031a05841719565064501ce039803d80ea052405b8047001a002405186df286203ac19180d1007a012c0ca828281d700240768421032204d40b08017178e2d540b780eb0739058621580070e3502eea15821881470524004803126ee0884015854d2aca02ea03ac149016e011c004883f073623ac0b081bb00ea00c49bb822100561534ab283230146143a03ac047107e556441a800d0dbe04f40d0917500ea1254243881a80eb003400480371bde50048e9910303ce01d20ddc047107e23ac00483f7031a00c436f8176831b0f2c1e782ea82c3011c00680090952058406e417787ee0dbc4c982ea82c3011c00684a900124ddc0a480b707e606340b0883f008e1b7c38288eb06460a3ca158176831b17c441a818d026a0c8c0dd80170a1d0636004800d095205849bb4149816e011c0068009031a17c425484a30c164ddc36f819502920a6441a883f11d60bac1b7945907ee1ea40ddc421026a0c8c42a850f075a146a0a4c00901ba00240a44195926a45d20a4c1490506073c09a832306190636004818d26ee06540dac37b2bb50656023818d00124ddc36f8def006e0ffa0c6c0472862003425084a7031a002461d80310cee0b94a2c8cc70426252a0c6c0150012177409e803126ee08740fb413d8bda17842f385dd027902de023800d0012185c41d8609016e022c2509377006e06840f3813d86f2585205bc0b7027905c60569270816f011c421955911d60034304883b1082185c0048323103205c411286330c6202dc36f870522ea55a434193fb01a24fe4ab294d9007a00dc25682d908d211dc3ec95c082e320641918047108623ac006800907ee23c4a8193fb038e02da023c0090cea05c41bc837b1faa02b408c8c37008e010c94c8e95002a034430582fc82fb0ccc6bd4171801203620adc645262d05660d286a308b504e643381c0825b1ce479741238ee60e6a090c765267904360af85ee821301dc1cd40ff8db62042069d5170bdd026e2508708812f3f540ba88b301a9020617a831d033501fe75e82951d7500fe9fd9328806f05c415682b31c19009e00483f6804b009429d841f0b0215dc013803704ea09cc091846d0a2e0b2a01bc097004a013429d841f0486178c2a085d700fe043401b828108be023425880ad10b100de012810d00fe009c04b803f009a14ec20f868b0486179c29f858308c600dc36686cb057e0204a4a884f25ea02b48ec8399074607ec4238129271e107446f407f812e00942c08583021a04e499e86b100fd009e04b853b004a107c121853f0b02160c013810d013604e4069409b804a026c013810d01fe1614a8e803f009a14ec20f868b048614fc2a085770092126c0568859086e023401b86cb057e525440a8e471bb6364c12281bd1699026e0138583004a025c026853b083e090c2f1853f0a8216042eb810d01360a0422f808d10b202b425880d3a67a1ac423a409b804a469418a9373007e04e4a4a881501a6391a04bc53b004a107c2c0857704ce09ac134824b08da1264024403f807e025c01bc025234a04e418b8275024200dc72340978b0215dc04b846d007e009429d841f0d16090c2f1853f0b06175c139812304d204344c684150962038403c86aa812f00fc012845f0b0a026c18d90f5004a14ec20f849b0a2a146424c8049004e08e404b409ba34a009201fc12d0b0615dc3fa803f004a14ec20f85810aee048c084809b085d0426012853b083e178c2eb898d0962145c0248009059500fe084803f0a7600942c0857707be4694086813b85b224ba096c12d0273160429d8577004a0f7c0ca810c825b)) (q (ReplayFast.packedGroup 6 0x224448684430982355c3c88d5480670b1c62f8c4d072a2e6a00fc3ab003d00960b182d90b4e07c2001c0230056003401e838f09524af42538495276e1a141248009004a0b6416d88db0066108400180fd0bde198c41c89668067236c00684a9257a129c00485790c2e162401980130882567c1f98421002e264422280f9169500ce30c86170c3a131ca238421002e00cc64e80a70b850096011802b001a00f41c784a9257a129c3428009084250c4001805101fa20e4421802480a3185c30d80248007000c14a83da804b00ac006803d004650c41c784a9257a128424a868500120144012883f0262037c1cd886b1b1a1b6c067823f01ea1fd40038277119e04ac04381e320e23a2c6ca8ddd037a2d2a028c00d0046128424a802b276e1a14004861900a2566c2668757023901463758045049202a497f8859003e04a416f9490804b00ac006803d004650c41c784a9257a108402286850012009405483bb25fe007c094810505021d9403a40258056003401e802328620e3c25492bd0842129c0048051004a00ca028c76510890096028802b001a007c0118025276e120c3428249001202d403f83f7026e0a04049838305be069413184c680ff003401184a7005621149bd8483016a032c00f803d071e12a495e837f084212849db824900120ec41f985c503c20b7c4e583330be613fa03ac00d094e002421680fd1bca0a546f54051804600ac006803d071e12a495e80250942129c24a8009108a1bfc02883f3046208642bf81970b1e119403a8cef001202940cf8cbf191e33949ef8b5080eb00241db83ad014a067c58f890b175a14e45da405188420fdc216805100ea0dcc4c081790bde1e44703407584260e5c6fb85ef022637aa028c61d0796084c2f74025804600ac006803d071e12a495e8421094e0114004801525fe263442287650eae4b44012803380660a547bd8f750a8e3d4a019cf6b1ee2151c7a84025802a0094b078981075a257a012c01500120fcc10e8179014a1004053800709c5008e015800d007a002403a83150066128c0118025107e01fc43588eb267a1b6c2e781730272058c1b882f0804b008c1f9802b006600342518075062a0024012886b11d6556499e86db0b9e05cc09c816306e2540c17881f129a20cfc009839111da165c9549112804b008c1f9802b00660134006849900ea0c5401e800910721d944218757004a027c17080b70c7606fc058805128ce042c1cb40b187e6016405840b7813e1e1c03a82e10a7e0024015800d007a0c54019804d00461d943ab8025108620e41f984990922128c8bc8451047e58542e883e3003e083c1a883ed02161f843ff409f801200ac006803d00ea0c54019804d00461d943ab802507e6126424884a3049211d439180bb01da45e42af86b504d2055405b81010216027a076c84310720fcc015863b037e02dc05840bb86de02ea058c0090162174205bd5032bf2072a058c00906a20fb43f0864101173b8c14a8ee4804b003437f84990922128c12482dd13260cfc1a0834308ea173c0b982810d5609bc2bd917925d1008e015803300ea0c54006803d0492008c16e807f069e009203fd62d1b1e18ea012c00d0066128c004802b267a173c43581730cc600f42e8802301160e6c03a82dd05b60b641fb8499062a21141c8822511da36440f8863b0162438c01282770146045c15e869f016e1f84150817900fd028e09286b2804b0024012408b907221ac09886db2529008e015807500120fdc019804d001a126424884a3062a00f4124802310d604c44759559267a1b6c2e785d102e604e40b182f103de0a7c0f580a3011620ec97d857d22f218ec278808d0462053c06d864b084200ec3c882c72a962cccaf88b848117022c01540a3809a262cb16863b011a1b3444e408b801205cc2e783f7108a1f641c8808b0c62017425c8025800a027a011c02b00ea00241fb8033001a12642518483107220fc3b288430eae1bfc05180130032008c109959505e2193c3c280250b9e04e40f480b12b3609941408061046202d4049c3b70de9009600686ff0515008e004802b00ea00cc41c876510861d5c051883f001a12642518315007a09241708475004a024c05982a9029e45e40114093802a003424180b503de00241fb95a7025e192c01dc3b717110096347800d0dfe0924251849903de0bfc00983f709220094ad3810127e600ec3258b51075a2c7a01dc269255210fc2e88737007200ec1dc86670d6e24e436980b7055a024c2df40b79e2217247d381f3177100ee01c82a1035a16fc01d8456804b07bc0d0823f22f218ec012843324a625dc23640a3801a0fdc026824901460b8416f847510b210ec13186ab05021644044844500b64a2411840a3a9b206cc01cc0390355027e3258aa8806700ac0068075016e0c5401e8009084203dc99e8769027600cc048d31f095900ce004802b00ea0c54006803d016e108407b80a301760dbc03a802b00120c54006803d016e108407b80a30176092434286df01c24cf43b485d90e4604f40e3800907ee108407b933d0eae1da4421883f1072048400686ed0026002c059803304424fcc944837f0afe163c232809f000a22641bb93671552220419d8357012100ce241803301d7005406cc0b501a30edc0be403380120fdc21084830462036407580331302) (ReplayFast.packedGroup 6 0x129c3b28769260a14742a980a90d02017c3859373132200c401240a9830606243298043098e09f43548465258d009621d86530c9e0444340851d1092154c0d3859300d2009202fc6810caa1b6c37f83ef0862155c41e87ae80b31d94a1a86810e1612a49b994310cee30ec070877f20aa0164018c45300610166a1893730d021c2c24a8677095230ec070877f0bde41548648765015204443ab884909f201641eb805e80b3057c3b480432bee016410285c48153010ca1a80e103b61dfc3d0810d0325029e0c79328814b20fcaaf409f90be355a04bc20102b9024e1d383a91849023e12384cb09a210e41a940878c1a034a042c57d25f100ce000884300661c7c3038085010d006600c931f0b3e44140f685ee810f089441d808f001218cc1f980868117071c0614033845606442108225010a20ec04780090c66210c316884107e61ecc0198087806200ac03980c9012d00ce129931700664cf40a040859076023c042871f0d0a1a2400480010c6618b41158421032200ca042c085001a19e434186091076023c000863300560fcc112803102e201cc25683312b15021641d808f00120004319802b0c5a0fcc33a8073012d01feb04816c80f70ae409640758fc20cdc39c90aa80e71e3c89440718f2a2f5a023c2af05463e9a01ac0470069019e08f8675008a4dc40ce805280c70a5474e405981524bfc078885880ab3eb414a8fb480a71754157859c80a3011c33a811f22fe107c157829520f6151c7d64035806a42a2023c2af052a420201ec9c1102a00d61519066805b20e405a400180120fdc004802d000200f405681c7031600d402a83151fe6090418d90010ef23ff43368815051a1b947ff82f30dd21b9c36880431bd2379c6f5824728164d042418391002a007c03184212aca0b1c0ab815f050a123c7fb8ff907f6151420886fd128a2524430891912c60b5c16a869502061e7201ac03d000202b40048035038e0a340ad818a806b011c01e8001015a4d04a058009005a3e3c6f48deb00a220d401a80531fee12942fb9140806b014441c8835008e00f4000940b277e00d2029c4210a8e4004a61933480a3011c01e8001015a4d041c8940b001250c40168f8f00a20e6c422828d2c5a1b94210814d0fde1b34800863b137d014601e8001015a4d04a058483016a091c022801f28620142023c009007a011c000402d807a0004a18802d007a000405682470012062c029804528164d042418015003e2bc402c816707ee0a3402a86e70dd21b94031956502be123c0a9946707920f3405a8067107e0e6c157901d082240a2033c01503c200ec0038333173e242c8b340638c16060c0718a8880b300f400080ad0012062c02283f7051a1914129805906420dbc6e54059807a00240c58001015a0fdc14686e90dce1954578940b00a601cc2ee894e80ab071c14690c70315014e1578dfa806b000401e80ad00120a3437281c7135205341cd402d800200f40048047000200f4004943104ee02b41f283f7051a1b940a68269055e408c7ee8059005a3d7c1608107131900b6093805b062500060048071001a120c01e84a1094e000c34683f700020a547f48fe7006a3a1c08d802d0892014c7eb826b1fd619a43a58301045e3fbc25b882d2219014e0168055044601ec436886f0da623a412e8637081900d613b82691fd63f5c33484470e961a4c11186b7127224ec36988e9127e0972000c00900e200f400684830942129c7fb8ff9006a1cdc3b287571ff63ffc33484470d2213bc18086b700023a2449c82690da6096c7ec4035801200f47fa803504ee09a47ec805307763d5a029c00900e2000c7f983291ff61a4c006803d09423fe42538ff7088e19a47ef856d05e60f9446e911d0e7e22d47ff88d500f226bc1af4035801237ac01e80710d0a37a407e800d09423fe47fa8003275e129c7fb8ff307ee120c744802d0892018c1358fd9065200d41e883cd18f900d67ec80551ff23f7c15b8fff00a651347ab88b710f621c401a40639d123fec14083011ffe20b44b4403d801200f404582ad05423f7a01ec00900ea0d9c031803d0006037400686ed0dbe11ec033933d107220fc42187690e06176c8e3860b275a0ec40e38993084202cc085948d06ee22640038187162501d66cd82ad1bd1019e004892f0079018e004803d01ba01fc004803d000603742b6824f076601d441f886b0db6173c0b9806305ce20d4006801f22820f8c00b816880c702140a5806500ce018c42b828080eb00241d980dd007a00342b6824f003e0054241807500120fb400a8391010d01d641c80b500e9021ea6894d31396242a03fd33d00120982028c009107e20e4028801500eb078400b83b706650146038898d007b00f47fe82ad1de500f615c866080674694061804526820354057806e804b1d943ab950708e9000e00181630056008c0228249015621642f681df001a00f41c784a9257a128425393b7017a10844c886eb072200542228025003e07c41b8803311262d2c5da927d112e446c62081990cae07f2019c009084220d441c813106fe20bc2be858d0f76119c019800721a2249447c8051169a2ca401d8b431665014686889210a6a4e1403a87bf00a22f6a03acc012366305a028d21b174d00ce1bf8b4b006618540cc805117ae30945fe896f1845014693e88971136))) (q (q (ReplayFast.packedGroup 6 0xa7c0f785e10bce19ac9d680090f1e471c1be802713aa0ffc0e38083009a20fc246808f087211f4264888901de016c14082310fda1b34446807e809b002400780270152002c1c081ef06fa071c33891c70bce17841ff86550c9a093c121829f0cd64eb43c789d5108a1f6400b890b002a02240d4881f291a0404994800503a21db42c9806b0501005e04784390eda11f41558234802307143a880a48017005c005801100c6013400780090152000c33882d900ad0136004800f015220e40018671023e017418b831505b20b7c00a94590b3216c42af804d02ca45e42f886cb013a21d427892e106a644b426a808d018a0eb415c82ad10a2138c7bc408d815610041d680711772138caa982af035d018e008800b0012000c08f800f062e0c5405482df00c60054a2c85990b6201340b2917910ea13c40c0898106a6021e75e82af1d91018e004800f0152002c41c80030ce2005c16c81c5014a1d44018c333191e008e2d0875106ae2cf4a358b8a8023002c0078009000619c408f8001002e0c5405482d905c2090c0318405009a1a2c20f84250e2e1b2c372892b0502024404e82310046003c18a80630d16013421280a905b2047c20f871712561b2c140809d00ae19c2005c0a90012000c08f837b001e19c40248001002e0c5416c82e10486211430d80110dca24ac414911f07fe002c043860b00c610143458425092e038415f8227012202c4351828103a608c40188023075a0b4c33e8ce080470dfc21081c5000e008c0b78b84810f0024001811f0022005c42280a9001e0b64495800105c2090c0438251057e089ca028280810f0024001811f001e02a416c892b0dca0b8412180b1010e094411340878486077404884d68023017405480090006047c1bd8017108a20bc2c8857d001e19c418b831505b20b7c12180110ac21a2c0d38287010e061402b40878152003c001805d0012047c1bd8017108a20bc2be8315062e1584026868b0022164433882d9084a547402b401181520024001811f06f60de400b88450c36012498f85ef00ba20bc2c680870996134c00081330012000c08f80b30b2215f40078317062a02a416f82430ac2013424b80110c1a06141184087802e211402e80a90012000c08f837b105e1f4c2be800f062e0c5417082430ac2021c34580e0810f000c02e80a90012047c1bd8017108a20bc2be800f062a0c5c30d8561009a0de4024931f0bde164433882d905be090c322828710b2021c04984252a3a0232049c5910afa19c418a824302ca0614046c08d038a022c15681f31f69022e76d8e7b037a2d42043c0a9001e0b7c0048003023e0a1c121805d06f6005c422882f0afa0c5418b8561009a21642c8867100020b64041808702ca45e40458185011a116446086a506ae1cf46bf408781520024001811f050e19142c8857d002e211430d837b06f2003c338804900ba0c5c18a82d90ac2021c0268425092e547405881c50e76001c670408b8b2215f48bc818508b223040e28357018e359a00bc00f062e0c5405482df048620d40048001000620fc08f8251049e005c26185af04be1fd4273858d050e1b9442c808d050201940ff805f290e020e04181a3055e3d2a041c2b9055a429a02fc39b0dee0eb424690a7055a3d2a00bc00f062a0c5c0048003107e02a408f8379049e094412184210736030c20f84251b1a1b34270844b092e1b9403b400f8012066c049819b016e108400b816b01064694a7793690176002c02f808b001d020e8d280830a6e03dc29380c281774694a77933d10d607e407b40b7819602dc33891a501ba033c00b83af0ac244fc0cd85b101750376adb8647218a034e00b80cf8126066a065c0b70ce2017405491c7118610242d794cb033602ee1d483a7038902de8d280a9001a53bc126860b1c16158c475856f00ba013c1be406388424464061405580aa018c750405585460abc74c4047808e0152058c0b1016b0ae41c440b1a13a0ab47a2406180c20a8c14a908e815f0ae4156909481573c941578f3e8153272c07340a59a322e141ab8d7a81370bd400d820081330ef45d4409184521c72030d059055e41ba02ec3f30001016623b8d74809716ec295403782224cf2018cab3000208c4012c751075a2c4a011c7510bfe152c489885b075a35ec5c281c31a31006e3409373004a0ecc9bb8def006e1b7c933870b0062016402e847b0046038c41f83f70a3a1ebc3b487650eae013c0d2801b0efa3684025828925ea23140c780612259017e41f87b280470094018805d004600041f991c680bb4dcc012892f26ed013e3b4809080634dcc01293770dbe499c3b486810e1600dc6f780311b421d7c027855707fd013e012937326ee1b7c933876505064dcc01293770dbe499c3b4804f2856071c0a881cf27f500c60188059a6e600949bb86df24ce1da4340870b006e37bc2ac85570ebe0ffa018d373004a4ddc36f92670eca00c4141804fa6e600949bb86df24ce044410880dc80634dcc01293770dbe00c404c93fb051900c69b9802526ee1b7c93386810e1650ac8ac4025804a010c9b994310e12162c933809b187619dc25384a90db60b9482a90c902be21640278677187600c442787eb0fe21fbc02e8282809f057c9b99429127a55943d5804f0e1a04dca6a4025814a4dcca188c3b0cee017c02c86810e16) (ReplayFast.packedGroup 6 0x4e02e80a90336000400280150056471c3c7809b04020bd47ea81910ab247fc8c04005800a00ac0048081012e006c7ea804302e9004602e837c800b0174054801d13aa09440098005008a000412188a9131a26442a680d50d5e0df49e385e50bbe069418a8003075e0084008855f22ee21f4118402180020024421839b045608943198631036e016434e873100ed0046002898d06fa00744ea83af00020114454825104861abc0098421001206941be8003006a05fc406880f000201840088007004208c4012884517721aec02940259376112c262402180020874944857f0616242a008c0010cae0874944857f061600441d68791184500760028033262e191c4c6854d06fa034c1764013800a0114121880b0d5d001600080090486001430d883b106a20e400580a9001e0df48e3878f0042202c127933d04620e0433580490ce2018c0f7829f00b606a440f84210026135400e84b3080a18ec278845d138e059c9b9803f220e040492e8ce1004a142c03a807b02f23de2012c2bd15b5007626a800f0352207c0048671015227540058533008213c42dd92cb02ce1ab4135801d19160f0419683271e1900762108009005a001c8688941124e255c00e94db2b12303200ec1471131004e12184b10162107c1ba801c800b000400480130c2e18b40138005006e01242cf4005804e004c0198251000218b4319822b1082210c30b8025001205cc08f80390006221c002804b03ae16fa002c34504d2080c00280a280970264060814315a22b2c1df8acc804f0024013811f00060df2013c01300662754000862d0c6218cc115884110860e6c0128009006e19c40318027009a12c4027804a809b00cc12185e90dd201cc05c866b05c20c5c2b091770c76025420f404b801200dc33880010c5a18cc115884110860e6c2588401057a3cb4460845906ae20ca013c0090002004c3198037009a018c338803313aa093c128862d0c6208ac4208843073600941219373062a1e3c258804f004e0e04335829f031e0fa421b826b00960af420040278f1e002433886e7034a100415e94db09d2012c0138d8b04c653fc6b0404f955a2c1c1ab8ae9156e536c5e9404d816a3d141569492802702a4005837d002e1b9c0078009002620fc43582510486112c40689bb13aa009400082310b7a00c44958159039a0a02009c00f04a202a400b880d00160bcc1b18025000201349b987af0a8608c40dc802f00f2004a017c00907ca19c4031804f00be0ae4843802f1f69017e790835d1da900be193802e809f0abc1568edb1e6a0c9c87c82370521013600782510152090c00b81a5108a1aec00585df0bca00940008009064208c401fc1d12b4a072435340258002089410e80a900164f341be833d0049009e79888151e59009600082250152005c406800b06fa003c4ea824f04a208749e6800904861444944857f0b220094387892b05ee0a044ca8027107e1fd4098839b0e6226143d5806321c61354210802d0ea243444938957007e32c4a448c0c80973cb478583e708b100fe15e819e805b23440628f0f1e5a3cd419a94be804f0004112821d001221143ab867100ae0042012c001044a004e00980310152002c1be800f04a2032441f800d0906275400a8567005a0342009c0310152002c1be800f04a203243b48009107e471c006804f002e1b9c14680130bda0cf4406802728b200fc20992a9000a00945594027806202a4005837d001e09440648769001220fc1218017034a17b419e86e7051a03a43fb802713aa08c4025800504d2027402680c1075a260475c8ec307aa3afa025d48d075a18ac57789c3163500c600782510152090c00b81a500160df42f6833d0dce0a340748009004e020c02f800f04a202a41218017034a1aec004883f0ce22754025858f0b221aac13480650ace00c2032c00f004e018c00486710152002c1be80170dce0a3400985df238e179400c85ed067a2754179806528b200441d680a928b2242a032c009036e07242008029010e138c1d683d880c7002405780aa8097003c12880a90486005c0d286bb00121dcc41f800b06fa17b419e89d52512012c38b851f009a0eb46778ce5191e311c9988cf2809b52345d88bb9175a2e340728ba6809702a4005837d002e17b419e9289001e00243388251048606942ef85e5004e275401882310a56012ca8e86a72b4900c600a890b00470eb401880a4802f00240078027001602a43c791c706fa2754127825104864eb41c0866b03be179c2f081ef053e016c88f804d07fe071c32686550ce2020c00b828100ca01a403581ff00be20fc3b987d909aa164c2ca80630096005405080c700fe250c1d681670666022c01182af0d4a2d72025c04b0461018e8ac84b30e2e08c440f8424802f002400780270152090c005837d070207bc335824f053e447c0e38083238e179c2f083ff002e20fc3f687f300be10e423e84c90b25017e02f9486802f09ac00780090152002c1c081ef06fa071c33891c70bce17841ff86550486094401393ad0cd6093c14f805b223e01343c789d5108a005c3b686cb016212c42118063019a19649e683050142036c03f8207133e082203fc3ad0149018e36580a9001e2754127800b000e029c08a8063002a10040554063875a027a02dc445011208c2026c00f049e090c054800b0702)) (q (ReplayFast.packedGroup 5 0x4600d80a9003a002424180130006002c1be878f238e003c1218005002a20fc28f84b10d0a1b7c006c21b13aa0362004c00d003602a4009800300161e3c1be91c7001e090c00280150586275412780490ce20024008861b106a20e41f58019000e195437280a700ee135406b801f097a008600d8005002a0eb40528627124a323c5a888a319dd007e002801512150046004800d0006001400d8013001e450403182c30ce2159c12880a913aa002c3c7837d048600c400b892b25060694140871d0d46051426680b1130a20fc050801107ba01c2008c01b000a005401140098036004c001800d001602a41be800900621d744ba40098026003400180050036003c8a08063058619c4024824f01522754005837d238e005430d883510720fac00c89a9000e195437280a70b5a020c32f817b01621d0c39d908700ae0c9c6474007800a00546458b4d06ae0042001c00500063ab4a1882c3000204fc00380770245001e0098003015a0a34322931728620114756940b000a000409b813f0252002400d80a9106a4c7c26789d50486007c05e80150d921b341cd8021000e123407a84890dee42fa003c0070f56097c0b38005002a2694a2090e70b46137a010c1690009002600282c30026006c05489d50486007c2419105002a01743358859001201f441c85910b1a01b41358077010a33845a68c8b1ab200443df9531229e30aa008cc29075a35fa004c013003602a44ea80eb0009000e00480a9000600440098005002a01741be93c70ade00848d2894700ce066c2b1804712b22d3a010c0030022004c00d80a900ba0df42b78035278e0014000813f026e009c422824322de0c541708251008e00943b986bb0042069407095cb2afd0096009801b015201741be8315008e15bc4228005002a1d7401240118006009c00980050012000441f813f073600440d8931701f601da008c027107e0e6c004800300ba05fc00d80a9278e0df400e8013000a00548b78317062a0044abf82b10842014432b803d000e1222008c0a900ba0df417082df062e4f1c0028001027e20fc004824301e61cc403b867f0fe626ec18595ca800702a40018010804f02a4087800301520f3400980450486144c363880b070600149e385eb106a043c2b78009000200d409b813f025201bc8b78315008e009c135830522f2008600d8005002a1084030802100762d2c3c880070389009e0028015004b014c01d802180c206f402a40138012004a00dc3910009004e02e8001000a006c7ea813f023219d400980ad015230fc00280150056471c3c7831d1d2a12aca1780192ac9006e01580810036025a00ec4530009) (q (ReplayFast.packedGroup 3 0x3c259801113aa19c47f8863b09aa00541908551003e0eb405285f90041004600d80130006003c00280a90016471c3c7800909661a2c7f880170c75001e004801b0152004c001800b0f1e0df48e3800f000a004499e8ff1096618ec3458007002f20d43d5898b0616005a003c0030036004c00580a906fa004499e8671001e00144ea80151216006c0098003001602a4008800f000a471c3c7800906fa4cf4259884510160e040ef89d5003a19c40038ff10c76150c20284b109aa4d741798363002a0eb405285f90c4e249400c88e511224d3c0b3802f06ae02fc68a40198bf2001400a803b18ca356c6b88a072881) (ReplayFast.packedGroup 2 0x155f00ba001416180090906006c05480130006002c1be800f0486001400a801d00021a1499e86df107e0032000c0070002002400d80a90026000c005878f238e003c179800509620514338801126e600a2008c01b0152004c001800b238e0014004878f0962)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31030 : (runProg 6 (evenMask 217) (s31030,get4 s31030 0) p31030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h64 h78 h84 h87 h92 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3117 45),(R Z7341 u16 16),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),Z4252,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5162 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2337 45),(R Z6284 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3401,Z7628,(R Z167 u20 20)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4632,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1939,(R (R Z5523 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u113 Z2553 113),Z6745,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3684,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1314 30),Z4876,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2076,(R Z5623 u126 126),Z2076,Z2076⟩,⟨Z2772,Z6941,Z2772,Z2772⟩⟩,⟨⟨Z489,Z3876,Z489,Z489⟩,⟨(R Z1515 u94 94),Z5044,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2232 107),(R Z5872 u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),Z7160,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3236 u64 64),(R Z7386 u16 16),(R u65 Z32 65)⟩,⟨Z811,(R (R Z4404 u23 23) u87 87),Z811,Z811⟩,⟨Z1779,(R Z5183 u78 78),Z1779,Z1779⟩,⟨(R Z2456 u64 64),Z6406,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z194,Z3463,Z7676,Z194⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z4722 u126 126),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1985,(R (R Z5539 u23 23) u87 87),Z1985,Z1985⟩,⟨(R u113 Z2605 113),Z6825,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3758,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z4908 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2092,Z5711,Z2092,Z2092⟩,⟨Z2818,Z6971,Z2818,Z2818⟩⟩,⟨⟨(R u43 Z531 43),Z4004,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 (R u22 Z1533 22) 30),(R (R Z5071 u78 78) u126 126),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u43 Z2248 43),Z6044,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2975,Z7191,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3309 128),Z7428,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4476,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1840,(R (R Z5230 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u49 Z2505 49),Z6470,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3553,Z7838,(R u22 Z261 22)⟩,⟨(R (R Z1226 u20 20) u23 23),(R Z4764 u78 78),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2021,(R (R Z5560 u23 23) u87 87),Z2021,Z2021⟩,⟨(R u84 Z2667 84),(R Z6891 u92 92),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z395,Z3800,Z395,Z395⟩,⟨Z1398,(R (R Z4967 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5781 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2847,Z7018,Z2847,Z2847⟩⟩,⟨⟨(R Z587 u16 16),Z4100,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1588,(R Z5116 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2299 45),Z6112,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3011 43),Z7280,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3326,Z7573,(R u65 Z118 65)⟩,⟨(R u84 Z971 84),Z4552,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1878,(R Z5305 u126 126),Z1878,Z1878⟩,⟨(R u113 Z2521 113),Z6618,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z305,Z3613,Z305,Z305⟩,⟨Z1287,(R (R (R Z4824 u23 23) u87 87) u126 126),Z1287,Z1287⟩,⟨Z2055,(R (R Z5577 u23 23) u87 87),Z2055,Z2055⟩,⟨(R u113 Z2718 113),(R Z6918 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3843,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1439 u20 20),Z5007,(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨Z2205,(R Z5821 u126 126),Z2205,Z2205⟩,⟨(R u128 Z2875 128),(R Z7065 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4166 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1623 u87 87),(R Z5139 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2321 109),(R Z6236 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,(R Z7321 u16 16),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3145 109),(R (R Z7355 u16 16) u92 92),(R u65 Z19 65)⟩,⟨Z756,(R (R Z4376 u23 23) u87 87),Z756,Z756⟩,⟨Z1745,(R Z5168 u78 78),Z1745,Z1745⟩,⟨(R u109 Z2357 109),Z6298,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3418,Z7641,(R u84 Z175 84)⟩,⟨(R (R Z1089 u86 86) u87 87),Z4656,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1965,(R (R Z5527 u23 23) u87 87),Z1965,Z1965⟩,⟨(R u113 Z2557 113),(R Z6767 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3707,Z354,Z354⟩,⟨(R u30 Z1320 30),(R Z4881 u126 126),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2080,(R Z5645 u126 126),Z2080,Z2080⟩,⟨(R (R Z2784 u86 86) u126 126),Z6946,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z501,Z3882,Z501,Z501⟩,⟨(R u30 Z1520 30),(R Z5054 u126 126),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2236 107),Z5997,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,Z7170,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 Z3242 128),(R Z7392 u16 16),(R u1 Z37 1)⟩,⟨Z821,(R (R (R Z4414 u23 23) u87 87) u126 126),Z821,Z821⟩,⟨Z1784,(R Z5187 u78 78),Z1784,Z1784⟩,⟨(R (R Z2460 u16 16) u64 64),Z6426,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3488,Z7683,(R u65 Z221 65)⟩,⟨(R u22 Z1107 22),(R (R Z4737 u23 23) u87 87),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1989,(R (R Z5546 u23 23) u87 87),Z1989,Z1989⟩,⟨(R u113 Z2617 113),Z6859,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z381,Z3762,Z381,Z381⟩,⟨Z1362,(R Z4912 u78 78),Z1362,Z1362⟩,⟨Z2096,Z5740,Z2096,Z2096⟩,⟨Z2830,Z6976,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z547 107),Z4036,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 (R u22 Z1537 22) 30),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u43 Z2252 43),Z6054,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2987,Z7216,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 (R Z3313 u126 126) 128),Z7432,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4496,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,(R (R Z5234 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2509 113),Z6480,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z269,Z3572,Z269,Z269⟩,⟨Z1247,(R (R Z4770 u23 23) u87 87),Z1247,Z1247⟩,⟨Z2041,(R (R (R Z5564 u23 23) u87 87) u126 126),Z2041,Z2041⟩,⟨(R u84 Z2672 84),Z6897,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z399,Z3813,Z399,Z399⟩,⟨(R Z1409 u92 92),(R (R Z4973 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2176,Z5789,Z2176,Z2176⟩,⟨Z2856,Z7027,Z2856,Z2856⟩⟩,⟨⟨Z592,Z4120,Z592,Z592⟩,⟨Z1599,(R Z5123 u78 78),Z1599,Z1599⟩,⟨(R u45 Z2307 45),Z6124,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3031 107),(R (R Z7297 u16 16) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3337,(R Z7578 u92 92),(R u65 Z128 65)⟩,⟨(R u84 Z1018 84),Z4576,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1886,(R (R Z5509 u23 23) u87 87),Z1886,Z1886⟩,⟨(R u49 Z2525 49),Z6662,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z318,Z3633,Z318,Z318⟩,⟨Z1301,Z4841,Z1301,Z1301⟩,⟨Z2059,(R (R Z5581 u23 23) u87 87),Z2059,Z2059⟩,⟨(R u113 Z2726 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z460,Z3849,Z460,Z460⟩,⟨(R u30 Z1471 30),Z5015,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2214 43),(R Z5837 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z2880 128),Z7079,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4178 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1627 30),(R Z5144 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2325 109),(R Z6246 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3078 u64 64),(R Z7326 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3153 u126 126),(R Z7373 u16 16),(R u65 Z23 65)⟩,⟨Z772,(R (R Z4384 u23 23) u87 87),Z772,Z772⟩,⟨Z1756,(R Z5172 u78 78),Z1756,Z1756⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6334,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3434,(R Z7650 u92 92),(R u84 Z179 84)⟩,⟨(R Z1094 u87 87),Z4692,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1975,(R (R Z5531 u23 23) u87 87),Z1975,Z1975⟩,⟨(R u49 Z2576 49),(R Z6775 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,Z3713,Z360,Z360⟩,⟨(R u30 Z1325 30),Z4895,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2084,(R Z5670 u126 126),Z2084,Z2084⟩,⟨Z2790,Z6959,Z2790,Z2790⟩⟩,⟨⟨(R Z508 u78 78),Z3886,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 (R u22 Z1524 22) 30),(R Z5061 u78 78),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u107 Z2240 107),Z6008,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2958,(R (R Z7178 u16 16) u92 92),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3295 128),(R Z7413 u92 92),(R u1 Z41 1)⟩,⟨(R Z825 u78 78),(R (R Z4420 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1815 107),(R Z5191 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u128 Z2480 128),Z6438,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R u65 Z231 65),Z3498,Z7799,(R u65 Z231 65)⟩,⟨(R u22 Z1111 22),(R Z4751 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1993,(R (R Z5550 u23 23) u87 87),Z1993,Z1993⟩,⟨Z2639,Z6871,Z2639,Z2639⟩⟩,⟨⟨Z387,Z3767,Z387,Z387⟩,⟨Z1368,(R Z4918 u78 78),Z1368,Z1368⟩,⟨Z2100,(R Z5748 u126 126),Z2100,Z2100⟩,⟨(R Z2837 u87 87),Z6980,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4056,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1572,Z1572⟩,⟨(R u107 Z2272 107),Z6072,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2994 u126 126),Z7227,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3317,Z7464,Z88⟩,⟨(R u84 Z924 84),(R Z4508 u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1858,(R Z5256 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2513 113),Z6518,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3581,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1275,Z4783,Z1275,Z1275⟩,⟨Z2047,(R (R Z5568 u23 23) u87 87),Z2047,Z2047⟩,⟨Z2681,Z6902,Z2681,Z2681⟩⟩,⟨⟨Z403,Z3826,Z403,Z403⟩,⟨Z1417,(R (R (R Z4977 u23 23) u87 87) u126 126),Z1417,Z1417⟩,⟨Z2196,Z5798,Z2196,Z2196⟩,⟨(R Z2865 u64 64),Z7040,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z604,(R Z4140 u78 78),Z604,Z604⟩,⟨Z1605,(R Z5127 u78 78),Z1605,Z1605⟩,⟨(R u45 Z2311 45),(R Z6170 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3041 107),(R Z7303 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z150,Z3357,(R Z7594 u92 92),Z150⟩,⟨(R u84 Z1025 84),Z4596,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u45 Z1892 45),(R (R Z5515 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2529 49),Z6713,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z331,Z3649,Z331,Z331⟩,⟨Z1306,Z4848,Z1306,Z1306⟩,⟨Z2063,(R (R Z5585 u23 23) u87 87),Z2063,Z2063⟩,⟨(R u22 Z2738 22),(R Z6927 u16 16),(R u22 Z2738 22),(R u22 Z2738 22)⟩⟩,⟨⟨Z475,Z3860,Z475,Z475⟩,⟨Z1504,Z5024,Z1504,Z1504⟩,⟨(R u43 Z2223 43),(R Z5850 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z2886 128),Z7105,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R Z665 u78 78),Z4204,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u128 Z1660 128),(R Z5153 u78 78),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨Z2329,(R Z6264 u16 16),Z2329,Z2329⟩,⟨(R u128 Z3090 128),(R Z7330 u16 16),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3211,(R Z7381 u16 16),(R u65 Z28 65)⟩,⟨Z776,(R (R Z4394 u23 23) u87 87),Z776,Z776⟩,⟨Z1772,(R (R Z5176 u78 78) u126 126),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6386,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z185,Z3452,Z7669,Z185⟩,⟨(R u22 Z1099 22),Z4708,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1981,(R (R Z5535 u23 23) u87 87),Z1981,Z1981⟩,⟨(R u49 Z2591 49),Z6806,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z369,Z3722,Z369,Z369⟩,⟨Z1343,(R Z4901 u126 126),Z1343,Z1343⟩,⟨Z2088,(R Z5700 u126 126),Z2088,Z2088⟩,⟨(R Z2810 u23 23),Z6964,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u43 Z519 43),Z3976,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 (R u22 Z1528 22) 30),(R Z5066 u78 78),(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨(R u43 Z2244 43),Z6034,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2963,(R Z7184 u16 16),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3299 128),Z7419,(R u1 Z45 1)⟩,⟨(R Z829 u78 78),Z4452,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1828 107),(R (R Z5224 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2496 49),(R Z6454 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3506,Z7833,(R u65 Z239 65)⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z4757 u78 78),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z2006,(R (R Z5554 u23 23) u87 87),Z2006,Z2006⟩,⟨(R Z2652 u20 20),Z6887,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z391,Z3793,Z391,Z391⟩,⟨Z1383,Z4925,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5758,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2841,(R Z6995 u92 92),Z2841,Z2841⟩⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,⟨Z1579,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1579,Z1579⟩,⟨(R u107 Z2276 107),Z6088,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2998 u126 126),(R Z7238 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3321,(R Z7568 u92 92),(R u1 Z104 1)⟩,⟨(R (R Z958 u20 20) u23 23),Z4536,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1867,(R Z5283 u126 126),Z1867,Z1867⟩,⟨(R u113 Z2517 113),(R Z6550 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3587,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1281,(R (R Z4820 u23 23) u87 87),Z1281,Z1281⟩,⟨Z2051,(R (R Z5572 u23 23) u87 87),Z2051,Z2051⟩,⟨(R u113 Z2708 113),(R Z6907 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1429,Z4991,Z1429,Z1429⟩,⟨Z2201,Z5811,Z2201,Z2201⟩,⟨Z2869,(R (R Z7058 u16 16) u92 92),Z2869,Z2869⟩⟩,⟨⟨(R Z615 u92 92),(R Z4148 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1614,(R Z5135 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2315 109),Z6214,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3047,(R Z7308 u16 16),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3382,Z7610,(R Z162 u20 20)⟩,⟨(R u84 Z1034 84),(R Z4616 u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 Z1924 109),(R (R (R Z5519 u23 23) u87 87) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2549 113),Z6725,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z344,Z3672,Z344,Z344⟩,⟨Z1310,Z4859,Z1310,Z1310⟩,⟨Z2067,Z5603,Z2067,Z2067⟩,⟨(R u22 Z2750 22),Z6933,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z483,Z3868,Z483,Z483⟩,⟨Z1509,Z5032,Z1509,Z1509⟩,⟨(R u107 Z2227 107),Z5865,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),Z7114,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z741,Z4220,Z741,Z741⟩,⟨Z1678,(R Z5158 u78 78),Z1678,Z1678⟩,⟨(R u45 Z2333 45),(R Z6274 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3108 45),(R Z7337 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3119 45),(R (R Z7343 u16 16) u92 92),(R u1 Z9 1)⟩,⟨Z752,(R (R Z4370 u23 23) u87 87),Z752,Z752⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5163 u78 78) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2338 45),(R Z6285 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z172,Z3403,(R Z7633 u92 92),Z172⟩,⟨(R (R u84 Z1041 84) u92 92),Z4636,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1943,(R (R Z5524 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u113 Z2554 113),(R Z6748 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3686,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1317,Z4878,Z1317,Z1317⟩,⟨Z2077,(R Z5630 u126 126),Z2077,Z2077⟩,⟨(R Z2781 u126 126),Z6942,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z495,Z3878,Z495,Z495⟩,⟨(R Z1516 u94 94),Z5048,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2233 107),(R Z5966 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2930 113),Z7161,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3238 128),(R Z7388 u16 16),(R u65 Z34 65)⟩,⟨Z812,(R (R Z4408 u23 23) u87 87),Z812,Z812⟩,⟨Z1780,(R Z5184 u78 78),Z1780,Z1780⟩,⟨(R Z2457 u16 16),(R Z6410 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3464,Z7678,(R u1 Z195 1)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z4724 u126 126),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1986,(R (R (R Z5540 u23 23) u87 87) u126 126),Z1986,Z1986⟩,⟨(R u113 Z2613 113),Z6833,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3759,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z4909 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2093,Z5714,Z2093,Z2093⟩,⟨Z2819,(R Z6972 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z532 43),Z4012,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u30 (R u22 Z1534 22) 30),(R Z5072 u78 78),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R u43 Z2249 43),Z6046,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2976,(R Z7192 u92 92),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3310 128),Z7429,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4480,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1841,(R (R Z5231 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2506 113),Z6472,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3555,Z7843,Z262⟩,⟨(R u84 Z1244 84),(R Z4765 u78 78),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2028,(R (R Z5561 u23 23) u87 87),Z2028,Z2028⟩,⟨(R u84 Z2669 84),Z6893,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z396,Z3806,Z396,Z396⟩,⟨Z1399,(R (R Z4968 u23 23) u87 87),Z1399,Z1399⟩,⟨Z2155,(R Z5784 u126 126),Z2155,Z2155⟩,⟨Z2850,Z7022,Z2850,Z2850⟩⟩,⟨⟨(R Z588 u16 16),Z4104,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1591,(R Z5117 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2300 45),Z6118,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3016 43),Z7285,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3327,Z7574,(R u65 Z125 65)⟩,⟨(R u84 Z972 84),Z4556,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1879,(R Z5308 u126 126),Z1879,Z1879⟩,⟨Z2522,Z6620,Z2522,Z2522⟩⟩,⟨⟨Z307,Z3614,Z307,Z307⟩,⟨Z1290,(R (R Z4825 u23 23) u87 87),Z1290,Z1290⟩,⟨Z2056,(R (R Z5578 u23 23) u87 87),Z2056,Z2056⟩,⟨(R u113 Z2719 113),(R Z6919 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3845,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1466,Z5009,Z1466,Z1466⟩,⟨Z2206,Z5828,Z2206,Z2206⟩,⟨Z2876,(R Z7066 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u45 Z628 45),(R Z4168 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1624 u87 87),(R Z5140 u78 78),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2322 109),(R Z6242 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3073 u64 64),(R (R Z7322 u16 16) u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3147 109),(R (R Z7357 u16 16) u92 92),(R u65 Z20 65)⟩,⟨Z758,(R (R Z4378 u23 23) u87 87),Z758,Z758⟩,⟨Z1746,(R Z5169 u78 78),Z1746,Z1746⟩,⟨(R u109 Z2360 109),Z6300,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z176,Z3420,(R Z7644 u92 92),Z176⟩,⟨(R (R Z1090 u86 86) u87 87),Z4676,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1967,(R (R Z5528 u23 23) u87 87),Z1967,Z1967⟩,⟨(R u113 Z2558 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3708,Z356,Z356⟩,⟨Z1321,Z4884,Z1321,Z1321⟩,⟨Z2081,Z5647,Z2081,Z2081⟩,⟨(R (R Z2785 u86 86) u126 126),Z6947,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z505,Z3883,Z505,Z505⟩,⟨(R u30 (R u22 Z1521 22) 30),(R Z5056 u126 126),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u107 Z2237 107),Z6005,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,(R Z7173 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3244 128),(R Z7393 u16 16),(R u1 Z38 1)⟩,⟨Z822,(R (R (R Z4415 u23 23) u87 87) u126 126),Z822,Z822⟩,⟨(R u43 Z1789 43),(R (R Z5188 u78 78) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u128 Z2475 128),Z6428,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u65 Z225 65),Z3489,Z7685,(R u65 Z225 65)⟩,⟨(R u22 Z1108 22),Z4739,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1990,(R (R Z5547 u23 23) u87 87),Z1990,Z1990⟩,⟨Z2626,Z6863,Z2626,Z2626⟩⟩,⟨⟨Z382,Z3763,Z382,Z382⟩,⟨Z1364,(R Z4913 u78 78),Z1364,Z1364⟩,⟨Z2097,Z5743,Z2097,Z2097⟩,⟨Z2834,Z6977,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z548 107),(R Z4044 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1538 30),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u107 Z2269 107),Z6056,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2988,(R Z7217 u92 92),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 (R Z3314 u126 126) 128),(R Z7434 u92 92),(R u65 Z70 65)⟩,⟨Z883,Z4500,Z883,Z883⟩,⟨Z1851,(R Z5245 u126 126),Z1851,Z1851⟩,⟨(R u113 Z2510 113),Z6482,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z277,Z3575,Z277,Z277⟩,⟨(R (R Z1251 u86 86) u87 87),Z4772,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨Z2043,(R (R Z5565 u23 23) u87 87),Z2043,Z2043⟩,⟨(R u84 Z2673 84),Z6898,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z400,Z3818,Z400,Z400⟩,⟨(R Z1410 u92 92),(R (R Z4974 u23 23) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2177,Z5791,Z2177,Z2177⟩,⟨Z2859,Z7031,Z2859,Z2859⟩⟩,⟨⟨Z593,(R Z4124 u78 78),Z593,Z593⟩,⟨Z1601,(R Z5124 u78 78),Z1601,Z1601⟩,⟨(R u45 Z2308 45),(R Z6132 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3033 107),(R Z7300 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,Z7586,(R u65 Z130 65)⟩,⟨(R u84 Z1019 84),(R Z4584 u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1887,(R (R Z5510 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u49 Z2526 49),Z6674,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3637,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1302,Z4844,Z1302,Z1302⟩,⟨Z2060,(R (R (R Z5582 u23 23) u87 87) u126 126),Z2060,Z2060⟩,⟨Z2731,(R Z6924 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z466,Z3854,Z466,Z466⟩,⟨Z1477,(R Z5019 u126 126),Z1477,Z1477⟩,⟨(R u43 Z2216 43),Z5843,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 Z2881 128),Z7100,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4184 u78 78) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1636 30),(R Z5145 u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2326 109),(R Z6248 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3079 128),(R Z7327 u16 16),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u30 Z3165 30),(R Z7377 u16 16),(R u65 Z24 65)⟩,⟨Z773,(R (R Z4386 u23 23) u87 87),Z773,Z773⟩,⟨Z1768,(R Z5173 u78 78),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6336,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3437,Z7662,(R u84 Z181 84)⟩,⟨(R u22 Z1096 22),Z4696,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1976,(R (R Z5532 u23 23) u87 87),Z1976,Z1976⟩,⟨(R u49 Z2579 49),(R Z6777 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z363,Z3715,Z363,Z363⟩,⟨(R u30 Z1326 30),(R Z4896 u126 126),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2085,Z5671,Z2085,Z2085⟩,⟨Z2795,Z6960,Z2795,Z2795⟩⟩,⟨⟨(R Z510 u78 78),Z3898,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1525 30),(R Z5062 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2241 107),Z6014,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2959,(R Z7181 u16 16),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3296 128),Z7415,(R u1 Z42 1)⟩,⟨(R Z826 u78 78),Z4424,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1818 107),(R (R Z5192 u78 78) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u128 Z2481 128),Z6440,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3500,Z7819,(R u65 Z232 65)⟩,⟨(R u30 (R u22 Z1112 22) 30),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1994,(R (R Z5551 u23 23) u87 87),Z1994,Z1994⟩,⟨Z2645,Z6872,Z2645,Z2645⟩⟩,⟨⟨Z388,Z3769,Z388,Z388⟩,⟨Z1369,(R (R Z4919 u78 78) u126 126),Z1369,Z1369⟩,⟨Z2101,(R Z5750 u126 126),Z2101,Z2101⟩,⟨(R Z2838 u87 87),(R Z6982 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4068 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1575,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1575,Z1575⟩,⟨(R u107 Z2273 107),Z6074,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2995 u126 126),(R Z7228 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3318,Z7483,(R u1 Z89 1)⟩,⟨(R Z934 u86 86),Z4512,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1859,Z5257,Z1859,Z1859⟩,⟨(R u113 Z2514 113),(R Z6540 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3582,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1276,(R (R Z4814 u23 23) u87 87),Z1276,Z1276⟩,⟨Z2048,(R (R Z5569 u23 23) u87 87),Z2048,Z2048⟩,⟨(R u49 Z2682 49),Z6904,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z404,Z3827,Z404,Z404⟩,⟨Z1419,(R (R Z4978 u23 23) u87 87),Z1419,Z1419⟩,⟨Z2197,Z5807,Z2197,Z2197⟩,⟨(R Z2866 u64 64),Z7041,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z609,(R Z4142 u78 78),Z609,Z609⟩,⟨Z1608,(R Z5130 u78 78),Z1608,Z1608⟩,⟨(R u45 Z2312 45),(R Z6172 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3042 107),(R Z7304 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z152,Z3359,(R Z7595 u92 92),Z152⟩,⟨(R u84 Z1027 84),Z4600,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u45 Z1904 45),(R (R Z5516 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2530 49),(R Z6715 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z333,Z3651,Z333,Z333⟩,⟨Z1307,Z4851,Z1307,Z1307⟩,⟨Z2064,(R (R (R Z5586 u23 23) u87 87) u126 126),Z2064,Z2064⟩,⟨Z2746,(R Z6928 u16 16),Z2746,Z2746⟩⟩,⟨⟨Z477,Z3861,Z477,Z477⟩,⟨Z1505,Z5025,Z1505,Z1505⟩,⟨(R u43 Z2224 43),Z5854,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2889,(R Z7108 u92 92),Z2889,Z2889⟩⟩,⟨⟨(R u30 Z688 30),Z4206,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u128 Z1661 128),(R Z5154 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 Z2330 45),(R Z6266 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3095 128),(R Z7332 u16 16),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3232 u64 64),(R Z7383 u16 16),(R u65 Z29 65)⟩,⟨Z808,(R (R Z4396 u23 23) u87 87),Z808,Z808⟩,⟨Z1774,(R Z5177 u78 78),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6390,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3454,Z7673,(R u84 Z186 84)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z4716 u126 126),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1982,(R (R Z5536 u23 23) u87 87),Z1982,Z1982⟩,⟨(R u113 Z2602 113),Z6812,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z372,Z3733,Z372,Z372⟩,⟨Z1353,(R Z4903 u126 126),Z1353,Z1353⟩,⟨Z2089,(R Z5705 u126 126),Z2089,Z2089⟩,⟨(R Z2813 u23 23),Z6966,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u43 Z521 43),(R Z3980 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1529 30),(R Z5068 u78 78),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u43 Z2245 43),(R Z6038 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2965,(R Z7185 u16 16),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3300 128),Z7420,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4464 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),(R (R Z5225 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2499 49),(R Z6456 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z244,Z3519,Z7834,Z244⟩,⟨Z1201,(R Z4759 u78 78),Z1201,Z1201⟩,⟨Z2017,(R (R Z5555 u23 23) u87 87),Z2017,Z2017⟩,⟨(R u84 Z2661 84),Z6888,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z392,Z3794,Z392,Z392⟩,⟨Z1384,Z4929,Z1384,Z1384⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5759 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2843,(R Z6997 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z573,Z4084,Z573,Z573⟩,⟨Z1582,(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126),Z1582,Z1582⟩,⟨(R u107 Z2277 107),Z6094,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2999,(R Z7255 u92 92),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3322,Z7570,(R u65 Z115 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z4540,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1870,Z5288,Z1870,Z1870⟩,⟨(R u113 Z2518 113),(R Z6554 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3599,Z300,Z300⟩,⟨Z1283,(R (R Z4821 u23 23) u87 87),Z1283,Z1283⟩,⟨Z2052,(R (R Z5574 u23 23) u87 87),Z2052,Z2052⟩,⟨(R u113 Z2712 113),Z6913,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z429,Z3831,Z429,Z429⟩,⟨Z1432,Z4994,Z1432,Z1432⟩,⟨Z2202,(R Z5814 u126 126),Z2202,Z2202⟩,⟨Z2870,(R Z7061 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z616 u92 92),(R Z4152 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1617,(R (R Z5136 u78 78) u126 126),Z1617,Z1617⟩,⟨(R u109 Z2316 109),Z6218,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R (R Z7310 u16 16) u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3388,Z7614,(R Z164 u20 20)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4620,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u109 Z1925 109),(R (R Z5520 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2550 113),Z6727,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3675,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1311,Z4868,Z1311,Z1311⟩,⟨Z2068,(R Z5606 u126 126),Z2068,Z2068⟩,⟨(R u22 Z2754 22),Z6934,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z484,Z3873,Z484,Z484⟩,⟨Z1510,(R Z5034 u126 126),Z1510,Z1510⟩,⟨(R u107 Z2228 107),(R Z5866 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2916,Z7116,Z2916,Z2916⟩⟩,⟨⟨(R Z746 u16 16),Z4232,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2334 45),(R Z6278 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3111 45),(R Z7338 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u45 Z3121 45),(R Z7349 u16 16),(R u1 Z12 1)⟩,⟨Z753,(R (R Z4372 u23 23) u87 87),Z753,Z753⟩,⟨Z1731,(R Z5164 u78 78),Z1731,Z1731⟩,⟨(R u45 Z2339 45),(R Z6286 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3412,Z7635,(R u84 Z173 84)⟩,⟨(R Z1068 u23 23),(R Z4644 u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1962,(R (R Z5525 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u113 Z2555 113),Z6758,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3688,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1318 30),Z4879,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2078,(R Z5636 u126 126),Z2078,Z2078⟩,⟨(R (R Z2782 u86 86) u126 126),Z6943,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z499,Z3880,Z499,Z499⟩,⟨(R Z1517 u94 94),(R Z5049 u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2234 107),Z5978,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),Z7165,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3239 128),(R Z7389 u16 16),Z35⟩,⟨Z813,(R (R Z4412 u23 23) u87 87),Z813,Z813⟩,⟨Z1781,(R (R Z5185 u78 78) u126 126),Z1781,Z1781⟩,⟨(R (R Z2458 u16 16) u64 64),Z6418,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3465,Z7679,(R u1 Z200 1)⟩,⟨(R u22 Z1105 22),(R Z4732 u126 126),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1987,(R (R Z5541 u23 23) u87 87),Z1987,Z1987⟩,⟨(R u113 Z2614 113),(R Z6842 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3760,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1360,(R Z4910 u78 78),Z1360,Z1360⟩,⟨Z2094,(R Z5715 u126 126),Z2094,Z2094⟩,⟨Z2821,Z6974,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z542 107),Z4016,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1535 30),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u43 Z2250 43),Z6050,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2982,Z7200,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 (R Z3311 u126 126) 128),Z7430,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4484,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1847,(R (R Z5232 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u113 Z2507 113),Z6474,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3559,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u84 Z1245 84),(R (R Z4766 u78 78) u126 126),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2032,(R (R Z5562 u23 23) u87 87),Z2032,Z2032⟩,⟨(R u84 Z2670 84),Z6894,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z397,Z3810,Z397,Z397⟩,⟨(R Z1407 u92 92),(R (R Z4971 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2169,(R Z5786 u126 126),Z2169,Z2169⟩,⟨Z2852,Z7023,Z2852,Z2852⟩⟩,⟨⟨(R Z590 u16 16),Z4108,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1593 u23 23),(R Z5118 u78 78),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2301 45),Z6120,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3018 43),(R Z7294 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3328,Z7575,(R u65 Z126 65)⟩,⟨(R Z988 u87 87),Z4560,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1884,(R Z5310 u126 126),Z1884,Z1884⟩,⟨(R u49 Z2523 49),Z6658,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z309,Z3620,Z309,Z309⟩,⟨Z1292,(R Z4836 u126 126),Z1292,Z1292⟩,⟨Z2057,(R (R (R Z5579 u23 23) u87 87) u126 126),Z2057,Z2057⟩,⟨(R u113 Z2720 113),(R Z6920 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨(R u30 Z1467 30),(R Z5010 u126 126),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2212 43),(R Z5830 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z2877 128),Z7069,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4172 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1625,(R Z5141 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2323 109),(R Z6244 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3075 u64 64),(R Z7324 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3150 109),(R (R Z7358 u16 16) u92 92),(R u65 Z21 65)⟩,⟨Z761,(R (R Z4380 u23 23) u87 87),Z761,Z761⟩,⟨Z1754,(R (R Z5170 u78 78) u126 126),Z1754,Z1754⟩,⟨(R (R Z2381 u78 78) u126 126),Z6302,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u84 Z177 84),Z3432,(R Z7646 u92 92),(R u84 Z177 84)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4680,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1972,(R (R Z5529 u23 23) u87 87),Z1972,Z1972⟩,⟨Z2574,(R Z6772 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z357,Z3710,Z357,Z357⟩,⟨Z1323,Z4885,Z1323,Z1323⟩,⟨Z2082,(R Z5650 u126 126),Z2082,Z2082⟩,⟨(R (R Z2786 u86 86) u126 126),Z6948,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R Z506 u78 78),Z3884,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1522 30),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2238 107),Z6006,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2949,(R Z7175 u16 16),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3246 128),(R Z7395 u16 16),(R u1 Z39 1)⟩,⟨Z823,(R (R (R Z4416 u23 23) u87 87) u126 126),Z823,Z823⟩,⟨(R u43 Z1792 43),(R Z5189 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u128 Z2477 128),Z6430,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3495,(R Z7693 u92 92),(R u65 Z226 65)⟩,⟨(R u30 (R u22 Z1109 22) 30),Z4743,(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1991,(R (R Z5548 u23 23) u87 87),Z1991,Z1991⟩,⟨Z2628,Z6869,Z2628,Z2628⟩⟩,⟨⟨Z383,Z3764,Z383,Z383⟩,⟨Z1365,(R Z4916 u78 78),Z1365,Z1365⟩,⟨Z2098,Z5744,Z2098,Z2098⟩,⟨(R Z2835 u87 87),Z6978,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4048,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 (R u22 Z1539 22) 30),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨(R u107 Z2270 107),Z6058,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2992,Z7223,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3315 128),Z7442,(R u65 Z71 65)⟩,⟨(R Z907 u20 20),(R Z4505 u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1853,Z5253,Z1853,Z1853⟩,⟨(R u113 Z2511 113),Z6484,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z286,Z3578,Z286,Z286⟩,⟨Z1254,Z4773,Z1254,Z1254⟩,⟨Z2044,(R (R Z5566 u23 23) u87 87),Z2044,Z2044⟩,⟨(R u84 Z2674 84),Z6899,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z401,Z3823,Z401,Z401⟩,⟨(R Z1411 u92 92),(R (R Z4975 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2178,Z5792,Z2178,Z2178⟩,⟨(R Z2861 u64 64),Z7032,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z596,(R (R (R Z4134 u23 23) u78 78) u87 87),Z596,Z596⟩,⟨Z1602,(R (R Z5125 u78 78) u126 126),Z1602,Z1602⟩,⟨(R u45 Z2309 45),Z6140,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3035 107),(R Z7301 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z139,Z3351,(R Z7589 u92 92),Z139⟩,⟨(R u84 Z1021 84),Z4588,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1888,(R (R Z5512 u23 23) u87 87),Z1888,Z1888⟩,⟨(R u49 Z2527 49),Z6690,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z328,Z3639,Z328,Z328⟩,⟨Z1304,Z4846,Z1304,Z1304⟩,⟨Z2061,(R (R Z5583 u23 23) u87 87),Z2061,Z2061⟩,⟨Z2734,(R Z6925 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z471,Z3858,Z471,Z471⟩,⟨Z1483,Z5022,Z1483,Z1483⟩,⟨(R u43 Z2221 43),(R Z5845 u126 126),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z2883 128),Z7103,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4188 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5146 u78 78) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2327 109),(R (R Z6254 u16 16) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3083 128),(R Z7328 u16 16),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u30 Z3176 30),(R Z7379 u16 16),(R u65 Z25 65)⟩,⟨Z774,(R (R Z4388 u23 23) u87 87),Z774,Z774⟩,⟨Z1769,(R Z5174 u78 78),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6350,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3439,Z7663,(R u84 Z183 84)⟩,⟨(R u30 (R u22 Z1097 22) 30),(R Z4701 u126 126),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z1979,(R (R Z5533 u23 23) u87 87),Z1979,Z1979⟩,⟨(R u49 Z2587 49),Z6787,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z365,Z3716,Z365,Z365⟩,⟨Z1341,Z4897,Z1341,Z1341⟩,⟨Z2086,(R Z5678 u126 126),Z2086,Z2086⟩,⟨Z2801,(R Z6961 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R Z511 u78 78),Z3926,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1526 30),(R Z5064 u78 78),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2242,Z6018,Z2242,Z2242⟩,⟨Z2960,(R Z7182 u16 16),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3297 128),Z7417,(R u1 Z43 1)⟩,⟨(R Z827 u78 78),Z4432,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z5222 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2483,Z6442,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z233 65),Z3503,Z7821,(R u65 Z233 65)⟩,⟨(R u30 (R u22 Z1113 22) 30),(R Z4755 u78 78),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1995,(R (R Z5552 u23 23) u87 87),Z1995,Z1995⟩,⟨(R Z2650 u20 20),Z6884,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z389,Z3771,Z389,Z389⟩,⟨Z1371,(R Z4920 u78 78),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5751,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2839 u87 87),Z6988,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4072,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1576,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1576,Z1576⟩,⟨(R u107 Z2274 107),Z6082,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2996,Z7234,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,Z7484,(R u1 Z91 1)⟩,⟨Z936,Z4516,Z936,Z936⟩,⟨Z1862,(R Z5275 u126 126),Z1862,Z1862⟩,⟨(R u113 Z2515 113),(R Z6545 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3585,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1278,(R (R Z4815 u23 23) u87 87),Z1278,Z1278⟩,⟨Z2049,(R (R (R Z5570 u23 23) u87 87) u126 126),Z2049,Z2049⟩,⟨(R u49 Z2694 49),Z6905,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z405,Z3828,Z405,Z405⟩,⟨Z1420,Z4986,Z1420,Z1420⟩,⟨Z2198,Z5808,Z2198,Z2198⟩,⟨Z2867,(R Z7054 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z612 u92 92),(R Z4144 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1610,(R Z5131 u78 78),Z1610,Z1610⟩,⟨(R u109 Z2313 109),Z6182,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3044 107),(R Z7305 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z156,Z3373,Z7607,Z156⟩,⟨(R u84 Z1028 84),Z4604,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u45 Z1905 45),(R (R Z5517 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2531 49),Z6718,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z335,Z3653,Z335,Z335⟩,⟨(R u30 Z1308 30),Z4854,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2065,Z5593,Z2065,Z2065⟩,⟨Z2748,(R Z6929 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z478,Z3863,Z478,Z478⟩,⟨Z1506,Z5026,Z1506,Z1506⟩,⟨(R u43 Z2225 43),(R Z5860 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2893,Z7111,Z2893,Z2893⟩⟩,⟨⟨(R Z693 u16 16),Z4208,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u128 Z1671 128),(R (R Z5155 u78 78) u126 126),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u45 Z2331 45),(R Z6270 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3102 u92 92),(R (R Z7333 u16 16) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3234 u64 64),(R Z7384 u16 16),(R u65 Z30 65)⟩,⟨Z809,(R (R Z4400 u23 23) u87 87),Z809,Z809⟩,⟨Z1775,(R (R Z5181 u78 78) u126 126),Z1775,Z1775⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6402,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3458,Z7674,(R u84 Z187 84)⟩,⟨(R u22 Z1101 22),Z4720,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1983,(R (R Z5537 u23 23) u87 87),Z1983,Z1983⟩,⟨(R u113 Z2603 113),Z6814,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3735,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4904 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2090,(R Z5707 u126 126),Z2090,Z2090⟩,⟨Z2815,Z6967,Z2815,Z2815⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z3996 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1531 30),(R Z5069 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u43 Z2246 43),(R Z6040 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2968,(R Z7186 u16 16),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3307 128),Z7421,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4468,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R (R Z5227 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u49 Z2502 49),Z6464,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z247,Z3524,Z7835,Z247⟩,⟨(R u22 Z1217 22),(R Z4761 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2018,(R (R Z5556 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u84 Z2663 84),Z6889,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z393,Z3797,Z393,Z393⟩,⟨Z1385,(R Z4935 u126 126),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5772 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2844,(R Z6999 u92 92),Z2844,Z2844⟩⟩,⟨⟨Z579,Z4088,Z579,Z579⟩,⟨Z1584,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1584,Z1584⟩,⟨(R u107 Z2278 107),(R Z6106 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3005 43),Z7275,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3324,Z7571,(R u65 Z116 65)⟩,⟨(R Z960 u20 20),(R Z4546 u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1875,(R Z5290 u126 126),Z1875,Z1875⟩,⟨(R u113 Z2519 113),(R Z6558 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z302,Z3601,Z302,Z302⟩,⟨Z1284,(R (R Z4822 u23 23) u87 87),Z1284,Z1284⟩,⟨Z2053,(R (R (R Z5575 u23 23) u87 87) u126 126),Z2053,Z2053⟩,⟨(R u113 Z2713 113),Z6915,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3837,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1434 u20 20),(R Z5000 u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2203,Z5818,Z2203,Z2203⟩,⟨(R u128 Z2871 128),(R Z7062 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4156 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1621,(R Z5137 u78 78),Z1621,Z1621⟩,⟨(R u109 Z2317 109),Z6222,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3056,(R Z7316 u16 16),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3392,Z7623,(R Z165 u20 20)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4624,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u109 Z1930 109),(R (R Z5521 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2551 113),Z6736,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z348,Z3680,Z348,Z348⟩,⟨(R u30 Z1312 30),Z4871,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2069,(R Z5615 u126 126),Z2069,Z2069⟩,⟨Z2755,(R Z6936 u92 92),Z2755,Z2755⟩⟩,⟨⟨Z485,Z3874,Z485,Z485⟩,⟨(R Z1513 u94 94),Z5038,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2229 107),(R Z5868 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),(R Z7131 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4240,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5160 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2335 45),(R Z6280 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3113 45),(R Z7339 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3143 109),(R (R Z7354 u16 16) u92 92),(R u1 Z18 1)⟩,⟨Z755,(R (R Z4374 u23 23) u87 87),Z755,Z755⟩,⟨Z1742,(R Z5167 u78 78),Z1742,Z1742⟩,⟨(R u109 Z2356 109),(R Z6288 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z174,Z3413,Z7639,Z174⟩,⟨Z1088,Z4648,Z1088,Z1088⟩,⟨Z1964,(R (R Z5526 u23 23) u87 87),Z1964,Z1964⟩,⟨(R u113 Z2556 113),(R Z6766 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3690,Z353,Z353⟩,⟨(R u30 Z1319 30),Z4880,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2079,Z5644,Z2079,Z2079⟩,⟨(R Z2783 u86 86),Z6944,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z500,Z3881,Z500,Z500⟩,⟨Z1518,(R Z5052 u126 126),Z1518,Z1518⟩,⟨(R u107 Z2235 107),Z5982,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2937 113),Z7167,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3241 128),(R Z7390 u16 16),(R u1 Z36 1)⟩,⟨Z820,(R (R (R Z4413 u23 23) u87 87) u126 126),Z820,Z820⟩,⟨Z1782,(R Z5186 u78 78),Z1782,Z1782⟩,⟨(R (R Z2459 u16 16) u64 64),Z6422,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3467,Z7682,(R u1 Z206 1)⟩,⟨(R u30 (R u22 Z1106 22) 30),(R Z4733 u78 78),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1988,(R (R Z5544 u23 23) u87 87),Z1988,Z1988⟩,⟨(R u113 Z2616 113),Z6857,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,Z3761,Z380,Z380⟩,⟨Z1361,(R Z4911 u78 78),Z1361,Z1361⟩,⟨Z2095,(R Z5730 u126 126),Z2095,Z2095⟩,⟨Z2827,Z6975,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z545 107),Z4020,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 (R u22 Z1536 22) 30),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u43 Z2251 43),Z6052,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2986,Z7215,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 (R Z3312 u126 126) 128),Z7431,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4492,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1849,(R (R (R Z5233 u23 23) u87 87) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z6478,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3560,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u84 Z1246 84),(R Z4767 u78 78),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2035,(R (R Z5563 u23 23) u87 87),Z2035,Z2035⟩,⟨Z2671,Z6895,Z2671,Z2671⟩⟩,⟨⟨Z398,Z3811,Z398,Z398⟩,⟨(R Z1408 u92 92),(R (R Z4972 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2175,(R Z5788 u126 126),Z2175,Z2175⟩,⟨Z2853,Z7025,Z2853,Z2853⟩⟩,⟨⟨(R Z591 u16 16),(R Z4116 u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1594 u23 23),(R Z5122 u78 78),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2306 45),Z6122,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3028 107),(R Z7295 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3333,Z7576,(R u65 Z127 65)⟩,⟨(R u84 Z1016 84),Z4568,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1885,(R Z5312 u126 126),Z1885,Z1885⟩,⟨(R u49 Z2524 49),Z6660,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z315,Z3632,Z315,Z315⟩,⟨Z1293,Z4838,Z1293,Z1293⟩,⟨Z2058,(R (R Z5580 u23 23) u87 87),Z2058,Z2058⟩,⟨(R u113 Z2725 113),(R Z6921 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z459,Z3848,Z459,Z459⟩,⟨(R u30 Z1468 30),Z5012,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2213 43),(R Z5835 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2878,Z7078,Z2878,Z2878⟩⟩,⟨⟨(R u109 Z657 109),(R Z4176 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1626 30),(R Z5143 u78 78),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2324 109),(R Z6245 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3077 u64 64),(R Z7325 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3151 109),(R (R Z7360 u16 16) u92 92),(R u65 Z22 65)⟩,⟨Z764,(R (R Z4382 u23 23) u87 87),Z764,Z764⟩,⟨Z1755,(R Z5171 u78 78),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6304,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z178,Z3433,(R Z7648 u92 92),Z178⟩,⟨(R Z1093 u86 86),(R Z4688 u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1973,(R (R (R Z5530 u23 23) u87 87) u126 126),Z1973,Z1973⟩,⟨Z2575,(R Z6773 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z359,Z3712,Z359,Z359⟩,⟨(R u30 Z1324 30),Z4894,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2083,(R Z5661 u126 126),Z2083,Z2083⟩,⟨Z2787,Z6955,Z2787,Z2787⟩⟩,⟨⟨(R Z507 u78 78),Z3885,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1523 30),(R Z5060 u78 78),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2239 107),Z6007,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2952,(R Z7176 u16 16),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3263,Z7411,(R u1 Z40 1)⟩,⟨(R Z824 u78 78),(R (R Z4418 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1807,(R (R Z5190 u78 78) u126 126),Z1807,Z1807⟩,⟨(R u128 Z2478 128),Z6434,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3496,(R Z7695 u92 92),(R u65 Z227 65)⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z4749 u126 126),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1992,(R (R (R Z5549 u23 23) u87 87) u126 126),Z1992,Z1992⟩,⟨Z2633,Z6870,Z2633,Z2633⟩⟩,⟨⟨Z384,Z3765,Z384,Z384⟩,⟨Z1367,(R Z4917 u78 78),Z1367,Z1367⟩,⟨Z2099,(R Z5745 u126 126),Z2099,Z2099⟩,⟨(R Z2836 u87 87),Z6979,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4052 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1542 30),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨(R u107 Z2271 107),(R Z6062 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2993 u126 126),Z7225,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨Z87,(R u128 (R Z3316 u126 126) 128),(R Z7451 u92 92),Z87⟩,⟨(R u84 Z923 84),(R Z4507 u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1856,Z5255,Z1856,Z1856⟩,⟨(R u113 Z2512 113),Z6486,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3579,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1255,(R Z4782 u126 126),Z1255,Z1255⟩,⟨Z2046,(R (R Z5567 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2675,(R Z6901 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z402,Z3825,Z402,Z402⟩,⟨Z1416,(R (R Z4976 u23 23) u87 87),Z1416,Z1416⟩,⟨Z2193,Z5797,Z2193,Z2193⟩,⟨(R Z2864 u64 64),(R Z7037 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z602,(R (R (R Z4136 u23 23) u78 78) u87 87),Z602,Z602⟩,⟨Z1604,(R Z5126 u78 78),Z1604,Z1604⟩,⟨(R u45 Z2310 45),Z6158,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3037 107),(R Z7302 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z141,Z3352,(R Z7593 u92 92),Z141⟩,⟨(R u84 Z1022 84),Z4592,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1889,(R (R Z5514 u23 23) u87 87),Z1889,Z1889⟩,⟨(R u49 Z2528 49),Z6694,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z330,Z3641,Z330,Z330⟩,⟨Z1305,(R Z4847 u126 126),Z1305,Z1305⟩,⟨Z2062,(R (R (R Z5584 u23 23) u87 87) u126 126),Z2062,Z2062⟩,⟨Z2737,(R Z6926 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z472,Z3859,Z472,Z472⟩,⟨Z1503,Z5023,Z1503,Z1503⟩,⟨(R u43 Z2222 43),(R Z5848 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z2884 128),Z7104,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4200 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1659,(R Z5147 u78 78),Z1659,Z1659⟩,⟨(R u109 Z2328 109),(R (R Z6256 u16 16) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3089 128),(R Z7329 u16 16),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3179 u64 64),(R Z7380 u16 16),(R u65 Z27 65)⟩,⟨Z775,(R (R Z4392 u23 23) u87 87),Z775,Z775⟩,⟨Z1770,(R Z5175 u78 78),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6354,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3451,Z7665,(R u84 Z184 84)⟩,⟨(R u22 Z1098 22),(R Z4704 u126 126),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1980,(R (R Z5534 u23 23) u87 87),Z1980,Z1980⟩,⟨(R u49 Z2588 49),Z6800,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3719,Z366,Z366⟩,⟨Z1342,(R Z4899 u126 126),Z1342,Z1342⟩,⟨Z2087,(R Z5685 u126 126),Z2087,Z2087⟩,⟨Z2804,Z6963,Z2804,Z2804⟩⟩,⟨⟨Z512,Z3934,Z512,Z512⟩,⟨(R u30 (R u22 Z1527 22) 30),(R Z5065 u78 78),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u43 Z2243 43),Z6030,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2962,(R Z7183 u16 16),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3298 128),Z7418,(R u1 Z44 1)⟩,⟨Z828,Z4448,Z828,Z828⟩,⟨(R u107 Z1827 107),(R (R Z5223 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2490 49),Z6450,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3505,Z7828,(R u65 Z237 65)⟩,⟨(R u22 Z1114 22),(R Z4756 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1996,(R (R Z5553 u23 23) u87 87),Z1996,Z1996⟩,⟨(R Z2651 u20 20),(R Z6885 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z390,Z3773,Z390,Z390⟩,⟨Z1372,(R (R Z4923 u23 23) u87 87),Z1372,Z1372⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5752 u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2840,Z6990,Z2840,Z2840⟩⟩,⟨⟨Z559,Z4076,Z559,Z559⟩,⟨Z1578,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1578,Z1578⟩,⟨(R u107 Z2275 107),Z6086,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2997 u126 126),Z7236,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,Z7567,(R u1 Z100 1)⟩,⟨(R (R Z957 u20 20) u23 23),Z4532,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1863,Z5278,Z1863,Z1863⟩,⟨(R u113 Z2516 113),(R Z6546 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3586,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1279,(R (R Z4817 u23 23) u87 87),Z1279,Z1279⟩,⟨Z2050,(R (R Z5571 u23 23) u87 87),Z2050,Z2050⟩,⟨Z2705,Z6906,Z2705,Z2705⟩⟩,⟨⟨Z406,Z3829,Z406,Z406⟩,⟨Z1423,(R Z4989 u126 126),Z1423,Z1423⟩,⟨Z2200,(R Z5809 u126 126),Z2200,Z2200⟩,⟨(R u128 Z2868 128),(R Z7056 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4145 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1611,(R Z5133 u78 78),Z1611,Z1611⟩,⟨(R u109 Z2314 109),Z6186,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3045 107),(R Z7307 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z159,Z3375,Z7608,Z159⟩,⟨(R u84 Z1031 84),Z4608,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1918 109),(R (R Z5518 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2532 49),Z6719,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z341,Z3654,Z341,Z341⟩,⟨Z1309,Z4858,Z1309,Z1309⟩,⟨Z2066,Z5598,Z2066,Z2066⟩,⟨(R u22 Z2749 22),(R Z6930 u16 16),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,⟨Z1507,Z5031,Z1507,Z1507⟩,⟨(R u107 Z2226 107),(R Z5864 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2898 49),Z7112,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z724,Z4216,Z724,Z724⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5156 u78 78),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u45 Z2332 45),(R Z6272 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,(R Z7336 u16 16),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3235 u64 64),(R Z7385 u16 16),(R u65 Z31 65)⟩,⟨Z810,(R (R Z4402 u23 23) u87 87),Z810,Z810⟩,⟨Z1778,(R Z5182 u78 78),Z1778,Z1778⟩,⟨Z2435,Z6404,Z2435,Z2435⟩⟩,⟨⟨Z189,Z3460,Z7675,Z189⟩,⟨(R u22 Z1102 22),(R Z4721 u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1984,(R (R Z5538 u23 23) u87 87),Z1984,Z1984⟩,⟨(R u113 Z2604 113),Z6823,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3756,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (R Z4907 u23 23) u78 78) u87 87),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2091,Z5708,Z2091,Z2091⟩,⟨Z2816,Z6969,Z2816,Z2816⟩⟩,⟨⟨(R u43 Z528 43),Z4000,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u30 Z1532 30),(R Z5070 u78 78),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u43 Z2247 43),Z6042,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2972,Z7190,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3308 128),(R Z7424 u92 92),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4472,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R (R Z5228 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2503 49),Z6466,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z258,Z3545,Z7837,Z258⟩,⟨Z1221,(R Z4763 u78 78),Z1221,Z1221⟩,⟨Z2020,(R (R (R Z5557 u23 23) u87 87) u126 126),Z2020,Z2020⟩,⟨(R u84 Z2664 84),Z6890,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z394,Z3799,Z394,Z394⟩,⟨Z1397,(R (R Z4966 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5780,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2846,Z7012,Z2846,Z2846⟩⟩,⟨⟨(R Z586 u16 16),Z4092,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1585,(R Z5115 u78 78),Z1585,Z1585⟩,⟨Z2294,(R Z6108 u16 16),Z2294,Z2294⟩,⟨(R u43 Z3009 43),Z7276,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3325,Z7572,(R u65 Z117 65)⟩,⟨(R u84 Z970 84),(R Z4548 u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1876,Z5304,Z1876,Z1876⟩,⟨(R u113 Z2520 113),Z6616,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z304,Z3609,Z304,Z304⟩,⟨Z1286,(R (R Z4823 u23 23) u87 87),Z1286,Z1286⟩,⟨Z2054,(R (R Z5576 u23 23) u87 87),Z2054,Z2054⟩,⟨(R u113 Z2714 113),(R Z6917 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3842,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1435 u20 20),Z5002,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2204,Z5819,Z2204,Z2204⟩,⟨(R u128 Z2874 128),(R Z7064 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z618,(R Z4160 u78 78),Z618,Z618⟩,⟨(R Z1622 u87 87),(R Z5138 u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2320 109),Z6226,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3061,(R Z7320 u16 16),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3399,Z7627,(R Z166 u20 20)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4628,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u109 Z1931 109),(R (R Z5522 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2552 113),Z6742,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3683,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1313 30),(R Z4874 u126 126),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2072,Z5622,Z2072,Z2072⟩,⟨Z2763,Z6940,Z2763,Z2763⟩⟩,⟨⟨Z488,Z3875,Z488,Z488⟩,⟨(R Z1514 u94 94),Z5042,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2230 107),(R Z5869 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),Z7156,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4248 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5161 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2336 45),(R Z6282 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 Z3115 45),(R Z7340 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31030 ok31030)
