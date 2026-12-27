import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s34233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 9002857881465015205936) (lf 57349)) (node (lf 8191210140627843104918) (lf 79168729874448) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 1144024264971190316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 882793497290637324) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325703) (lf 3309923) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121808009) (lf 954846689523826712) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947140) (lf 123157516910646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 103363622961166) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13892837519) (lf 112163272884252) (lf 13892837519) (lf 13892837519)) (node (lf 26941055115281) (lf 113254932578332) (lf 26941055115281) (lf 26941055115281)) (node (lf 1008921229322191048) (lf 139652204838996) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712114389) (lf 792727003643379754) (lf 16712114389) (lf 16712114389))) (node (node (lf 1237015) (lf 1597498) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 109961766567966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 1044957721713770556) (lf 15101272265) (lf 15101272265)) (node (lf 8120967233) (lf 9002857874867945439268) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1335443) (lf 3547567) (lf 8560226096787239862322) (lf 1335443)) (node (lf 1008911880453079192) (lf 9664151568) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512007) (lf 1008906378532012084) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 91268860657676) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350187) (lf 7822284261949826400280) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854109071898132676) (lf 13825065018) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 882793497827508244) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605750792) (lf 10940039198) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133602945163411) (lf 136347495383068) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 1004406080392364044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 13959954512) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159239) (lf 1008922875703066708) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244511) (lf 92362869473320) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 738678308946083848) (lf 1007643) (lf 1007643)) (node (lf 3293455) (lf 8707709970787567370278) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 134156257230956) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 139647641436176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135754527527676485861384) (lf 1008916274136809524) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 8560081960708442816524) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957888523) (lf 107212047613968) (lf 24740957888523) (lf 24740957888523)) (node (lf 59927477723173) (lf 9371954879332323426328) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858300615) (lf 123158187999296) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826438324303) (lf 6936768486617095995412) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 97317584773257) (lf 113262784528428) (lf 97317584773257) (lf 97317584773257)) (node (lf 11363464594523139899412) (lf 1117015860944044060) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 974871) (lf 1004396186398179364) (lf 974871) (lf 974871)) (node (lf 8523833403) (lf 93469494558756) (lf 8523833403) (lf 8523833403))) (node (node (lf 7969714099905612644488) (lf 17046986878) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325175) (lf 112161460944936) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 97865662087176) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 107763548586026) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 9003074085033454960744) (lf 11208351879)) (node (lf 26940786663461) (lf 9150296712871999160344) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 1144050653250650164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 8560136003903971360780) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1171471) (lf 1171471)) (node (lf 16040419495) (lf 918826688060915740) (lf 16040419495) (lf 16040419495)) (node (lf 44535523123217) (lf 9371900864724097204300) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 8707718968091217477652) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 139651063988276) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 954849988058710046) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002143725928598) (lf 14966669354) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 137454792966332) (lf 7010564478907416199204) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 10478164998020038606868) (lf 79168729743376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115624304800) (lf 139646432870444) (lf 106115624304800) (lf 106115624304800)) (node (lf 778271) (lf 6051198665889813790732) (lf 778271) (lf 778271)) (node (lf 3227943) (lf 7010564485504485965872) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 9003056039848619868208) (lf 1106053)) (node (lf 88521357598865) (lf 79168729939984) (lf 88521357598865) (lf 88521357598865)) (node (lf 125908377215173) (lf 13825065004) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 1098966279404814348) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111941) (lf 3178861) (lf 110512261111941) (lf 110512261111941)) (node (lf 792726454291169416) (lf 1143997876691959832) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939109294114897932) (lf 139650191573046) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020816129196200) (lf 7674692289463813898254) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 26939175854093) (lf 286748) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369121227708629008) (lf 136347495333916) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1008921229187940496) (lf 9372063005305799114848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023543) (lf 11812470832) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 918841539252813888) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026797) (lf 9150503881753393463326) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564270233) (lf 720652915320127496) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 6936741474914936373286) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3260741) (lf 127555966140476) (lf 872488965)) (node (lf 303139) (lf 109960827043856) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 105557411708980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 93467883945996) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3539321) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 9371846792941266337816) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1117009263874179130) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846250155) (lf 6493992585651732906004) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316511015053) (lf 107213658472488) (lf 97316511015053) (lf 97316511015053)) (node (lf 133052920774802) (lf 13422362652) (lf 133052920774802) (lf 133052920774802)) (node (lf 8117540287063797563540) (lf 1004406080526581774) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121131113) (lf 882808891795603516) (lf 8121131113) (lf 8121131113))) (node (node (lf 10330573011789929414664) (lf 1144030866671910996) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 1144006672784982056) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 10738532360) (lf 2056413) (lf 2056413)) (node (lf 3457297) (lf 6936768498711723900970) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 8560145037491505184828) (lf 13221666949)) (node (lf 125355399856260) (lf 83566373601304) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147913) (lf 1144026463994478644) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 6936777489418304241676) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 918841536031588368) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879669927) (lf 756691601501437980) (lf 11879669927) (lf 11879669927)) (node (lf 131405532717199) (lf 9150503904843137646664) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648386740300103758) (lf 103364025614356) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 6493974569610265067656) (lf 1597484) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11363716799950764670996) (lf 8264898036627138740254) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777863) (lf 1004400584444756004) (lf 1777863) (lf 1777863)) (node (lf 17114816755) (lf 8707628904894762926116) (lf 17114816755) (lf 17114816755))) (node (node (lf 972865490711117960) (lf 6198790635077291409424) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1581121) (lf 9150539916047970631720) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 127552476479496) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 134151828045866) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 9371702677753190219800) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214667) (lf 1116992771199549494) (lf 5302214667) (lf 5302214667)) (node (lf 9076870068535266164902) (lf 8707718963693170966540) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593089371192508422) (lf 107212987154460) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819161231) (lf 1144006672784883740) (lf 12819161231) (lf 12819161231)) (node (lf 53331750395921) (lf 139651667968076) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 792723705108496420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 1008913531129298998) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986125593821334) (lf 1144001175226843166) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901717) (lf 846773492539424816) (lf 8120901717) (lf 8120901717)) (node (lf 8523833407) (lf 104464611000356) (lf 8523833407) (lf 8523833407))) (node (node (lf 1302559) (lf 711647909451644944) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 1008906378532012076) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 6936642381429482881036) (lf 1826975) (lf 1826975)) (node (lf 3195179) (lf 107763951239216) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 114361155321906) (lf 1597573)) (node (lf 123705863954577) (lf 1116971880478572560) (lf 123705863954577) (lf 123705863954577)) (node (lf 7822338331541218279556) (lf 1144030862041055276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 90169349013516) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 3162479) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044931881915957384) (lf 9371765728147973521432) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886871693) (lf 1008916274136809530) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 738678309751390228) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398543) (lf 89620801224734) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879653521) (lf 1008906378532012060) (lf 11879653521) (lf 11879653521)) (node (lf 1745107) (lf 1004384090159480844) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 1062946279820984368) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893331) (lf 12886237248) (lf 10268893331) (lf 10268893331)) (node (lf 33539064438813) (lf 9371900839435329765406) (lf 33539064438813) (lf 33539064438813)) (node (lf 761939) (lf 7231754255613330292744) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 7674647266661679644710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 107764890763326) (lf 4630618117)) (node (lf 1351843) (lf 9150503874056812068880) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 475188) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 7674611223571009454092) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 9371864807339775852568) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806735) (lf 1144037459110920250) (lf 61028331806735) (lf 61028331806735)) (node (lf 1639370194860933196) (lf 7010501419716539875348) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 114909770817679) (lf 1144006675268616232) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325524299827) (lf 1117004865827602460) (lf 64325524299827) (lf 64325524299827)) (node (lf 778329) (lf 950363984912433172) (lf 778329) (lf 778329)) (node (lf 136905641238745) (lf 1071960076145508412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1261056275853246472) (lf 1117015865977405536) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 69823216672799) (lf 7527136365566029725736) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 8560027915313891016712) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 8707655929791062081578) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 8707746011679214305340) (lf 2617319431)) (node (lf 11342766215) (lf 1008889885857382424) (lf 11342766215) (lf 11342766215)) (node (lf 128106595131529) (lf 14227767348) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 104463000387596) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787531) (lf 1144021517400522768) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819243175) (lf 918821190502694940) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125297806) (lf 9371900862525073948744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 129752305074196) (lf 16040943823) (lf 16040943823))) (node (node (lf 7674638256168252850312) (lf 13086703668) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437260579116744491030) (lf 819741997224263710) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023635) (lf 1004406082002976804) (lf 2023635) (lf 2023635)) (node (lf 16846266557) (lf 7010555471708161441828) (lf 16846266557) (lf 16846266557))) (node (node (lf 1946378251) (lf 83572547584016) (lf 1946378251) (lf 1946378251)) (node (lf 4362575921) (lf 136350717116456) (lf 4362575921) (lf 4362575921)) (node (lf 15101305037) (lf 7674692286165279014920) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 8560136020396645777450) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 918817891967926296) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 9371846809433940754486) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757368004648) (lf 792721504877281294) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9731956871) (lf 13086588956) (lf 9731956871) (lf 9731956871)) (node (lf 855780697633505422) (lf 123151745122332) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858316945) (lf 9150593980134220103758) (lf 114912858316945) (lf 114912858316945)) (node (lf 64328208916533) (lf 855774099891798052) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 117108257235091) (lf 13087719478) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638710399019) (lf 100066161770526) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288921) (lf 14161526846) (lf 6510288921) (lf 6510288921)) (node (lf 140204310388927) (lf 130852890460196) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10551960982613777367054) (lf 9150296708473952649232) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 109955995090988) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 8707529812508821061644) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178801) (lf 130853695766576) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 7010609522600271380530) (lf 1597575)) (node (lf 123708011454617) (lf 8264961079325340647440) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 16643981356) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 8560027917512914272268) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793297612932) (lf 3482023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10994736873683535806474) (lf 1008889885857628184) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323533) (lf 13690830906) (lf 130306155323533) (lf 130306155323533)) (node (lf 7181262891) (lf 801728704534691860) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398537) (lf 878307491057238046) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 105557411708956) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1004399483322499084) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1062947379332612146) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671546515) (lf 954875282128011340) (lf 10671546515) (lf 10671546515)) (node (lf 33538661785629) (lf 136350046027806) (lf 33538661785629) (lf 33538661785629)) (node (lf 680011) (lf 720657313366704136) (lf 680011) (lf 680011)) (node (lf 3244301) (lf 134151559610406) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 134153572876356) (lf 9463472261)) (node (lf 1351717) (lf 123154966773776) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 918839882200645684) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 96766418878476) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350157) (lf 9150539907251877609496) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465414) (lf 109964048269376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726093) (lf 93468420816916) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697043081) (lf 13086703660) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661720085) (lf 14227767324) (lf 33538661720085) (lf 33538661720085)) (node (lf 680007) (lf 122607358967856) (lf 680007) (lf 680007)) (node (lf 1121531563521933528) (lf 91270471270436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520954912905) (lf 16644333688) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575583) (lf 105564391079976) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 93467615510536) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 7010564482205951082538) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3490133) (lf 8707908141265799938108) (lf 9597689991)) (node (lf 15503646887) (lf 711652307498156056) (lf 15503646887) (lf 15503646887)) (node (lf 8560262142083443769540) (lf 1117015860944044084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 134149814779916) (lf 16577798375) (lf 16577798375))) (node (node (lf 918813498284261508) (lf 878301993096364056) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583345) (lf 1144001175226662940) (lf 16040583345) (lf 16040583345)) (node (lf 44535523156041) (lf 139651399532616) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 7231970434992514236436) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 1335348) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 1116979577059901470) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 1004406082137194534) (lf 1826967) (lf 1826967)) (node (lf 15906611389) (lf 8781442902787499622436) (lf 15906611389) (lf 15906611389))) (node (node (lf 10671579275) (lf 756683904920027152) (lf 10671579275) (lf 10671579275)) (node (lf 106115691323553) (lf 116553870114860) (lf 106115691323553) (lf 106115691323553)) (node (lf 1810637) (lf 720654015100207116) (lf 1810637) (lf 1810637)) (node (lf 3309861) (lf 8707746001783609655338) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 1116976278525018136) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 8265096208204882935862) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 6936741461720796839950) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13892722831) (lf 10939219996) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176731336846) (lf 100059182432284) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709085556937) (lf 123159530176596) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712114419) (lf 792724804620124198) (lf 16712114419) (lf 16712114419))) (node (node (lf 116558434312338) (lf 123158389325882) (lf 116558434312338) (lf 116558434312338)) (node (lf 67624193450027) (lf 10603675678) (lf 67624193450027) (lf 67624193450027)) (node (lf 15101272277) (lf 15973638254) (lf 15101272277) (lf 15101272277)) (node (lf 1148553160883421374) (lf 7674692301558441803812) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88521357582479) (lf 9150341744470226436112) (lf 88521357582479) (lf 88521357582479)) (node (lf 46734412128261) (lf 139646432919596) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976446263456) (lf 792721504743063564) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162419) (lf 7674692308155511570480) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 8707718983484380266544) (lf 90117)) (node (lf 8191210140627843104910) (lf 900799095143497744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 954875276826345516) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 936836692819181580) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370119) (lf 3211625) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289445) (lf 1008889885857579032) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344237589254090412032012) (lf 9150593966940080570422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129425608) (lf 134149948997646) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7600770206283894702214) (lf 116559171977244) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416605713) (lf 116553870114844) (lf 35737416605713) (lf 35737416605713)) (node (lf 941365585509941392) (lf 9372062998708729348180) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905641205973) (lf 11409817642) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1677910035) (lf 136350381572154) (lf 1677910035) (lf 1677910035)) (node (lf 94905178115550791936065562) (lf 9150485867354883948574) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711950553) (lf 1062972120223285308) (lf 16711950553) (lf 16711950553)) (node (lf 211114689232960) (lf 8707718976887310499876) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 1597587) (lf 3178821) (lf 104466221613116) (lf 1597587)) (node (lf 1008911880453079184) (lf 1116971880478621712) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503843527) (lf 12214255668) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 6936723446222775697420) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3408249) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 105563317338136) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 1117005965339246650) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846282987) (lf 1044923084413141012) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389090457605734408) (lf 13087522846) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 100067571941522) (lf 954868679756480540) (lf 100067571941522) (lf 100067571941522)) (node (lf 102762974708232082422267924) (lf 1004407179904008204) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781943) (lf 15570567272) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 1008922877850550356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956091) (lf 1008898681950601256) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 747685508200841224) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375377) (lf 8781496947082539794470) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 134156391448686) (lf 11074117765)) (node (lf 92370051022980) (lf 9372062961325334003728) (lf 92370051022980) (lf 92370051022980)) (node (lf 128106595147973) (lf 13422362676) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 8707655913298387664908) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944059559941) (lf 878288798419763216) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403915789) (lf 136349643374616) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967751) (lf 136352327729216) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438291535) (lf 7010555462912068419604) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114909770817673) (lf 116559171977260) (lf 114909770817673) (lf 114909770817673)) (node (lf 11363716799950764785700) (lf 1144037459110920220) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038938879508502) (lf 950356289404665892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2089211) (lf 6936741473815424745508) (lf 2089211) (lf 2089211))) (node (node (lf 972865490711134356) (lf 17046683715) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 140200551833759) (lf 113260972589096) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321749) (lf 103363220307976) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 127554758180906) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 9371657641756916432920) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 954863182198292534) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 8707709956493916209164) (lf 16040911015) (lf 16040911015))) (node (node (lf 43431850270731) (lf 10939990040) (lf 43431850270731) (lf 43431850270731)) (node (lf 12819193999) (lf 1008898681950502940) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412305) (lf 123158993305676) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 8560226080294565445652) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 100066497347638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 1008893184392462366) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777753) (lf 1004406082405629994) (lf 1777753) (lf 1777753)) (node (lf 134156258083004) (lf 7674647265562168016932) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10478164998020038606860) (lf 864770297587531792) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 869299194305052832) (lf 900819985864507436) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1843423) (lf 6272559594774731063308) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 8707664940288851722288) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 9003074054247129382960) (lf 1138821)) (node (lf 106113677910169) (lf 900799095143563280) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111478853765) (lf 1144027563506122796) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 6272631652368769122316) (lf 1876131) (lf 1876131))) (node (node (lf 92919001391241) (lf 3195245) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044931881915957412) (lf 819738698957897752) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130306155323595) (lf 9372062982216054931510) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117020815994978472) (lf 8560136005003482988558) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 44531361898509) (lf 1335324) (lf 44531361898509) (lf 44531361898509)) (node (lf 1369129474381381648) (lf 139646432870428) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 696403) (lf 139654620758136) (lf 696403) (lf 696403)) (node (lf 8523817079) (lf 846773497706807344) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080563219) (lf 954870336271843392) (lf 2080563219) (lf 2080563219)) (node (lf 35738222026781) (lf 113260301500446) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711884953) (lf 6051162634893771505672) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 96768163708966) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 129754989428796) (lf 2483101701)) (node (lf 319523) (lf 9150485859658302554128) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 109955995090996) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 6936741460621285212172) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964965) (lf 8265060162915189489688) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 1144030862041055290) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 6567779561946705330196) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059469) (lf 1008898686447255592) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089971177395601554) (lf 1117002666804314140) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002018649834406036) (lf 116009215361044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121032793) (lf 936852087324147772) (lf 8121032793) (lf 8121032793))) (node (node (lf 1261056275853262868) (lf 15033720928) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638576148511) (lf 100066832859176) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 846764700003172360) (lf 1810587) (lf 1810587)) (node (lf 3522833) (lf 7010555475006696325162) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3440975) (lf 8707718990081450033212) (lf 13221798021)) (node (lf 1368103) (lf 83566776254488) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 13825065012) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 7010564465713276665868) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 1008913528579162128) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243179) (lf 86864908501020) (lf 12819243179) (lf 12819243179)) (node (lf 131405532684431) (lf 113263120072776) (lf 131405532684431) (lf 131405532684431)) (node (lf 1648386740300070990) (lf 104463537258516) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 7674566190327676371080) (lf 139648916504620) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499191) (lf 92369580261406) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 14161313828) (lf 2023641) (lf 2023641)) (node (lf 17114816747) (lf 6567833613938326896676) (lf 17114816747) (lf 17114816747))) (node (node (lf 1269787) (lf 684626311150501904) (lf 1269787) (lf 1269787)) (node (lf 35738356260913) (lf 9371900844932887904296) (lf 35738356260913) (lf 35738356260913)) (node (lf 6241820701) (lf 134149546344456) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 7010609518202224869418) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13745036271623) (lf 3490139) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112241161) (lf 83566373732376) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 1144014369366425654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 9002866868873060663308) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 92369915805724) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040583335) (lf 3490021404) (lf 16040583335) (lf 16040583335)) (node (lf 53331750363153) (lf 9372062994310682837068) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 801730904363253796) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 12214255651) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220062870) (lf 7379517371482252951582) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385241) (lf 950362887279837232) (lf 5973385241) (lf 5973385241)) (node (lf 8523800639) (lf 114360215797796) (lf 8523800639) (lf 8523800639))) (node (node (lf 10551960965571011592206) (lf 6715326490739862650896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 614467) (lf 12214255660) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 7010429357724455305228) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 114361021104176) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 129754318340146) (lf 1138823)) (node (lf 123708011454623) (lf 1143993478645448720) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 15033172012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 6936714439023520940044) (lf 1892515) (lf 1892515))) (node (node (lf 6198790635083801870468) (lf 3244399) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044931881915941000) (lf 900803493190123544) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306155323589) (lf 13422362682) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255299691) (lf 747685509006147604) (lf 8255299691) (lf 8255299691))) (node (node (lf 26939175837705) (lf 107212987269150) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460881) (lf 12214255644) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 950349690724188172) (lf 1728707) (lf 1728707)) (node (lf 16712130803) (lf 1098975076840013872) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671562903) (lf 12885450816) (lf 10671562903) (lf 10671562903)) (node (lf 35738221977645) (lf 123155906297886) (lf 35738221977645) (lf 35738221977645)) (node (lf 761931) (lf 8707493781512778776584) (lf 761931) (lf 761931)) (node (lf 3457287) (lf 103365233573926) (lf 3457287) (lf 3457287)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 127556100358206) (lf 2483200005)) (node (lf 1368227) (lf 9371864802941729341456) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 136347495383092) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 8707628891700623392780) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350181) (lf 113259898847256) (lf 33538393350181) (lf 33538393350181)) (node (lf 61028197556295) (lf 16643981370) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639370194860933164) (lf 91269397528596) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114910844559503) (lf 10939170860) (lf 114910844559503) (lf 114910844559503)) (node (lf 29140480991253) (lf 1144026463994478620) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 116009483894820) (lf 729159) (lf 729159)) (node (lf 1121531563521933528) (lf 1098981673909780540) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520954929301) (lf 1144037461594194016) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953575607) (lf 7600923341861002149928) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 8707601867903835865096) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 9002803834970951778346) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 8560226102284798001212) (lf 2617368583)) (node (lf 15503532199) (lf 10200776728) (lf 15503532199) (lf 15503532199)) (node (lf 128107668971721) (lf 1117009263874179124) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 107761535320076) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 107212584484888) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879637135) (lf 1008893184392282140) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125265038) (lf 123158724870216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 130851816718356) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7674638256168252833928) (lf 107215269134388) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 86865311268894) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 1004410480049553444) (lf 1728663) (lf 1728663)) (node (lf 16443613405) (lf 7674638258362913259556) (lf 16443613405) (lf 16443613405))) (node (node (lf 3959660571) (lf 9150269686876188377104) (lf 3959660571) (lf 3959660571)) (node (lf 1441187619047702576) (lf 139649252048936) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843421) (lf 8560136001704948105224) (lf 1843421) (lf 1843421)) (node (lf 3178789) (lf 8707709972986590625834) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128457) (lf 954846689523761176) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 112162400469046) (lf 15772278987) (lf 15772278987)) (node (lf 13282128667113555558440) (lf 846764700405825550) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113809185431687) (lf 13086654492) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071961176731369638) (lf 360476) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085573321) (lf 136353267253326) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724918087124272316468) (lf 882795697656070180) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 117108257235077) (lf 1144014371850010678) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064487979) (lf 9150404802561591132190) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901705) (lf 14966833214) (lf 8120901705) (lf 8120901705)) (node (lf 1148555360443678942) (lf 134151425392676) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 86441664369572064459407374) (lf 9371657637358869921808) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 123151745237036) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 738678309214519308) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211569) (lf 134152230699056) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 7674692309255023198258) (lf 1204363)) (node (lf 123708011454609) (lf 100065222246416) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302198343) (lf 17046683692) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 8707601870102859120652) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399558) (lf 3178869) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15771984011) (lf 10201022488) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629957) (lf 1117004865827602490) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 10738630676) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035244958226898321416) (lf 918841536971112478) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 32439284441139) (lf 116553870163996) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 14161117196) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 12617777212) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159251) (lf 954875284275494988) (lf 12282159251) (lf 12282159251)) (node (lf 1573053) (lf 139648580960286) (lf 1573053) (lf 1573053)) (node (lf 679963) (lf 6051198663690790535176) (lf 679963) (lf 679963)) (node (lf 3326221) (lf 7231970444888118886438) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 134154378182736) (lf 10000343173)) (node (lf 29140078370853) (lf 9150593946049359642640) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485877828) (lf 954868679756480564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 6936768482219049484300) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 59927477755949) (lf 9371900836136794882072) (lf 59927477755949) (lf 59927477755949)) (node (lf 100948774286038799349235726) (lf 112163071557696) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676941) (lf 6936741465019331723284) (lf 15906676941) (lf 15906676941))) (node (node (lf 97317584773261) (lf 112161125400620) (lf 97317584773261) (lf 97317584773261)) (node (lf 64325524299813) (lf 1117009263874179100) (lf 64325524299813) (lf 64325524299813)) (node (lf 679959) (lf 116012436684880) (lf 679959) (lf 679959)) (node (lf 136905708339416) (lf 6936723459416915230756) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 119307280490633) (lf 16643981379) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114341567) (lf 109962437656616) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 6936741458422261956616) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 8707664936990316838954) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3539285) (lf 8781695117560772362300) (lf 10134560903)) (node (lf 127005875298439) (lf 711652307900809240) (lf 127005875298439) (lf 127005875298439)) (node (lf 7969930299079227113608) (lf 1144037459110920244) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 7010609501709550452748) (lf 15638257863) (lf 15638257863))) (node (node (lf 112159850864778) (lf 107212584730648) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040468623) (lf 92362466721820) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412365) (lf 9372062992111659581512) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983758) (lf 8560136008302017871892) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403094675) (lf 1597492) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 1144001175226777630) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023623) (lf 1004399485335765034) (lf 2023623) (lf 2023623)) (node (lf 137455329968348) (lf 9002803831672416895012) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 86871821664394) (lf 79167790219280) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115557105825) (lf 123151745187884) (lf 106115557105825) (lf 106115557105825)) (node (lf 794719) (lf 6051171644292049518604) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 9003056036550084984874) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 1143997876691894296) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 116560447045686) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 96766553096206) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671480971) (lf 13086703644) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176328683662) (lf 3892740124) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912724066449) (lf 9150593983432754987092) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641320661) (lf 11141382182) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954846693886673028) (lf 475171) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94902964506261946789871642) (lf 1116979577060016158) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368585) (lf 15973736558) (lf 14564368585) (lf 14564368585)) (node (lf 8523817057) (lf 8560136017098110894116) (lf 8523817057) (lf 8523817057))) (node (node (lf 105014166282383) (lf 9371702673355143708688) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115943860034904130) (lf 12885426220) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 10738565132) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 8560136023695180660784) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 9002866888664269963312) (lf 90119)) (node (lf 8191210140627843072142) (lf 9664036880) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 13690830892) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 1062937482385784844) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432581) (lf 3309929) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447385737) (lf 10200973336) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827885064449117683724) (lf 9371954895824997842998) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1117020816129425576) (lf 7010609502809062080526) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1187857) (lf 116561319460892) (lf 1187857) (lf 1187857)) (node (lf 35737416572945) (lf 123151745187868) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008921229322190992) (lf 136354475212896) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443547861) (lf 846770199171924010) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080579607) (lf 136352529055802) (lf 2080579607) (lf 2080579607)) (node (lf 1548349) (lf 7822338308443889827870) (lf 1548349) (lf 1548349)) (node (lf 15101272217) (lf 1071979319478042684) (lf 15101272217) (lf 15101272217)) (node (lf 3162371) (lf 9003074047650059616292) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 107764756545596) (lf 7158066364012550996100)) (node (lf 8265006124671624741008) (lf 1143993478645497872) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893165191) (lf 1116992771199516724) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 6494019602851450667020) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033271307) (lf 3424633) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416811) (lf 109961363914776) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 1008922871206674490) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 1062937482922655764) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724190736521) (lf 1144021518340046878) (lf 79724190736521) (lf 79724190736521)) (node (lf 133053122240674) (lf 12885426204) (lf 133053122240674) (lf 133053122240674)) (node (lf 134704470204565) (lf 1062972117002059788) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372063017957968363702) (lf 15839002732) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1253401) (lf 14228414548) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 11274715176) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 792721504474628104) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 6567833617236861780010) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 7231979464182001549372) (lf 13221601413)) (node (lf 125355601207458) (lf 711652306021744664) (lf 125355601207458) (lf 125355601207458)) (node (lf 128107132035271) (lf 13690830900) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 9002803818478277361676) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 107212047810576) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723149) (lf 139648178307096) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912858267791) (lf 139650862661696) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740300103782) (lf 8707655917696434176020) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 114910844559497) (lf 116561319460908) (lf 114910844559497) (lf 114910844559497)) (node (lf 11363716799950764785684) (lf 16643981340) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1777875) (lf 1004399484933111844) (lf 1777875) (lf 1777875)) (node (lf 2056435) (lf 7010528450110397169700) (lf 2056435) (lf 2056435))) (node (node (lf 972861642219094152) (lf 17047249022) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325151) (lf 8265096200508301541416) (lf 17114325151) (lf 17114325151)) (node (lf 6510321741) (lf 104462731952136) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 129753781469226) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241189) (lf 7822176175558769311768) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 1008906378532044854) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 8781496932788888633356) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 13087473688) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583339) (lf 11274616860) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395977) (lf 9371954907919625748556) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 747687708834709540) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 878307492667850806) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 10603626526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288981) (lf 14161412144) (lf 6510288981) (lf 6510288981)) (node (lf 2089087) (lf 8707664933691781955620) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663780156267462668) (lf 9663905808) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115624206496) (lf 918834384642424876) (lf 106115624206496) (lf 106115624206496)) (node (lf 1827023) (lf 6493920523659648335884) (lf 1827023) (lf 1827023)) (node (lf 3326247) (lf 103365904662576) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 103366038880306) (lf 1204357)) (node (lf 123705863954585) (lf 1008885487811067920) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377247941) (lf 1008922871206674476) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 6493992581253686394892) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 3244397) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560081976655523119240) (lf 7822239225953552613400) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724082829) (lf 12885426234) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 8707709957593427836942) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854089) (lf 1597468) (lf 26939175854089) (lf 26939175854089)) (node (lf 11215908654132547092496) (lf 918834384642424860) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 942163) (lf 1004392885984198664) (lf 942163) (lf 942163)) (node (lf 8121147447) (lf 855780696961564720) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080563207) (lf 1008913531800387648) (lf 2080563207) (lf 2080563207)) (node (lf 33539064504365) (lf 8265096195010743402526) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150593986187708924056) (lf 76974940848136) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3326211) (lf 6936768496512700645414) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 130854501072956) (lf 4630585349)) (node (lf 352291) (lf 8265060158517142978576) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 116553870164020) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 7010528436916257636364) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898317) (lf 112160387203096) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523139655) (lf 15033172026) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023324234301610) (lf 90169885884436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 88520417992841) (lf 11275624488) (lf 88520417992841) (lf 88520417992841)) (node (lf 33538661834789) (lf 954875276826345500) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 87970863112212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466164312) (lf 1044938478381236284) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573011789929414664) (lf 15033983072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 9371765736944066543656) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827019) (lf 90169080578056) (lf 1827019) (lf 1827019)) (node (lf 3391763) (lf 7231916403891613597738) (lf 3391763) (lf 3391763)))) (node (node (node (lf 7231862348606289805445) (lf 3457359) (lf 7674728343549600366652) (lf 7231862348606289805445)) (node (lf 10847144904496058220550) (lf 864774695634042904) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 1117005965339246644) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 8707664920497642422284) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 10939924496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879669903) (lf 819741997224149020) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092566125297862) (lf 9150512912042392404040) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 114359142055956) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638247921714299016) (lf 139651063988268) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638307680295) (lf 9371702681051725103134) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 14966620196) (lf 1777815) (lf 1777815)) (node (lf 16846332141) (lf 96768029491236) (lf 16846332141) (lf 16846332141))) (node (node (lf 2080612379) (lf 684626311687372816) (lf 2080612379) (lf 2080612379)) (node (lf 4362592317) (lf 123156577386536) (lf 4362592317) (lf 4362592317)) (node (lf 6241755165) (lf 7010609499510527197192) (lf 6241755165) (lf 6241755165)) (node (lf 3473695) (lf 7231970447087142141994) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133315338247) (lf 3539291) (lf 40133315338247) (lf 40133315338247)) (node (lf 26940786647049) (lf 83566776385560) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 105565330604086) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738633) (lf 9003074034455920082956) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731956875) (lf 107213658325020) (lf 9731956875) (lf 9731956875)) (node (lf 16040386703) (lf 100059182366748) (lf 16040386703) (lf 16040386703)) (node (lf 114912858317001) (lf 116562057658446) (lf 114912858317001) (lf 114912858317001)) (node (lf 64329148440629) (lf 11007164452) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 29139004465157) (lf 12215148598) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 7822239229252087496734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1004406082808283184) (lf 6510288969) (lf 6510288969)) (node (lf 8523735103) (lf 127554355527716) (lf 8523735103) (lf 8523735103))) (node (node (lf 10551960982613777399830) (lf 711647909854298128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 1116992771199516716) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 7231790286609372577804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326251) (lf 127555160834096) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 130853829984306) (lf 1204359)) (node (lf 106113677861009) (lf 819734300911386640) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670170696942895236) (lf 1117015860944044076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 7010501415318493364236) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 918817891968040984) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1117002666804314170) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960523) (lf 765699907515662356) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361882121) (lf 819744752982736926) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751733905) (lf 1116992771199516700) (lf 106114751733905) (lf 106114751733905)) (node (lf 1990867) (lf 1004392886252634124) (lf 1990867) (lf 1990867)) (node (lf 17114800375) (lf 11946688562) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268893319) (lf 13087801408) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977629) (lf 9150593953745941037086) (lf 35738221977629) (lf 35738221977629)) (node (lf 1007709) (lf 720654014831771656) (lf 1007709) (lf 1007709)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 129755123646526) (lf 4630683653)) (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 139646432919604) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 9002776796880513089548) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 8265096191712208519192) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197556239) (lf 17046683706) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429720636300764741676) (lf 7010510426915794632724) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88520417976457) (lf 13086654508) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412517) (lf 13825064988) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 122606553661476) (lf 974937) (lf 974937)) (node (lf 136905708437736) (lf 1062953976402378814) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 84122774184073) (lf 1144037463741677664) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372703) (lf 7822284270745919422504) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056403) (lf 91268592222216) (lf 2056403) (lf 2056403)) (node (lf 3473689) (lf 97867943788586) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 8707800054874742849596) (lf 4765048839)) (node (lf 100616656707719) (lf 1116976278524887064) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035209) (lf 1144030862041055284) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 114358605185036) (lf 6912794663) (lf 6912794663))) (node (node (lf 79174300680324) (lf 878288798956634136) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040468647) (lf 10603446300) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092016033906830) (lf 9150593976835685220424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 134150351650836) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 116561319460916) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 918821190502809630) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827015) (lf 1062965521542905892) (lf 1827015) (lf 1827015)) (node (lf 16443613373) (lf 8560081973902582349860) (lf 16443613373) (lf 16443613373))) (node (node (lf 3959676955) (lf 9371630615761105649680) (lf 3959676955) (lf 3959676955)) (node (lf 106115691421873) (lf 9372062974519473537064) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832804045) (lf 8707709954294892953608) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 8781496949281563050026) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824421) (lf 1008889885857513496) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893197963) (lf 9371864823832450269238) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 6936714440123032567822) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671497359) (lf 100066497314844) (lf 10671497359) (lf 10671497359)) (node (lf 1071953479747289230) (lf 136347495268380) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858284177) (lf 139651802185806) (lf 114912858284177) (lf 114912858284177)) (node (lf 13724904574675183108148) (lf 1062939682751217700) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83572884127876) (lf 1144021519950659638) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576115755) (lf 954849988058759198) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 15571083368) (lf 5973286937) (lf 5973286937)) (node (lf 1148555360443547838) (lf 7010609514903689986084) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88521357615247) (lf 7822176171160722800656) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734412161093) (lf 475180) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764448) (lf 747685508469276684) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244337) (lf 7010609521500759752752) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 8707709977384637136946) (lf 1335435)) (node (lf 864779649745617040) (lf 9371765723749927010320) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13893181639) (lf 100059450884148) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 8781388846397831544844) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399556) (lf 3277173) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128654337392778) (lf 1116976278525132824) (lf 128654337392778) (lf 128654337392778)) (node (lf 130305886822541) (lf 954876376337989690) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 846764700808478740) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389073414974177288) (lf 954870333990141982) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 30240126951443) (lf 123151745237020) (lf 30240126951443) (lf 30240126951443)) (node (lf 102762974726248130400632900) (lf 14966423564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 12751994942) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546503) (lf 13691805772) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 9372062969021915398174) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 6936642379230459625480) (lf 1007691) (lf 1007691)) (node (lf 3162383) (lf 7674692302657953431590) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 130857453863016) (lf 11074084997)) (node (lf 29140078338053) (lf 9371954874934276915216) (lf 29140078338053) (lf 29140078338053)) (node (lf 99135164195684672269221896) (lf 1008911876090232884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 7010555458514021908492) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3178881) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 123155503644696) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 113262583201856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833233612) (lf 8707628896098669903892) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 114909770817677) (lf 112163272884268) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325524299797) (lf 1144030862041055260) (lf 64325524299797) (lf 64325524299797)) (node (lf 974919) (lf 122609506451536) (lf 974919) (lf 974919)) (node (lf 136905574121688) (lf 6494019616045590200356) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 119307817394313) (lf 16644595832) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200686117023) (lf 9150485872852442087464) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056347) (lf 96766150443016) (lf 2056347) (lf 2056347)) (node (lf 3391773) (lf 103365502009386) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 8781713131959281877052) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 7822131139562495524888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560226109437932765320) (lf 16643981364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 7231970430594467725324) (lf 15638257831) (lf 15638257831))) (node (node (lf 112159649513604) (lf 918841536568459288) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819194023) (lf 92362869375004) (lf 12819194023) (lf 12819194023)) (node (lf 44535523155985) (lf 113263388508236) (lf 44535523155985) (lf 44535523155985)) (node (lf 8255348851) (lf 8707709960891962720276) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013707411) (lf 136350381572148) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322675) (lf 819741997224329246) (lf 135802505322675) (lf 135802505322675)) (node (lf 1630359) (lf 1004400584847409194) (lf 1630359) (lf 1630359)) (node (lf 137455329968316) (lf 97867541135396) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 10478020865789331144716) (lf 79168327090192) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 869299194305052832) (lf 426028) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 778319) (lf 6936615359831718608908) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 9003074050948594499626) (lf 3162407) (lf 3162407)))) (node (node (node (lf 84122371432583) (lf 3162467) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289447) (lf 83566776451096) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162573) (lf 9150539923744552026166) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899561) (lf 6936768483318561112078) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13892706443) (lf 107215269134364) (lf 13892706443) (lf 13892706443)) (node (lf 1450033) (lf 105557411659804) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 9371954912317672259668) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662549) (lf 846768000148668454) (lf 16443662549) (lf 16443662549))) (node (node (lf 116558232961156) (lf 1335354) (lf 116558232961156) (lf 116558232961156)) (node (lf 94905178124558541550665770) (lf 1144001175226892318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885013) (lf 1004417078730031164) (lf 16711885013) (lf 16711885013)) (node (lf 8523817025) (lf 8707709969688055742500) (lf 8523817025) (lf 8523817025))) (node (node (lf 105014031999119) (lf 79168327221264) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681079912863791333380) (lf 1008916274136809516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 846764700271607820) (lf 876647) (lf 876647)) (node (lf 3424565) (lf 8707709976285125509168) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 8707746005082144538672) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 1143993478645383184) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 1144026463994478636) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 1071944681640542220) (lf 1990885) (lf 1990885))) (node (node (lf 92919001325701) (lf 3342697) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289417) (lf 1116976278525083672) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947084) (lf 136351656640566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 7231970431693979353102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9346855575561) (lf 123158389325852) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369129474381414440) (lf 426012) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1008921229322158224) (lf 139653010145376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1117027414004498644) (lf 1062942981286101034) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1677910023) (lf 900827140743299136) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026805) (lf 112160789856286) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711885001) (lf 5460866824533992112136) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 93469628776486) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3227973) (lf 114361826410556) (lf 1089541)) (node (lf 1008911880453030032) (lf 105562780467216) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503777927) (lf 1144014369366392884) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 6567806579146423091212) (lf 7852597349) (lf 7852597349))) (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (node (lf 33538124898341) (lf 9150485864056349065240) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854107422429315212) (lf 14227767354) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 1071944682177413140) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417992845) (lf 92369915953192) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089971177395601554) (lf 918844280247222300) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002018649834406084) (lf 122606285078542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 16375873652) (lf 2039929) (lf 2039929))) (node (node (lf 1261021641035644936) (lf 14228676692) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956087) (lf 1116985074618105896) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 801728703729385480) (lf 1810635) (lf 1810635)) (node (lf 3440913) (lf 96768432144426) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 7674701321951836094524) (lf 11074183301)) (node (lf 1026913085091496068) (lf 83565836730392) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912455614601) (lf 1117004865827602484) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 97865930522636) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 878307490117713936) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307602444) (lf 9372062965723380514840) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967695) (lf 112163608428616) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648378493627318350) (lf 97866467393556) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 114910844690577) (lf 1335340) (lf 114910844690577) (lf 114910844690577)) (node (lf 93091568025196665124454420) (lf 17046683676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827033) (lf 950357388916310052) (lf 1827033) (lf 1827033)) (node (lf 2056427) (lf 7674611236765148987428) (lf 2056427) (lf 2056427))) (node (node (lf 972865490711134344) (lf 684626310076760080) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1144019871287656606) (lf 116559507521576) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6510321693) (lf 114358336749576) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 130853293113386) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 92369177608216) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 12214288438) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 9002857861673805905932) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961376916589078724614) (lf 1144021517937393688) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040419471) (lf 1116985074618007580) (lf 16040419471) (lf 16040419471)) (node (lf 44535388905489) (lf 136353133035596) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315699) (lf 765702107344224292) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004497941) (lf 1008906383028650038) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161174) (lf 1116979577059967006) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385289) (lf 14966718512) (lf 5973385289) (lf 5973385289)) (node (lf 8523833455) (lf 103365099356196) (lf 8523833455) (lf 8523833455))) (node (node (lf 10478164998020038557708) (lf 1116971880478375952) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 106115489988768) (lf 927841584031383596) (lf 106115489988768) (lf 106115489988768)) (node (lf 2089183) (lf 81373255860236) (lf 2089183) (lf 2089183)) (node (lf 3162411) (lf 104465416306736) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 104465550524466) (lf 1335429)) (node (lf 106113677910161) (lf 9664102416) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172896167502018) (lf 14227767340) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 6567779557548658819084) (lf 1990887) (lf 1990887))) (node (node (lf 110512261177481) (lf 3342701) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 100065759117336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871749) (lf 954873077803057210) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 8781496933888400261134) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 139651063988252) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460905) (lf 954863182198259740) (lf 12953460905) (lf 12953460905)) (node (lf 679955) (lf 14966390792) (lf 679955) (lf 679955)) (node (lf 8523800679) (lf 882802294725836848) (lf 8523800679) (lf 8523800679))) (node (node (lf 3691241495) (lf 12885426211) (lf 3691241495) (lf 3691241495)) (node (lf 33539064504349) (lf 116558836432926) (lf 33539064504349) (lf 33539064504349)) (node (lf 778333) (lf 6936606350433440595976) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 97867675353126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3375433) (lf 134153036005436) (lf 2483134469)) (node (lf 417827) (lf 112159850332176) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 123151745237044) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 7231889365801174908940) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723179) (lf 9150503878454858579992) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028331806795) (lf 1117015860944044090) (lf 61028331806795) (lf 61028331806795)) (node (lf 1941613) (lf 6936714443421567451156) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015049) (lf 13087604776) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538661834773) (lf 13690830876) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 122606285127700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554793) (lf 1062952876890751036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1261056275853262856) (lf 1117015863829921888) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823216705567) (lf 11274764328) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 6936714436824497684488) (lf 2056415) (lf 2056415)) (node (lf 3375385) (lf 7674638261661448142890) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 8560172059089269456956) (lf 1006706695)) (node (lf 12282306727) (lf 918817891967795224) (lf 12282306727) (lf 12282306727)) (node (lf 128107668906181) (lf 1008922871206674484) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 103363488743436) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017453136398098436) (lf 13087408144) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040468651) (lf 86865311154204) (lf 16040468651) (lf 16040468651)) (node (lf 8191291231262545068174) (lf 116561655005256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718443) (lf 127553281785876) (lf 17114718443) (lf 17114718443))) (node (node (lf 7674638256168252850316) (lf 10939220020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307680279) (lf 86864908615710) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728711) (lf 950362886474530852) (lf 1728711) (lf 1728711)) (node (lf 16846332093) (lf 6936768495413189017636) (lf 16846332093) (lf 16846332093))) (node (node (lf 1946378259) (lf 684626312090026000) (lf 1946378259) (lf 1946378259)) (node (lf 4362592305) (lf 9371954888128416448552) (lf 4362592305) (lf 4362592305)) (node (lf 15101305045) (lf 7231970428395444469768) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 7674692304856976687146) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128485) (lf 900803493190008856) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 109963377180726) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 738678309348737038) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87420906365063) (lf 10939105308) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040583311) (lf 3892674588) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573325) (lf 123159127523406) (lf 123709085573325) (lf 123709085573325)) (node (lf 66528305913909) (lf 846766900637040676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801187861) (lf 12214362166) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638710399027) (lf 8264961087021922041886) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120967257) (lf 1062972119417978928) (lf 8120967257) (lf 8120967257)) (node (lf 115457101795695841518534718) (lf 129753378816036) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399822) (lf 86871082516496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 1144014369366392876) (lf 1630403) (lf 1630403)) (node (lf 123709890896033) (lf 7674512144379207122956) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 129754184122416) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 134152364916786) (lf 1335431)) (node (lf 123705863905425) (lf 7527091316375616405520) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172895966150788) (lf 1144037459110920236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 7674584201973245181964) (lf 1925315) (lf 1925315))) (node (node (lf 7379454313395251101828) (lf 3342703) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 954846689523875864) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301325) (lf 1144024264971190330) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960491) (lf 792721505279934484) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398541) (lf 89620801339422) (lf 44533509398541) (lf 44533509398541)) (node (lf 105564995911824) (lf 1144014369366392860) (lf 105564995911824) (lf 105564995911824)) (node (lf 1728659) (lf 1004396184787566604) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 855781796473192498) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 13423370312) (lf 12282175639) (lf 12282175639)) (node (lf 35738221912093) (lf 9371954882630858309662) (lf 35738221912093) (lf 35738221912093)) (node (lf 761883) (lf 6936615357632695353352) (lf 761883) (lf 761883)) (node (lf 3293449) (lf 129753513033766) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3539273) (lf 134153170223166) (lf 4630814725)) (node (lf 1466531) (lf 116557896908816) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 900825483422728244) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 6567833600744187363340) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 116558433779736) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 1144050653250650170) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429720636300764741676) (lf 6494019607249497178132) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97316510998665) (lf 10939220012) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412501) (lf 1008922871206674460) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 122606956314666) (lf 729111) (lf 729111)) (node (lf 136905708437720) (lf 1098982773421408318) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88520954929289) (lf 16643981347) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200686117047) (lf 8265006128515753967656) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728667) (lf 6936723444023752441864) (lf 1728667) (lf 1728667)) (node (lf 3490073) (lf 6936777505910978658346) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79187223900077411688054791) (lf 3473749) (lf 8781587031169715273788) (lf 79187223900077411688054791)) (node (lf 127005875314855) (lf 1143997876691763224) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906121) (lf 15033172020) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 129751768203276) (lf 16040927463) (lf 16040927463))) (node (node (lf 918813498284261508) (lf 107212584681496) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819243151) (lf 1116979577059786780) (lf 12819243151) (lf 12819243151)) (node (lf 1712209) (lf 136352864600136) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 7010609506107596963860) (lf 16040911055) (lf 16040911055))) (node (node (lf 82814444134824463330082835) (lf 123158389325876) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11437512784544503480342) (lf 10603560990) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023647) (lf 1062972118612672548) (lf 2023647) (lf 2023647)) (node (lf 16443482301) (lf 8707655926492527198244) (lf 16443482301) (lf 16443482301))) (node (node (lf 10671579283) (lf 711647907975233552) (lf 10671579283) (lf 10671579283)) (node (lf 106115691421857) (lf 112155286732844) (lf 106115691421857) (lf 106115691421857)) (node (lf 1810645) (lf 8781496930589865377800) (lf 1810645) (lf 1810645)) (node (lf 3260709) (lf 8707718980185845383210) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 10200907800) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 113261912113206) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 6936723447322287325198) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113810124972175) (lf 107214597963804) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176731369614) (lf 139646432804892) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085573265) (lf 9372062995410194464846) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724918087123332661300) (lf 1098968479770247204) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 954846693886673028) (lf 123156241842234) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115739) (lf 1008893184392511518) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901657) (lf 15839518828) (lf 8120901657) (lf 8120901657)) (node (lf 1148555359906676926) (lf 7231970443788607258660) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 105014166282395) (lf 92368640737296) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734143692805) (lf 136347495383084) (lf 46734143692805) (lf 46734143692805)) (node (lf 1013431976714698912) (lf 765699906978791436) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326257) (lf 7231970450385677025328) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 8707718984583891894322) (lf 1597579)) (node (lf 1008894837821472912) (lf 1008885487811117072) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503794375) (lf 954863182198259764) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 9002749775282748817420) (lf 1597603) (lf 1597603))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 1143997876692008984) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629901) (lf 1008919572671742010) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 855771900063236116) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605750796) (lf 1008913529518686238) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92487031301390908245950482) (lf 475164) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 950362884863918092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 13154648132) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 13826023502) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 11274649640) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 7010429355525432049672) (lf 614427) (lf 614427)) (node (lf 3244303) (lf 8560136018197622521894) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3440973) (lf 130857722298476) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 136349106503696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877768) (lf 12885426228) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 7231916387398939181068) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559947) (lf 878285499884830736) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538124849165) (lf 9150593950447406153752) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929432590) (lf 116561118134336) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 96766955749396) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559501) (lf 113260637044780) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987297813) (lf 15033171996) (lf 64324987297813) (lf 64324987297813)) (node (lf 581655) (lf 129757338665068) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 6567806592340562624548) (lf 2056315) (lf 2056315))) (node (node (lf 720660063086346376) (lf 17046683683) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819292319) (lf 9371846801737359360040) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956932425629850) (lf 6936768480020026228744) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 104465013653546) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 9003074061943710777406) (lf 13355786375)) (node (lf 1384489) (lf 86871619387416) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 17046683700) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 7674692288364302270476) (lf 16577847527) (lf 16577847527))) (node (node (lf 112159850864772) (lf 954870333587488792) (lf 112159850864772) (lf 112159850864772)) (node (lf 11476983951) (lf 864783491727163420) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412361) (lf 116561923440716) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 8781496937186935144468) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 136352529055796) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 86865311334430) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023575) (lf 14161362986) (lf 2023575) (lf 2023575)) (node (lf 137455329837244) (lf 6936777502612443775012) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 10478164980977407000588) (lf 819734300642738192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624304816) (lf 136347495333932) (lf 106115624304816) (lf 106115624304816)) (node (lf 1040479) (lf 720657313635139596) (lf 1040479) (lf 1040479)) (node (lf 3211559) (lf 97868346441776) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499207) (lf 3195235) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402121) (lf 864774695634239512) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 9371900852629469298742) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 97866064740366) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480967) (lf 109964249595932) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605737) (lf 112155286732828) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085524113) (lf 136353669906516) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712114405) (lf 1062940782262845478) (lf 16712114405) (lf 16712114405))) (node (node (lf 116558434312324) (lf 548922) (lf 116558434312324) (lf 116558434312324)) (node (lf 94905178124558541550665754) (lf 105563719991326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 1044951124644003900) (lf 14564368537) (lf 14564368537)) (node (lf 8523620417) (lf 8781496945983028166692) (lf 8523620417) (lf 8523620417))) (node (node (lf 8191075032088930599054) (lf 819734300642869264) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 13422362668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942115) (lf 855771899526365196) (lf 942115) (lf 942115)) (node (lf 3506485) (lf 8781496952580097933360) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p34233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7828e8c55d0ab60d9a8e7c0c703bd473623685be86cb05bc2e586ef22750d8e1b1855f06c9472e390915aa393065c2bf81c2a38f178c8db51c5811a42aa8e1c08500fa00921dbc5e70e861c841db8774a38307548dfc35506fe46f6402880d915e20328ddc50b07ea1472401c8b3100546e618d900ea36f16142fa51b58d9e46c28d9c41b10bb22cc42e8542a3631c6c38f86208a5715fc295484d913221328d7c073035d46b60b481aaa357178c89551a98e1a41d28d3c31b039146968348024a3471c6439b51a186260f7a8cfc53f0351467603981a8a337075c01251998ada13ac2f6519786fe0c641b351958d7e0bda880c51122011f4641087d0a327174427e85f2a32302343434807914e201a8c7c875231b229c3d9518b8e2e1c4c31051898a861ebc459885ca2af179c1de82010b7a1dd23e3d1570f8d461e2b885db03aa02740f651858e961d243105183808205d400d80dca30303dc267517f8a2214aa8bec4030a4d45ee288852690ef21e443b51798d3644428bbc15d064545d60e9838b03c145ce0d5917183c245be3de87b0a24f07340c2912703d9027684381aa8137026c004809ca2db1d0c8b5c5d30ebd45a632b86370d0d459e335873aa2cb1b3c36a8620a2c701cc21e516182d244ee285913aa2bf0c6c3e781c910f220428aec71522b7179c3a18774a0330c6c80c51598b16070a8abc8b310e145562f483b5033e080289ac58b2269454e0ec80eb03fd450e2b5850b2285454643c881e90a7142c2b5818502d606ac3d787b1116622bc3e3885303da165c29048b1916622c28a7c10703bd44f62f1913ca29b1074230514b8bc20e840ea81eca2930c4c1f2514786360d128a2c853115e20c289cc58b227121564538854a28714840d5914190a622bc3d8513f90a622bc3e4513d8b0644aa89dc52110aa229c3df81e0a273082c0c981c2a26f195c3b95135832e070a899c73722631be437f8620a25f21e43e7512da13a07823dec8af0f7944ae2e985f4a253073483c912783c244963e388b30f75431e2f190c6a24715f439b5121883610f288fc5710bd908fe0ec8200806f00dc11f511d8baa100c29447dd8aee06ba23ac475211d1e5603d87dd11561e5288dc6670cca158288cc7210ee9019e119866700cd445e30a861902c20ca288ac04101b91ede43c87b6a22718dc34251118c6e1af23eac7d5113e2234359510b846a442a887c76d0d8904a609480d48fc31f843b6889f11261b12886c5870e6d442e058829ca21302e42df40df8c7e1d7a06dc0db0016037a883c5870ac10d7e2c581c4865708dc372835f06560972447c237111d44163a1875ea207194c36251018b9e14aa87fc7190b0e1a0439c482b90de20aa3e9d0eb0fa543f606e849f8922127c2df50df8162437a87dc6590c4110862108024a1f30fa428d83fe865700541954b5d87420e7c5ae50b18c721a1a033c06704b91cf602490b08e6b1cd42a5873ca1ef17643af47858f0a001a87ac6a90b7d439e44f888ca0cf1d643a890688ff3439c185441787da127420b47b987d218c428d8400893708c4833448f8936123c2df479191561fe23b1c7910f711d763ae85a90ec543ce1f68416a1e3019c2b0489d9052225644a889ca1db1acc18390ed111543be1188043048543b645687f2848b08c412250cb8462432a447c15d21a51e3e3c7888ea1d722ac3ee46b788fe1ada3c4c2310c8e0912265c7890fc1018e1f7806309961984214469d8d3a1a7c2df50e9860e439e3ee88ab0fe1096e310802504b61884012872321cb06841b550e38fbe1fa645687e8849308c412450c984624322870c3ed0096192420950df8d420a7286ec2310c7a09123f3c8ab0fcd436e35086bc8953176425450d98bae14aa86bc79921ab227c41350d38dc60ca2868c2310096192412350cf911a433644f87d48d571aac05d829ca197191c3718329001a0922864c323064a00343038248a18f173c2bc85f2a18b08b4029824ca18722cc3e350c18c821d6a85fc5430f96229c42f5039a17e40e451784d9146942fe5148cc709ba332a81cc4e709c233726e5cdcb086e40e281ec729207942f6028864d049942ee14882890c7a1a0a6e5c7291b9520d644c8834a173178c2c084ff0be51a2e00c80090c8a1052344c68b0c061a2285bc5e30a2215e42b050b58bc6160c2fa50b38bc613bc23684cea1231794848444f81620352221c44f08861582352c6a50db5118e0ec802488bb118c2a4845ca1630fb42928645082d1a9635286a30b7d42be23985bf0d461352856c589038942ae2c481c6a15322bc42950a78b96147c852c1df21472154850c8a70f7d427e2e381df0bda42763de88af10e5426e2338482a13311d426a50978e2e1c4c3a38620a12b16042f184f3211e169c2f850938bca107423684ed099d424620e84d2a11f1074846c5e309e6133a845c5e309f217442f85089835e421e3e388b30f5d42162c581c691731f3c43c88b88393074c1c7837e837f07242a681bea10702e414e50818332075c103507f8c721a0a83ec6b920f71aec31050798bc207342c75077873e41d618d8354a0e706240b581aca0e3156c2a5809108bd41be18d83870689163e1d2906c8a63142c298858f0a4141b60c781eca0d717142748482a0d302bc05985bea0cf011c124506582ba0c9a831c229047d) (ReplayFast.packedGroup 6 0xffe1f483fe87f70fa41fd440187d21002291c50b0a4512ee2ee84ba8a43142c290451d8a1614720f9c5e103e507ae2f081ea83e317840f8476f8bbe1dba25fc5dd097d12e62ee84b8897b177425e424184520902409c82110252006410880090bf21e442f478d90f21e323e1c8790f851e1e44f878690c722b44314825915a2092436c8ad1115015e44c80569083226442047ef91321fba3d4c8990f511e4e4538792907b229c45247fd914e1ff23d6c8af0f59055e4578156907322bc41e47fb915e1fea40ac8b31071202e459880a88d72054235486b902a225a434c815110d20b640a882c8f4321bc3d0479790de1e5a300c8ab0c011e16455878490cf22ac448479d91561e72300c87d0c012196440860090c721fc30045a390da168a430c8690b45217e43585a2907321942d147ad90ce168a2a1c8630a851e4e42f85428f1b21842a1446b907211aa0abc7ad02ad015e3c98056800f1e3400347878f0e001a92cc18f03db17840f652578ae217b62ed85eca4ab006c194517d8af617548be5253832608022c7c5e10b1d477e2eb91dea26f179c89b51938bc6464a918c58b246108fe2f4823ea2ef08dc8bb512b8bce44aa195c66506551ee601a87b8a1a708dc86950998bca4262207c3ed081d10561f684148dd314543745083846a420a0b1c51702c5091e1188246848708c4121425d846609722fbc5e30bed17d62f185f48be7178c2f945f18bc617c2297c5110a5d14a628885288a5b1444296441187da1042209c3ed0825133e2f284ce8bf3178c2fc442987de10a214ec235053913462f284d0899b179426644d38bca134a26ac5e509a91dce2f387728eef179c3bb4329846e0ca2193c237064d0c8e11b8322864b08dc1925065846e4192102c5e9040907fe2f481fe840317a410042038bd2080a3bac5e70ee91de62f38778a1bf08d486f46ab846a1aaa845c581211542062f49080a4a319ac39a42078bd2081a40ec57d1039493e0ea924d873a4772925c41f0ac149260f5859f0975491e0c4911f8ae2176c0d7918f223d491601c8092a483183c34251df8a221c148ef51378e3e44da91ec743223148ee2f2841d0ac148d66c78e2304d6398290ec33f1ecd482e40687c8a3d3070c0e381712385454e2f49152a3cf11242b050e78e2a1cea413d0e7104d210e43c8842a3cb18f4343443b832e0712077d145087503ae07580ef0049461e8b881a6a1b313f410e481d8e021cda3d9d0d9103a2fec5cf8bf50f66304c2c08579230d47762f0818503d929be2e5816922e91ece5cf8bfb0f66207486c8bf50bce304c53b85d3225617c491a8a6ea1b320743d98bfb173e479486c857d0b0e2fd48c3ca77181e48ec5ff50d9a3ca43645fa513394ee05a460750d98e8647741ce8a77078a2d5c0c2918702ca05a4905481d97f620742c5858523d120763d9881d128e25245fec7430bce1c548998772903b2fec5fa838b0f6647942f38b9f1832304c2e9912b041a085c2f88b5723f60c5c50284d7074248741e9908b09e620746028c091132031c07287a9023d1ece5fd8b9f23ce486c3d9857d0b06161c91e8bfc8f672fec8f38b9f24362fd48fa87b31835111e2b0844701351ece1d18c130ba6178c2f891ab071629dc91a91fb140a0f4c038881b2472229c60787b321b248fe0b281a6a46b084427f8b57246a2ffa8f3cbfb247e49042c5858523cd49065cf8bfb247e2fd41c58c132356085c8fd83172481486e90d8c1aa4871d1c3a28620a47f47d45fd4833914e20ca28fc50b02d245d4851851e97fb2ff45f98c0d247629d291ed23f0efe48f28f9c3d323e606ba8a8c26106811f3e3e7915107a549061cd8fe4a47f1dfc5fc5221a4420f4a3e2c8210f8948f653d8c01182248ee03b92398b9605a40d3916f22e948de1c2875ea46b15d403b8185035e421c8a551e7a3ce3052919c7bf231a069a899c6d50d9e44ca918c7190e7548be3a083ad234d380e0638e02a30317a420e84f5230148b61cd875ea23317a41e19118a457034c01252298a16147a8b9c0c703c5149e2ba91728813149c8be84090d79489e0b385cb0dde450a912c5cb244705a48a152218f7a206290fc69b236148765cf91fb0d122ffc3378feca4371df460c52198cde2ffa90bc41b087d473e2e691cea42b15f486c513b8b9644ea909c58b0e6d484639d865b0ac1483e0b7913aa41b1c5439b520ba1b2303a904c16f03c11e2e003886f0f15481e0c281aa8a5714442eb852aa40b031c6034be593fe031c5f2506d8bc20ec483652038f7a1e9242cc87910b148063778b4e8f5720843d551ff834e46343d348479166211a8fec03b012529be5028317173e0c1453785812116036c71c80c7180947ee1828a0494df2e7c04d8dbd00e201d453751f9a0d200e406a41b18f66038445387a70241069e0d88537034d47de2e991b78bc608348db4ff18eda3fc28fac77f183547ce8c6881aa1b3144486c51f18a1615a40b786ef0b9614828bec51122f947be06384dd023d4476288911ca3db19bc2b980750836138421f51eb97f647a68f28c12a3cf1df460b51e58f0230628f1c54d0abe1cda8f0c5d90eb5477e2048526a3bb179c38a8774a1b31c0486c51db8e320daa8ecc0f5044d46b62b591aca3af05a40f051d5a2de06aa850c1a90b9a031c3d990a103bd474e0e9838f02ce)) (q (ReplayFast.packedGroup 6 0xecc1ef4be3830a07342b581690b9649ac290885110b6430c3e2914f03d52d4640a87ba93ff1bac93d44818ace12023a5c1690b96084c4ff891112262d445ad81890e962d64900914293ff15ac0b485d30b96086c0e6818513fe2f9c5f78be50e862f8c039926b0dd61d7c1c2918697cf06140e681690b964b7c8a187af0f621bac86187bd25e607845fc8385220927fe0b485cb13fe281c8a187b10e8648da3a5c5d30e952f960c281cd0b0217c45f284f303be4a445f352378dd61ef491b529181ca4a4289fc1ed227e14823a5c5830e952f965f285d1211617c45f184d709de01cc5f3841b25b14d561879354a6f7031c05f936587fa43fe416800697e3010c06a49ffa5be27fa535c6370eb928068ae83d70e6a1d7431b875d0e861c543af87730bb24ba2220c5cb10e61ef4854844114d61bac500852094d7067c38c83b506d6172c39a87370b0e29b49bd81d3070a0784500c16f14d5110643a918d106621cc85487bd033e1c641da836b0b9605a429086eb0e6a1cdc335858726f60e140f081d314024d945f890ff08814dee32e875d07be18dc13e8686a6f30ef48ae50ff80e201cc5cf90ff17e14dde2d385f0a6e74dcc53d50af90e642bc43a5375a152463443881a9245210d49b353738ef629e29b8caf50ef62bda9b7c77b18314db602e9244a6d70fc42df442d885a1cb29b4c07502414d9e2e185eca6cb2fc42758bf28e971d0c38a915d0ee60f5c906873b0ec21bfc37c865726ad1d263ba8779241a1cec3a587490cae18e43105363808609229b0c30f049e0a2a9afc069051119fe33c867f0c414d761288288a6b718fc383535997be1dec5f053578d3618829aac24f05214d4e18783de90cb219441583fca6a322e496e52ef81ca4bbc25e534f8d021cea9a6c0e502394d2e07281eaa693112c81352dd83aa4b72539d34914e615c460653498ad6159453a534780e2491a3edc82d0fb51b4e36986cd0c414d168bf917b0eb605cc9a1c64108254d061fa816f110d4cfe0b780eea6731dcc3ba86bf073a4ce425f506d839a41b299ec1cd03d94a3e21485608a3b14749478488a677172484d928f0a394ce642787d103dd4cde3dd90c3108e4bde97b81eaa66b430c0f753338c8a103a998c195012d4cbe05680d4a65b065c0e3532b883a1332994d07d264f490c3ad5325839a0782991c46710294c862af81c2a63f03940f7531d8836497a98dc4150c82129207dc0fb01fe009298cc7c70bd94c5e89b8686a62b022c0df53138e864c4638a8772a61f022c0e3530d8e7e1abc3ad530b8a9215740e2446b88d6001a984c67d0c414c1e32490f2a60b024485653038aae1cfc2df53018abe071a97fc193038d4bee97d8520a5fb48a497dd0a925f321cc2f652f78a7e12ea97ac4db24bd4bce1d581d524b14bc63898324a5df167c0f552ed883a1412975c6d50d9e44c2974c69b0d794b9e3de81dea5cb174485a518fa31e496a971c55b09a94ade06392b6a5c31d0c39083c10ee94b7e0c491ac87870f0c10052c988324b2296ec3af23b94b6e0228412a5b3061407281a925af463442552d58abe08028cfc41b01ca467c425526ba4d614828cfc833087d1106220843f0a36467a969c5810be94b461f981650a514a9e2ba86eb0a5e0fcc953843ca59f16e425352cd84ae1c8c33452cb807e0252964c06908bd4b1e24392c590821f02961c743078a1dd244fc18501ca227a960c095002a05d295fc84d0f994af60b59142a577490c2df52b9a3f6117a91bd23703c14ade2e687bd1072077c95ac59f09054ace02080d4a28345040d350e5877e4392958d07d08de1282957d06901b10226044840b08b54ab634786250ce61ad44368882a55700ec04a52a9803605d28a2c441228a1472425c7cb1096227a953c53f035d4a9629f843ca547107426752a1a4861d7a94fc47109454a760c481aea537106c25d5299807e104239cc63f0e71229605680dc8343068445252978b0617c294ac185039a07aa949c7510b7d4a4689281ea89030fd49148481251f210442b40ef8b920fd40779228a51b15e48d5528b83320092944c3c522b94a1e3c988b70edd4a163228412a15f42a4419918d0a4206a4375853f215d4a0e23684cca503174c2fb527f8b3e12ea0b1c19902c549f68a2843ca4f71abc3ae52798e861dda93bc5cd02d246b41fa910ea4eb1e2c43252738ba649c62c085f0a4df18ec209526d839616fa935d141035149a612782f8a1cb093c1b5425584aa4392933c5cf0af217c2932c6a70539498e0258649049149863a18772a4bf119c25c525d84f20da292dc5c724ad4946380921ca493211c25c521d8afa1cd48bd917f0cfa47a2907c6810e6947ee2ad873aa3d3012420951998bae45ea8b0c46d099d449e3808734a21f450491450bd849e0d8a857d251087d429e2c3868108be156c39c509f8ba217c2839c68108b922ce31d840e915f00ec01f8528915b017c2b048ab881a45ea453c63f0c821ccc2ad8458914b066c012489f8bba492244cc57f23d110262888408912f172c90748918bc2449a445c5cb22c1221e28590a69103176c84f48538bc2214a43fc64b221d21f62f290ae90f315ac839433d867a4872437c2ff23f520862ed9198806f18d401b431f84d642f20f7c5e103dd0a66117831e849b08ac126422d845a0a621fec3e907f9) (ReplayFast.packedGroup 6 0x15bc1c287430eee0edca048b130b8e031463381d30db2078c63b87bd09c64be2a08d09d03c550261db8b13076e286c9fd93e5076e08541078c6716e22a3c9d1c56f030a4e8aa01d15d076e321aa00c7bd25f14fee1db8c22a7cb0edca048c2327f65024a0893e52802456c3a18777076e0f941678bab0476319ca0e83751e82500c1228647010e505c7e4541d9ed209147b494030c8e021ca0b9036a83747c40b7941990b620041a454178dde31ea7c2ce1f1f0a0af47ad54158d561a9ca09d0830b7d021e2eb854b04624f3c12486050c124fda040c087010200929fbc5d70e8646c438293f70eb55026a0087430eee0f94a048f1ca8232fd41db940117d60c6c5ee53e5a2ba0edc9f29400a81f078c901811ea81b2c24590831b1629502e1408242a8130d3416a8efaa7cb321c62e831b19654ea65b393a916e546a662c8caf0636320a60ac1d523520eac9f24bed97da305415582a91c9930567b282b11c1d2fb67dd8f3f0586389a53cca7915ea2fdc60a8bed280f06247d2c57127453d2e7d28f4b1fc60a7c7b24f4b854a0aac7a55405803605f27d2cfbb1f4a0adc79f54038abe152c121803d008e0702a00c3b7278e3c529ffc5c702ce461a9efc54b27ce4fc48d8801927bd4ff683493bd01a94fee18783e4a7f3405c763833f1eb94fde2a593c322f619049f84e37a7ee383c14f8e3686cb15a41b253f785520a8c7a553f5926a23cc06288c4a7e7127c06a939103b54fc6010802323614fbe7138fa527db0ad479f53eb8c8609129f4c04102f94f9e007801123614f96402880d06f5165e2e680cb03c9079e5f980c5143d07760ee859703cd4f8e32c8724a7c327442748aaca7bf05d401283ed0a514f762c985eca7b7399c3948e60a7b31ddc3bc871f23094f5e02293d5815a035a9e9c0b101ad43fe87f83fea7a3011c29753cf808e012c29451bda37a21ca9e6c7cd109a1f2c2f080e508361e4c9e5c59909754b9e3e480c70b9a4b9a9e4c57703554f0e8bd93c322fd4f1e19286e70dca1dd29e2d17f22f605749e1c04902e94f066ff8ef127723cd29dfc5bb040d44762bd911ca77b0104022852881d7066407553bba4861d82146c637051943d614e86ab21e903ae075846383320814101819d08c503c68d8877881db03b40788024a773010c882518fa31e46b29dbd185276b1dd49d9d1b50eed14c62758530a76315342ae845ea75f21d492d40f3884a03cc26753ad8ef6295a80dc38d20354eae905837e8333075c0cc8200a7530c6c5bd416383ae058a8a3c5650b8e1f2486187bd215221c40ef922908f617b283dc69b20f51ffe29087ff228d27fe2b285cb09d2031c2f6888110e6167c41c90a9090e27fc290537b81864dea1a2d1f102de0e3c18d8344a74f1e5c44253a58ef632929d1c1670b8e47568ea91d2a743131c282539f816200e406b539d8ef631fa9cdc77b15894e0e8d4938325e54e662dc8776a72f174c9add15b0e861c6c3af935b0ec14a2e0ce928aa72b03d410153898ba24e2204ec1690ad6073404e539389ee17da9c8c3b925ab03d41025157a5aa17d42a5854d22ad4b562d585a9077a4b541de8774a71f0ee410251b38bba46ca9c6c58109fe17e2911c5cb0312488a9c5c1cd23b94e2627e85f6a70f15dc039929ca353063c8d453858c2a1af29c1d12f101114762e483f50a3946a61d591a8813b063c04e9258a703106c96c537f8a420d163ff8344a6fb43343cc53798a9a17d2943d28726fa4de47d482bf1c494df614f82b5056638aa9bcc2a7055238ea943d2871e9e38341568f3ca50f4a1c70582b91e854dd614f82b705663f4a9b7c2a705563ff2943c2a30542384a93dc0471153191c12448a387563c5a218c56f24f510b6285842d10a2216c854885d0ec6228c0d684310e5922860c2809d23b914c6039911e8a47106c943442d8a1614c429188a1035a1ebc3b1885d115210b2450c42f086e2174450872ca5b301cc96c5291831e0624530527b8ad215dc55a44538b921482222c453088a1582935c65b0cb21582926c5c30a41451e1c69146a48f2ae42b88cfaa46f191c383520194d6490a8dec839090d453e8578c5c94d718e453551058c860922857cc570ef6317a6ecc189035521661fa92288fff21643ff47f383120c6c1d68711245e46f41aa47e98fd21fca5f7cdd91b2a044c73844418882303a539c167035511062208a768e971ef40f1444197f611043a58af29403061485792dc8e9715ac0b482130436172c5028b57039a06145fa874b25ba1f243e587bd231a077c0d480c700e630148458bfe8e97306c1db874a8883110453b467b83c21f0c408417f8f8e4d9a0bcc17f001a05e2220ca0115e629cc5fd8c1326de304c33d8beb02d2172c882820f088228142f68bef09c613a45ff8c09180a450e0809092a20b304c33d8beb02d2172c5ab81852286061438c87370b0e2ffc5fa92dd0f921f2c86193748cf74dbc0c481690b9644148368b57041e28145f78bff0cf6450e37591428cf725244a387350cf619d43408bf524862e7c0e98071248e461c274838521ee3012882c189215f1f2c5f3d18d235928065798a7317f605a42e58c1b076e2fac0c48a011832450c3778bdc940345749bc8a0107b22d5c3758be697df01cc41084eb215d2f9e0e681690b9614844458851070a430c92683de97cb))) (q (q (ReplayFast.packedGroup 6 0x3fd257fc643048d29e600f91b093bb159497d46cf876e29e4367831b13ba0e3c58949dd93ba021c81149dd94f227741ba836f010e3ef2367c6cf17b929e63678bf4942f082c10049dd810e25441ef417f8aca05fa4a8c743059e1dda4a7c38f112d24de063812291f7021c1ef46cf810e456c2a8854b0e861ddc8ae85e7126e4d6c3b090c10d3648dc9f393f10d9e23ec189892787c64a1c107906903b643f247dd15b0e861ddc04388fb126e1d8491b8377124e27747de86cf8e861ddc04387610d3608d414e801f0d9d249e1b78373124e0acc15f8e3d059e38b2493ce151e8a0ae41678f5091f724dc4a788fb0d9e249c1cc88f8924f24dc4a788fb0d9e1d0c3bb915b010e1d8491b8377046a4a1c7b3823b061e249a494c4ef0be123ee49b894f0e86021c3bb915b0ec248dc34d8377003e0a7494388fb1ece08ec187892891f724dc4a7839911f5253e4a789510d9d27a610c91aa926f27a449b85d90ba6175c0438c31163e32b46538a21193205bc4ff49e9810e46824efc6ef283526165358684926f021c1ef85d90ba6021c3a1877722b60edc167831306ee24dc36c82db05aa14144c289dd1f960d347c449dd86ea396c15882a9209648dc7ba498593ba0dd472d8e85130a411a4eece2b1cf23f3c4c2c9390216277a49cc0cb018a285a49bc38d06de0e441b989dd15fe0324716474b85863d0a367c08722b6152c3a1877722ba4d6c3b090c1243d0dde043915b0aa2152c3a1915d0bce036c2ec93fd26b50d3e3a587c883572c840628a22810f06ac97c93e507b60edc9e3915b0abe152c3a1877722ba0d3c0438fdf1fce50341a68f8b04660bb473d837727520eac61989850db21b3c65191b101ca43045118ca9042a05bca0b437787b639ec7ef83850426083c1058377040e46a4a0181cb0b8e30cc54e8a230ae2059c8c380c5021e22021a7cbdf17ee0c6c80783ab16b2084c1058a78810f06ac97c93e5076e4f1c8ad871b0aa2157c2a587430eee45742f383c9126e50344f4834d069e083c1058377010e24e406d85d927fa05e47c78eb9150e05a4629408786ea021c61949399c520ad415e8f41246e24e21bbc6a721060b9c103434fa2b61d0c3bb93e513d2179c2a883b7278e24dc0d592f922ba0f249d48377042a08641a749e9a7ee3efc71088db8d4e442a1bbc3ab11b630ca1a7c5510abe152c3a1915d0bce087c1a78e21075632ca0d5d2f927ca0f6c1db93c722b615442af854b0e861ddc2f381ab0416085410c834f1f322d3c49b837713d2388672882b5057a46d24f4c34d1f2e3884714829f054a384491b8e5686ef0ddc18d82b5057a46d41d58acb018a27a28dacf69246e40d25a7cbf506ee4f7c807831b15d62d3c4fe8bdb03a6063c2b785c723694f7e1d58b5686ef39441bb8e46a36b042408b931903d53e669e38e391fbe3f9c1bb8f9717e90dde18d83769f2f2c7c0628a2086ef0eac5b2434f81b6176483480d5007201040e241ab83564be49f283b7278e456c3a1877722ba0f241a7837711b630c2710c6a722160b8471049399f8a0b847cb493794963ed4353910b282a391c3ac8f9891b7236c0438a4b2369021e1a6893712720a7c15282a3010e3dbc34d875527be3dcc0bc83371d59021e0438179246e395c7688043066e09243239040a46f1a6c32193e704913e1e79c8f972772388249bc233046224dc14f8f3891b7236c11982351f0e0d347da48db8e36236c7da89391f1e021c9ef8f410d360adc7e24f8f82f23ae419b83331f9248dc7a048db8aa21d0c2f386a7221650549ef82e10eb21d5c22081791f1e0d3446d4f99857a404a7c7cf8f1f320cdc7594377a8423efc11a8376a8431d0c3bb93f7236b24dc49c434f83564be49f283b7278e456c1e4834f201e0c6c8da8231046a24cca0fcf69053e3efa8dac7430eee0ddc7df91b527ef0a7c15282a316373da4395d035277239421bbc5510e861ddc2f386a7221650549ef8e510eb2110415e9034869f06ac97c93e507b60edc9e3838522b615442af87430eee45741e483ab069e2c6c18d834d06ee0dd47c38233236a1b3c9ef81791d724fdca0f8fc30e521cac5428c5111162c1aa0fc6370c7a3f14a0ec2b71e814fde38d870723623f241f689550a363f029efc54b0e86175c86093dea36b152c3a18441126a46d258dc54b0e860f247da8a4b0882175c86080870e3e152c36793f127ce05d49e1852907da46c41198f5d1f1e09845cf828b0512114483f4a4b853e0a941518f5d20264ee4723434f8e861ddc2f386a72216420ca0a82e7040e175c3ac8441069e236e80982bd1c8d0d3e18d8b6483574be49f283db076e4f1c1c287430eee456c1e481ab1fbe3f9ca01834d05c23e2a0d5d3c70e861ddc7ef8fe7069a0d3c7c5823303560b847d341ab927206ac4a88afb14fa1b3c9fb8179185a05a475f41ab8356292c47d86cf27ee05e458d816b1d7d06ae0d588db0d9e4fdc0bc8a9727f705bc75f4939888224e49fd41ab8aee059c0d58ebf0f6205e43de808703ba0aa47a652b3a0d24acaa0bc1791d7d46d68da90c18bae1c14860917aa8073f7c7f383751f4d4fee36793f6a5f30edc58993e525f2500c9fd838522ba0edc6438c810432084c10d8a8f16e2286ca04c57702ce481c06287b10f7a07729efd3f7003e4f7aa01c3b717d54be61db8beb2806) (ReplayFast.packedGroup 6 0x2c41bb540b807a502a9c8c20f27210f0e2c1920c8453067c1e14037845200da97ec5650b864bf21bec57906f927a62c289e8a2af084c8ab549f8ba64a5a8efc57b23bd527626f841b0971526e1048193038e454c8e1549988ce266aa4bc51307de162c38a856087973c741e58f08a92b40ac727847f2049524e4ab877b12c152460478500a91f1354280548d8af2173c8bd548b87e20fbc27b80f9099d522638a8352836b06d42b04e318502091a5f6ce3117d9521e038911ea90b08e43a582c11f2d520ea408fc5056e3e9aa40c29f05563fbaa3fc7c503c944fe2e5913ea8e31c84a38531f875e4c7a8dec5c509b6119c8de9366a8fb0fb41f7947b811a162422d54799c72395c1528e28a8ef170ca089366a8eb0a0ca2954738b16144c1f7871928e3065c2b0546f83264562a36c38f03a607821dec3bd010d427692d909d23a551ae0b58167120905fe0bf81eca27f05bc0e6913ea8cb0e54a32546987da46a2a33c587269d068e0d18560a8cb05bc2e59128a8c7162c9065461878245722d0c3bb010d0df62e7852886f70df42d0837aa61319dc984488b8ad6222a3a4c5830e2a1d22a2ac585225550f60dc943c9ab7356ca2a8d6305663502a2ac2a128a9356e6b68d45054e356a6b7c0090026036269ccd3928c20acc1608d6ea8c3351415d8d56882f01143208416a8bf093c1b4545d88a2128aa2dca250756287218fc2eb052108ae115831ea6db04dc9b6545980ba024aa2bc235053a185c0125455853e35426c1c00f01b934e66c18d6d056e354269bc04315fd34d669a8d39053e34daa29c63d28a3010c12354338bc615642f485472866070a69fcd351a7e0adc69c544f9ace0af46bb4d19a89e346469082b31a29513ea278d4505723542a27c2b5057e35b2a26c1d523b9512e0458220a89318f41429447807a091aa16c27f2859511634394438c1a1af295dc2a3257551061438316a87f12c451a543d8bc617a409a821ea8770174a1cc66304b9343e6b38d4d04da343aa1bc455012d50d616e83dea867088c09a81c4a863197412e542f80ba016417a4d2781ca349aa16c65d00ba0972a15cb47167e1dec5a254298ef633caa13c68f0d6935666a88d6d04c23562a12c03b012d508e027807aa72f02dc2f285e905be0a2409693968fa71f4c9f94ae995c61dfc574542180a24f9a054c0a9045950362f285e9015a5032a0dc4550a0d505e34b822ca81b04949cb53f78c9619ca9f9c05327cd4fc632b85e50bce1a6c36d53e78ca60932876c135052517ee2fd85fd21d94f960e685c703bd2f0e2718bc2a7bf21c49b353d587660daa9b3c56526cd4ece339886990d21f929cbc059020535d66ba8d6704de35321a9c58b0e750d461a9854106a14e562c3858b01314d6e0159062a19f433c35a52bb81464aea9a6c02f20c54bee8708413007e0a4a97cc44d21c14aee34b83090fd208b291bd2371d8e0ce47ae5237865e0cb47565011877240428c9c585042e464a4cdc41b09be12ea4ccc99b13320092808c20f27290f76189821507b93b362af877305d61dd20fececd1ed60ccc80841f983fa07e41f2521f807204949ea51b5a36a331c26f8cdca4333dbc1999012a36b136c2728ccaa35315f42eb870122f5468620684a0a1e7176495d507b88a218ec01f8414a04313749a647c78a42428c8e7451d8ace147239cc6370e7102d60ad80b5004914ce299853f0bda1f1c0f6472d8e1a19bc3964ff58afe02140b981c094f338ec7a782c31ff9249e01f863b08a2104a367c6a10c861af21bbc04301b9021e3a1892706ee456c304877714f2021c4938377002218243679353048d1b3e043892706ee004400f86cf07c2035409d83de8d9f021c493837722b6008c367871b076e3fd41938e489feb249c4a483769f23175c2ec90f2924f3e444a38235010e08dc30c82310042003c00e860b0d9e456c2a8855f0e86179c7248fb70ec21af4493813b27e53ede007801d0bb203727c8c235046208dc36780871ec639244a34f63801e007406a4377810e0ddc1ef4f558c8219143ae4e419eb60afc7224e199c323dec73082b51ff538667aa8e41056638627aac2bf05723d5247dc9f715ca2f345e38bc109d205bc4ee43778e86021c7cc8f6306ee23ea7b1c5d90d761d821bbcf9906ee1d0c8ad854b2182021c7c783e092a32e7c90c8c1891f723ec7cc837712a2021c3a1915b0a96430453586cf0ab61ddc8ae93971f2219143238f629f231d0c8ad854b21824574043939714d61b3c2ad87770eba190c3208f638db20c3c2828b9f08b240e47c8902104ca3d8a4a8d15b0e360edc19243779f32456c38f871b0e861ddc1bb907b12a23cfe18980da92a3021c1bb864312a21b3c1db93c71c933cfc7248fb7057e389a724c2a70552392279fcf3f1ebe0ab47074e319c623de41548e5e9c630ab41538e1697db3f3c71882bf1e8d0dde36780870e861ddc1db875d0c8e0ddc16793c717d90dde18983769f33456c3a193b28e973e643a58e2b0556384a3a5c2b10e953e667318f7d05523f4a7cbcf97055a0afc7a44f979c660a9c70d4f8f8792085422048fb8e861ddc16a88fa9f07002400a81769cf709941348f4e94f308d43538a790539388624c80da97bf06e40494b598c864f9c1234b4f969e2d647c182bb1ee92d6615982b720952d3e7a890030582)) (q (ReplayFast.packedGroup 6 0x22aa2f9c2110be51cb62b9872c914f161c453524d8aca493242cc56710b14ff609294a2885b15d421647c78b961f1a9eec51127f94d162eb9344a79b13849e6533f8ace4cfa8a2c567228949de2b59276a683159c9a052e3a5c61de298fc24f299514ce1d781d501ca138c98f853327b91ab623786acab431c048be559f8afa1c048d151fb8a9247eaaceca2727bf1dfc520484f89c656749ef44bd81ca213c25e559d89c65642acdc16b13b9566615e8e12ab2f1c5c39d4bbd8c7a126a4fcc9f900e62ef2300c6010de5429e03490a6ab2b424c16d932aaad355a465c559380e206baac8c847218603940f8c1f103de14fc93f558f8ade481a9b5c51326d55636181811eab17562c65c545f832e517aac5c4eb144d562607c84f12b0f11b4268553588da54d426a558586062faaac1c4e318ed47362f291ccab03209444152ef81ca4bbc29f84bea65711b4276932aaaff0ecc9a953dd8f9a430c426887127ba12eaabec46725ef039497b4405880a1282abdc7432a1155e62a981952349108e2118560aaef0e642cb48b9917207caabac5d722fe1d7cab9c165070a143a980c54b260155c61c88bfaaadf05a4290556d817a0772913c185244d556e05e955aa563003c01081748cff0e44a9f46798bb213ec047917d08061bf422e8679256219faab5d17f0a5e15ec870556989be32f2ab3c00d2acb181c194556385563c12ab0d1370d0641fc3ad555f85863c42aaec24f29e11f9643587e4a50b14a4942917ea9db011c1214a95a9da2a521b9c07706e501362c481730099556e0a4815301c2135c25d515ba256152c8ad5559839a059c450555784ce5082aaad0c32295554e3e28596aaa3106c26c843c80c3018412e554f8c8218fc8bd484f909e1f440f5554da2de481a8b0c4f122c1552e3509082aa93434425355478d5e51e415882bd1f4d42260c2908903d5482e9058380aa8b01640125543818e0fd4443531ba636128aaa0c59303c5431e27e90c68c03180444d553f8b9a032c0f1553d8c120092843c4f318ed21be437908713ed54ee0ea931eaa7303140f1440ba77a035a026c40b115e4ef49e7804ca63b136498e5537849e1c841e0836aa58b119c9628482aa6b153c2df5533881a5232a98c16522754cd699a8816a66f0394233933703c554be3e2884eaa5b15a4377952ca58f031c9639172aa5b0734a95c16f072a44ea60ec3a1074a3072a94c3a518cd549e1fa8c92aa4b119ca8a552389e632e2a90c72324951fbe2f2841d0a2a1c742b042c78fde0b1aa8fc8af03894c160cb9304aa3b132c3cc55058b025412a8dc4dd21355466826847f1cbd545e14a8380a5930fcc964551589ba12eaa89c5510ee544062bc9100a4bf14f492f55118b021074279845a88430fbc21048458f5621128b1c4e722c5543e2bc93bd29a9543637e86e8aa17093c14455078bc2541aa84c7210ee5541e23380e509ba40740f585390f5a1f22a82c4f30be1540e04786838c6e1a0a3cac22b00a21e523c5c78b0fc5540627a9090a9ff1c7437454fd88ce211c40a853924bd53ee81783391ee548de91b8f67201a0ccc76454f9a2360972a7bc6090c221a12a7ac6090c221a0aa79d26b0d0553c61b583630e3a0ca2a77c44d08960a4c983c04b260d1046208840f21c200fc31d8292a9db0fd454b48618f262182a75cf55081d53a689b8984a9cf18143068684a9cb011c12354e388aa1a22a70c0472209537e31b8292a9bb057419454db8c16186435e54d9856a395aa6bd2f3175953562bc9101250a0df2a69c44d115e104a9c2c6072709534635585be89131a8414e4485890a164c24454cfa99e0ebc1d58c84a99f32c41d88c64a4df112c93754cd8a9615341b3545b81ca12ea50ad45b075e0ec450a54b98e1a52e2a28c64728a1532e1b1836b03360ca21aec18526950d6e1ae835b0ac153263908778a98f151c2df54c58c7e190429754c38ffa0d22a60c647048d52fe3a18760a97b02dc17c4a0b89ca13a450554bb8a7212eaa5cc70b191152de4b6897100494bb622f92ed08b952d602e8096a89b134426a841d0a114afe03992a6a29b27dc0398bba881315ec20441c1915e070285bc58109e64532843c86f06062e7a80ec46701ca07ac95f84ba9faf1c8c21190b686e70e840c2944d210e1f721b8cf57264a3ec21b7c36f1fae407c1b9904a86df0dc47e9836f1f750dc61ba8371203952ce14e8605049152c61f785130ac152be594866f15c950662f385110bae1d0c8345061a22618dca21500985960b241b54fdba01241841528fda9fb350642294e459c8a146c6f24fad9f5a0af41518fd89f5b401c1588faca643152c99054ada7d60914323875aa95737c46f082b71bc952a611b823306d1529e2a8851506520da2a52cff71ff211e47fe54a380b200e404b49058a1617243d649039206241401248f791ee23d401240fd81fa42629bcc203040a16ac9bc52a389ea4a8a9dac7430eea4ed42a590c0a883067c1df82048be713dc2f985490a9a133c2dd81fe90b3172442c4c15863630528b9c5cd22e529ce0c48a7281df159c07748a78c6e229a9b7c14528812f7e01d8bde93bb170c4ee5325853e4dba923c431248d02262bd8088a53b15dc94e450f8b8e4c920abc50f02ad525e2f39496a6db09ec9b654a18cae444a494c5d11251285e0c98a1686ef) (q (ReplayFast.packedGroup 6 0x59661818b13071607342e59657a442078aa07c743162607344b689710eee4ed436c8c7b18ee172c0728b1317d65614062940ea66f073406384dd266d595696287baaca7422c6395651842e5152b27d2eb2c9b27a464052eb8b424baab24c565112d4baeb248c6d12da25c43c08c870b164baab25c2bd1ba9592638a8c870f0216846365647a27a321ab1fc77f191155e689e928b8efa321a8c0c5870d0d42e699582ef212516ee2c3873a82971dec644404d8b7613ec4b68971009a2a3cabc814a809b25c44b6804d18f616ec0b4856b217232048c08b7103b24a2c21050b98b5642e477b821b16e231b42e58c672a520e2cad1518192da01348c08c7a809b16ec88e804d2b6146062dd84fb2c7e05a48c08a8eac7f58fc54781852c8e2f9e5f387beac8f171c0e5964383c22fac1cc8c22ac7f16ec27d9181a30255e64b6804d18f6464c6408589042a2c4c636856503961e043bf8c8719124834611952b8dd654aa8c0c96d12e2052a2d8c781190d052e2c4808d0b7a16c42d581bf2c7e4714abc814a8b7716ec2d584fb080e591a210cb130b8e319c0ec81d70b7616dc0e585ab0bd225b48c08c772c8617b426b84db18e659143df8855272231b43c0877f190e32242c395a10e2a31ec2b0922908420fccb23c0d309455916b2081e0ac87319c58988730f7a45d49c88c6cac830e445f544618b0e1182b1fc0b5032a5732a72c64729c958f62b08449038d58ee11b823306c556ae31495aa800b194c34b800490d315542a4855d0a9e49ac14384490d0d19c612688690ce158e60e680e52111504e35586a1282558de282917d0a0d58d61d283a118d158ce28a8328ac630174a12562f8e1a063c1d5857301ca07540f9d3cd03e558b65b28b7906362dc2437c86f17f62ee41808a26ac5737e40838da4aa530e84a9454718bce51c2456c1951159589eb138ee8ac530ac479e56279e020aa46fc5579832255e2b12c5d30be1588e21e83f323514c960c48a7302ce0e543d787b110ba1ef42cd859103c1471e2858a6f0f8a150a32cc5d3238d105632c926b088610542be8688a20f1a1c3428719220d3d0e7a19375264a3ea27a1cf4f1efa0a947a156218ad607340b788a0ac3f15f42eb9606ab5303141a741ad80e206b2a7dc0db0bb241a2a74c74329d10cf6ad4833d29f50cee19d8f5c86630cc4196500d9ece0cd4806561d850643728a2c4e707ea4512aaac5372aaa1eea904c5cb2411018e2c58715032617a410691c70b4a16a42d585612622018c0ff561ba30216cc91d5619841a17e2b0bc58b269d58561ca85c722514d3631782c32699584e20d85770a861d8c8d756118e320d9a6d8c23b1b61583eae78204ac1b084c89e560b900e41daa97d52f23a54bae93092eb2419582638a92eb24c1581e3af87350e6e19649214083832a020c85556058d721d828eac16723a949663e79258ac0722bc94256018b9e22bca6a55ff8c6e1cd2afec19f23b308048ec820690cb0fa443243cb87963c6aafdc3070fea132c9f95571871655c2a62c7150ef12276a62852f22fe12742bd92da8def18c437b40a98d2202a22fcc5850bf11bde28d90f9113a1bdaafcc4b12bb957de09f80daabbb32f4677877f19e91f4eaed95dc80cb019c12e80650ac109063e98240abeb004c0058096974f2c243bd8b0497472e8c5d355f39e16098477e4f978026002c049474b8e963e5c16282af1c1557c609b95ef8072113a14cc6df053100ce319833f00660902002c24d000a08b2af6d3d7243e116aaf5c5bd040d57a61d48890a4e308449c644ff89fe49c2af3c217238d46be2ba91aeabcb17142749256abc73a6c8bb8f14abc308648e3557da2822162962c84721860734abe529f8b9a4404a46816507e64b140ee45f389ee17ca026c08d0b121754201911d09f6013422d81710842034494f533183864cc40df52edabbe4bb4284441f883e117aaefc5870b061422239c47309a957766618d050efe342aaedd5db198a1dec66055db8efa1e04683547fa8fe216aaecc15b03b5574eae98bd0a80308c411982888adf15bc2e394010a1d575e5e895d5979a574e3bd8bd29def084485c4ba99dee3bb25d1cba90ef62e8aae8cf1d1e060dd478a55cf8b1657360e381c300b200ec05a553d846254f412355c987725722ae5c20b07c9572604390aeab8f0ee41f255c58a2e14440be52938eb24a4aae1c2d307c907062bf8173038156663718324a97b07540c783ab03e540be314822b07fa20943ef501ba3e205bc42d87c503b929e653c9598a02f52f414e46a98d520a72196d017205e0cb47b94d3d8636406a69dcd3b1a7a16faae0d5ad0652006ca5955bf9e9a3db41348f38ab7b3ab419b8f7294f356f453c82b3056a398a53cd5bd1c860afc53c55bd85820b0c15b8e3aab3356f4acc8e0d058a29e2accc2bb2b3156f67ab8e1b05723df277bcf0904de3c8a779cef71d22146c77955bba2364a3aadcc71106ad56de0b38890ab6b211c86192f6ab67175c3a1875aab63056c0ba55af8a7212cc3d645f381ee17cc10885a70b56133c2ae81feab5b0034005829d0c2a0ca2ad5c43707f9562e082958b198156a67648ed506763ab2ad3c16f073237a24a7c1d3129d56960b488a0ab4705a444854a983aa0e840f754a3832e1c64a5452ef908e430c9775369860a4da2455c7030afa) (ReplayFast.packedGroup 6 0x172c2b680e10dd625bc4b5888110f61e8c3d287a7108e42a48c692290f560fcc318853f030654449bd8c7724fe077a440c057151e01cc637806b00de01a42b58b1302d2172c375896f12d61eec3df8847231a21543d592290a7e060c440487b83ae32042b680e110f522061f986312a2231dc25d846708d24d9243dca1b00ae2a3c0398c6f162621ec063965290f7286cac2811e8f57015c5478071175601cc6378b1302d24f249078c8683af015c547910318f615ac58981690ada038450d896f12d64d9c97e887b0c621eaca0781d7023a2204037807300d6073c0e89364a81f2c4c02b8a8f1436440c63d936710e61ef40b489ff818e07741c289fea20715b407091030202503a84bc4eb09d2425aa07c057151e32043758b13143631dcac1963724b621d48c6940f02ca5154639917d18de01cc0d3545580ae2a3c589925b10f61eac439883910e2211c0638467257e5454a4c811d07e6106463780690af6116aa07c057151e2c4cac1925b10ea46344198873107221c44238c770dd64a2c63992bf29320fcc637857b0a594a2e3758057151e45f42ea928aa20715e488192eb271f207463651038dd65234880816507e615b45898a1b22060774890810118ed207610991aa8bf3138494d456d8dd6286c2b685f9103a321c633948d220201242e7857916264c9c636838b0efa3224ad985f109264d0c26b8c7309e6031c94f8c76a64f084c946481d9436319ca46910100920fcc2e78579103a448463b89290be249bc39a481d9626074ca46910102ca173c4b68971239e31cca4f953309261d6c921871710394bae9758b12a2c7015c5478419083a31bc2ba9162a2431f0442087bf1066015c5478b13257e31cc8be8c6f0aea01cc2709120a57f1734063951a8bf315b42e9856d18f64a9c63686eb143617e464385831626015c54792bf19124c9c637807326ef48e463353278b0617c45898057151e422c2798c7318ee119c5a88c66a5d70e546114b518bbe172c28581d314de1d045a852bf80ae2a3c58987150e66319c91c807300e231bc3408baa8bf317e463d52a78426174c85a8c870bf31bbc611456d8ada31ec50d8c810296319c5898057151e05a42b881d303ae22022b6cc811436052c5898057151e171c2b885ed10ea463441986eb0bf231b463385d70ada31cc8be928b98de01cc91f92a68adb2c4c02b8a8f0b8e15c42f688730f7a074c8e78165077a48542b6509798e645f463745f99902286c0a58b1300ae2a3c2e385710bda21d48c6883310e61ef463386eb1626015c54781d3071645d48b9816518e645f42ea92bf18dd015e0768057191217e43bf877d2c8e32022fcc0ed00ae322484b820d0bf1425e0768b13212e286c61183950792015c644896d12e22dc411183a9039a16142e9877d0be2321c26b91df18f6172c0b792090f761efc861959110aa07b463b8537125213cc9148c7307ea31ba8efc5850ba617c438091a9242a05cc90987350e2e49bc31d8493264d425e07680571912425c89f85f8a2b3430c99e513f842e44f284bc0ed00ae4a2c64445f98efe32020a5c14b09d631ba0e1c2170bf103b6636964d010703b463680571912020c3de81c318ce2c4c2e3909717d60e440f08165242a31ec0b78c22a207286c58981d7818a2faa05fc19304164e3a041cb130b8e015c64487c910e6020c5b880bf14362084637814b03ae17b20a5c4e92b06424c63940bf80ae322458985c710e61dec643858b01062dc43e4821503ae17b426b80bf029647140e38c6f0116139426f8c7318ee11b426884cf0ab619841a990b98e6e1bfc34341d7962614dc99e80bf875e319a041c87300ae32244b689710326082c0ff81d703b2020c50d81c30b16526a041cb130b8e25b44b88821017e31bc643858922b2071c041803b0049425e589815583a6319a076cb1318da03b450d80e10b8e015c644896d12e2319c0e9910316e21dec1d78c8703de162c3e490c30f7a21c44108c6f212e31ec9b384e92b0631ccaca815521720f7a0aacb13070a055284bd1df0e02448c84b9574a207015c644896d12e2064c10583b9142e573c0e147eb807a06fa2b6c1c319110f760b291ce81db015c64480ed03871dec64340ed81da03840e180f516e1070e10a8b130b8e070c2f693670ada31ec637870123c647120e1cb13039a162c10a887110e6430c3de81ef03d60e740c081c32ae60f72076c4d701da31bc26f80f918ed052e589818123c61bac3808c23227e31ea076c21512da25c42c4808d238a06fc2ae819108b6012407640bf8296015e02b80bf077a31b205fc0bf19021e04643928900ad05569048c22817f015c036c20d28a9015e9758c8100ae594450d4057a5d632042c2805709ae589202bcb132c9e31b4633838b16e254a49758c810b0a073402b909f18e6173406381e3266e1eec63b90c30db207bc070937709a1015e589964f18da319c1c58b712a524bac64081cd0eca25bc4b5940f0186031406380bf18e613e42778c6f18ee106c072959129521eec3e487cd101a213425f945b0d2a16742c9838106fe45d411681550fd61fb43c3886b00da06348818056a81f2facb278c6d060604145898c6707162dc4a9492eb190216142f3896d12e21d0c2e9940f2cb231ec86093dd07361d8471d82d905ae1dcc6ee855b2362039434f84d518ed))))) (q (q (q (ReplayFast.packedGroup 6 0x83c636877f19121dc4b0d85870b61013602b8a8f01120134636807f030206149c88b7080ff2c4c02b91ad151d0136b1f83f718de215492686eb1626171c02b8a8f0ae248a41f9807f10e61ef44388847009a18c40aa8c7309b60fe48c7853f0306061c97a84bb014e193a0aac7431626171c2ec875f070a05540f0407f8e862c4c2e38057151e25b44b8925b09b631cc2ec875b0ebe1aec35c838523621dd41ce95a325862dc2026c057151e2c4c044859f08ca119c63985d909f6013425180bd01a603440eb87bb2186100c64485e70e8616fc2a2854f0a2e116c03f94b68807015c54780890efe31b463392dd20222dc21fbcb130b8e015c54784df24b621cc3de83f70b3e590a1fbc057151e2c4c26f925b10e61ef443888470836171c2b8885524520fdc9268631293a266c20180a70c9e060c8c740a78142029c0eb464f8a162c4c2e385db0112041402b8a8f12de25ac3c3879f0c9e1a4c93a86dd11011a4e2e385db0d26220640a81cd01cd193e2b885db0c9e039c0c287928807013c0c381a882972144423931c8243086c85a40899436022426b812124ce32040a584eb09d2560c6378c7308da1074201857b0baa116c25188af265d048663d8c6700ae2a3c2b581211626172c0b4852110b61f1421fc1d32c8910962e5956e8113022463684251626015c5478a1b087e31cc0638881190e160c611839502ce07743dd87bf0f821ef4423918d108220640d3806900e601c46378bab0d0242dc63b8467257e0fcc22f84192a2a12e408686bf07a60e743b694c5191122066118a1b00ae2a3c440807318de01ac037808918da2c4c21f8c73018e1094090896f12d60e540b3901b03ba31ec3dd87bf0f82499c42387fd231a21042798349279231dc29f818308ce4afca8a863501c643fa440c08918da015c5478a1b162610fc63980c718460e5443dc1670fb748cc0ee443f811231b421281211626015c5478a1b08ee422c637887b18f615e44948c771102321c611841b00e615d41ca8167034e1ec43da87bd0ff620d40ee8349087a10fc8f680c3018a18ac01b87db08012206212908b18de21ec63d8579125231dc20d8a1b00ae2a3c03985751626308c0b381a70f6a20d4b11487b9436015c5478425211631bc039857502422c4c2e5816910734504ab744758ec6069a044c4251626015c5478a1b18ce022441c847518ee422c637807310f6084cb1c8b7090f72c4c0e9812100ae2a3c9468c7b2c82222a23ac5d109de048450d8057151e2c4c93385f718f6084c5f18b7081132c4c63381d3084a048402b8a8f143631cc06387c718f6022443d87bb0f82430c3d4811d264e03845b8847523ba4b7463b839d19121b649cc92e290f72c4c2e68057151e20c68e98c2281132c4c02b8a8f07ba109450d8057151e01cc6378b130242319c0e98c730f8e31ec9938b71106202223e3c1690ad61f1a41cc057151e15d48458c6e8f57031c2e7857922e61efc8c681a902ca5804a878d8e88eb031c96287a32041022602b8a8f143601c45d5806918e62c4c0908be318f610943d580c7039a473c3dd92c518ee13cc23a9511083a022406b85251bdd20c650d8b1318e6031c2e68057151e04845f18c7b039a061421280e103d61f243de8839239e05941be83f327ae426c8438e54884b32046118057151e2c4c2e3909d18cd0f760b38c2282432c4c02b8a8f14361bac0908b71030a07341ee842500e631bc4188c810b8e496c438887321861ef40f5810703ae077c63d81650af6175c8bf48319436015c547842500e631bc03483dd02422dc437596531626073402b8a8f018e1eac63d81690ad6221c0eb83f30f7654449628c768f572c4c06385cd039a015c5478185291a44041f98165256e473c3e487c1224207ac4208c7701c2120c232908e884b0f74589812116e2073402b8a8f030a1bac50d87ab18f6109463985cd018e21eca46910107e6059495b91cf0f9220c43d887c1224207ac0d4884118ee03842ba848322c631bc232908c90f72c4c2128c730b9a0f740908b7100ae2a3c0c2911f1901109650d812116e20f743d58c7b00ae2a3c0c286eb162645f46378575084a06a40b291012516320441993ae884b286c0908b7107ba1eac63d86eb22fa2c4c0e68057151e06143d7918d218621d49a581eb24b631dc0708c81216613bc88084252556371a3d5cb13039a015c54781850b9605a42b581a90f5e1ec48c690c30f7a42a443a934b03ae473c914925b18ee02f463983f3190211b42b6c5d109de128a1eecb1302422dc40e68057151e06143758a1b07ba15b463d81690ad606a43d787b121861ef40f5810b03ad15b650d86eb09ae425c9338c8087bb2c4c0e68057151e06140398115021e31bc0f587c90f7a075c63d909722fa320463983dd2201075e2e5816903bd048650d8057151e04840eb806900e601c45d58c6f09ae15b49398c808adb31bc26b9583083a118464387810ef631b41de8c8888c31a0423041d78242135c2b68a1b03ae31b43d58c810ba6084c2fb47ab8202560a0ebc057151e440c63d9377162504865898057151e440c63d81690ada038450d81d719021eac9538c6d18460e545898beb2b0a0314090920303b91eae0eb8c811436015c547807318de16049c78a1b00ae2a3c0398c6f00d601a40eb8c81220631ec2b58b1302d2) (ReplayFast.packedGroup 6 0xd163778344813b425c6098943128e1e0460c915d0e2a25243b29609104e0f04909809c928b05e47654943928616848f549438e2a250c8918c0e92871c044a289432c1142e65f38a6ea16f00b4ad550978b422fea846c215261d42260ba8528a10f568c57950219f2a09bc7c55019a47e0df2789c16b2af93c3e0e6856b2b493c0e2b88a7298cf0624ac94bdb98ce2f6a780d37115e13be689792f29dcf007c01181db26d539c691781d3071e20443e192089cdf4dcc53a4e558b924512718d3eb0f121d72703c071230d37de1098b569b4b4cd41e94da384364e4a6d0c1d5211136562e595a299132bcc5028c051812321e2e6933698f70e7c80c491394ee244c5f54c778e22063c1d283870e8231ce18d91c098df29dc5fa8c0f15e631b696f916f14dd319e60b8a7517d22bc43f98bf298473064609877b18352eae0e688a096e31774b094b2d8ae64f32547c535237d25c62ba91d4926b136c92d45c58b8a17b2499c41b2649244e5fa87f315e524462e695b6910b24d4499888517c122464888913110b58241cd916c91071a743ad488182ca05ac90a8c10813b29dc5f5809d15e5209e5ab83c51835208e24a926e804f224401392631e3d0fee02188a907f51e9609f849501b5009e44880271e463c0c15886af1336587433746918166209a1fdc0db01aa125c00d817d02ea04a62bf917a804f224401384371e060a94784940b1b51012e29785d501b5009e78182b1054a2204013804b1dd243bc6fc404b804e22448778f03004e224431682b10d221abc3d28243281638240238d891bbe286c41190eb10ce08ac6fa82d105aa37fc43f8e06806b04dc06d40278c5a3c0c158888104be012c013802d006a04a4547864d110637cc6d08e91026e036c06a932f08ee006c73790c50fbe20941fd851902f9220e09482811b5104a61528f0880973c0c1528f0900961934596889080973c0c1528f09009604a45968881009604a473782d31dc9012e12f89710c5a3c0c1588881218a2dc44418885104a1e5c1fe847700962a3c027807b020a2eac13a80db1be52eae06d8df48097097c78182a511023ba477c804b04ee0414a118da496e3097c3168672965b09d477d4a8f951e368c13a8da0951f09ec1408ee492e318b49d9412984be2a3c78182b1054a22040948971050237cc7378b13807204dc99749719dd237e4738803d12e104a66d08da51b1236540218128951f193421b862d276608aa37bc0350ded286e01a90f8933718f49b14971824a4cba4b7c03d048525b604a896b80260352457c0392bea0352413c5d9094119c632680530ce11ac641386b0825302b409448919dda22061558f028f4b191c9b187a51bf521c67738ef5055e3bba418c8310582558a418cf07054e3cba414c64d0ce11f3e01e8e308f0b1e1478182a91dd91e7e51780cb13c90afe3cf8ee7057e3c123cfc2ad05523bba3c2c7a50f3e4c1c3e78f1f0f4a1e7ca708e9b0f0a3c9a3cfc79f0f9e1e963d28f248f9f1d5441447718ee203140648b308f3f1e7c3d287ce90533c0c1568f1a8f9f126c3218f248f4b0ac4781479f8bae55aa3c3cf270e523c8a3b8ca310196279a21fc43f1bee0a7c6f9443f856a0a8c773404b81b61dc47808df9055a3c2c3ac8df905523ba41568f0b0eaa190c24d8e97220a3c4c21f804b1e1e1e1628d8a37018a032459647718d26036c33746dd8dce0ca2349c693057a0ac478046939e0e0a8c788466f9bf238141528df68c9f022c842411f81ca07340628303023e1e8c3d295b50f7a55022ffc211084116c6048828e83e321243e481f08a9f161c95c44bf8b0e1c649a7414b8296216221fc04b27a108a611485bd2231108607a9440813b0e9404e44038b9605a41d0838b11210fe638c858b217248c21fbc715241a1d0c98986f90e761d8434d930887bb0e843e792f283e7106c233955b2135055e18a808b029105560c78711076207ca079c41b09c212fa03fc3e90c620ff44118829112a1bcc2ff86df02ae1e1202bc1692451013602b8a8f16260f740448b13009a32042e9807f18da086c09084ff23564a342fb9389190e31bc2b18c7b09ae13dc63985cb18ee21641fa84670836214442b80ef108e20d4420866f0976554484d8bab01c201a405e8315029101fe0268c810ba6022402b8a8f162613fc637807f16e20844946938918f631cc6338859214629ba03fc07f1912015c5478b1312da25c4079839d22ba321c9da8c23244e31ea079cb13039a015c547804d1902174c04484ff18de034e2ba88a080ff2c4c02b8a8f009a3204044807f16e206140e683a903da1f2c8c693c9190e527c27e8c730b9a4bacaf4407f809a320404482112af1013603f8c6d009a31ec3bf8c890f02321c053c7010afa483203fc04d18f6015c547808912da25c403f87bb2186319c0538c8925ba1dec5b88c87041e48548d48049077203aa053c057151e0ef4043924f16e101fe58985c700ae01fc547404d98ce2c4c2e3804d0f621ef421f404d80ae2a3c58985c7009a1efc03fc83118cd013602b8a8f162621540268c77235a179458985c700ae2a3c2b8922907e602244b68971030a2dc407b807f18de216463985d909e211b426884cf01e6128c25086610a9e034c06886bb2486466c2df407f8112015c547818516e203dc0c0857109ea4244210820703fe)) (q (ReplayFast.packedGroup 6 0x3b404e83f3106e4a342e7926706fa135c0b288ef128e1df45fd821b2bc237dc4508a471406272a450c09d106e4a3407689470efa2fec6fb821b11de0fcc1be816524ce135c2ee85732702276c2e681cd240e22843d7876d0ed253f24a3c089183523be04e83f3106e0df40b29267251a022460d80ed013a1df45fd82130cb2135c20d80ed0ae629dc3d992d916ad20de32c883715e5196604e80ed0e4e022432c82191073486c5fd46598cb2027241bca77181e0fd441b807311de11043d9883891df03b43938089243520de0768727011220dc26b88392436110241cd281013920de23a80ec8f67027460284fd140911d60b485cb0ae611d490b8729107111d623a883687ef172c2ba927d00ad03b60768c1907ee177c04e8583128e2fec57991f714ee252c602908b12522ffc604857508361ecc5f5871111dd1ece4a38af312921eca4a5c09d128e174ca4f8af30f6611dc4a5844b8e0246a439a844b2439252e4a3809d23ee29dc57987b3181e25245f58189244a49dc375920f17fd25260cf871921c9251eb06809c81db30640768b568a7303940aa40ed81da14e41fb85df013a160c53b8c05030a174484589290be22ffc60484d709fa15d420d8a0500e603948cf884b0cd61cec384859ba79a1e4c2cd934a8a730fdc04e85830a7227a45fd8947129228146028af323be422c49481cd181e2ffc604856701ca05545f587190e6e54ac5ee4539a27e0272076c4770a7203b41fb809d079228142e9913f09fe2bcc53b893f0f66494460746cd82d6481a29cc6cd034a041404e913d110627f225ec5cd039a177c23384dd203a4d2c25e85390f921d9c3d646cd87ee02744a5894d09ae13cc36680ec94070734b2a91ce8d9b041423b83a91812564407287a315e61b3464449fd843a0f24220494b92962ffa4a6d49f0139252e57980c714ee251c4a481cd013a477c607934117b903b60768bfa928315d48ce493f87523c3a49ec0e509c2106c0c292d7235d103e78f9333081e18ec3c3493b8ba257820e1c4f703850226044909691e34f3c4544885813a499c22085f687bb02745ff9505181102265798743013a174c04495e707ba44641088beb251a31ba1eec76507ee0f72044c3c9013a221453b808916ae0874946915b181e0e747874089910a0222477d32517b902263a19119011225244a383c5276a31ba442c09d0eca0fdc8fb83dd96ae306444283c925c201345fa957107b9221604e85d3110a13fcaf383cf16ae29dc5ff81cd0aea22840b38bdc9123172c8eb4885910a28122a1c50b0a85221697083d1013a2d5c02681cd0e1a163c0c787c90f961ef48c69173180a422c5ff8573270e4f3453b8c090b0a24a2429c5cd018e07341a7858e8d9b0f448f743f7813a0fdc36683c311e223bcb0446cd95ee0fde0768bfb013a160c2f18c1307ee25344a58c070ba2422c60086cd0e6a1cec37587010dfe1be42a8871718222f8431092430ace05bc1ca846f24da44ea366c3f7013a304c60385830ba217c427e8a0701da2fec3d984d71252302c8458c0112962534335867d0cee490c36687370eb61c4c83e46cd88361bac3808c1117c2172c2b3816f072a148489d885110ae216c2cf8847106a1f1425d9217020e07721fbcc1301da02742c183c30e2a1bac39d8639227a527c3d9915d26261c0437c8677073a1b341fb913f09fa08445388c0317ae214c5aa46cd813a24a4366893b127a18821fbc0ed26261afc04e85830e2a1cec3d98681293e135c1e187010ba61bac5fd83f7110a280c51b89fd0836172c2b3816f072a148489d88510b3e49221fbc7b3127e25041cd83f6910b027438a80ed262645745fd839b25862244177888501ca0e547404c17a1e256ea609c0ed013a160ca4f87b309ae306c1e1931321ce1c0437f86f90cd61a046078bdd128e25245ff933f0da6106c6044bf7839a222a413c00f25625352076c09d079244f44f48883088102765fb809d210e209c60b92130e2e1c648f1873515e6162c609877f17f6085484691c517ba03b4343863b23523c04607409d97ba304c5799087104e305c90987190b8e02745fb8c0f011248545fa81650cf70e3c0e9867b245d027604e8c1b15e6421c4138c1724261c640448f019ce22fd2737c1932721308e0e6850f224a07b260bcc13210e1c043758af3181e2f745fa8565129d2fe618983e697ef027460d432f839a031c388906d031e0ec43e487cb0f7a201c9f29173065e0d525edc4550a11244e1d983e48e7b157c83880910e7a42b2440c7fb0f61209e609882717f602748fa4827879222042208827013a2f6c5ee88831cde3c044898bf69107175c28891a90e02485439a912307da18ec02492b10aae1c5c38995b10c42490c4414bdb904e0d2c04e8bda97ef501c5fc49138ef602747808bf70fe64d62440c827069602748438a771102244c5ee488197c222045f0834b17ea0c6caf14a758e8a43dc9c24827809a209c53a8b56981b183c3918be986520d9a53ac09d14ea567c6114af180764b0253ac3b5033e0f24220894383320f9410282d329e1209e4a18be90792421cacf844114ea303404e8c1717e60ebc41383851b2a2bc2843c09d1845250e0268943210d43e61d795b6a10f0274611959f181d250e1e4809d0a3211045fa8a77104e0e1460d85c3075e421a413c3b307c1) (q (ReplayFast.packedGroup 6 0x236618d8ec690772fac9fc83352b7912ce0aa8995107612cc46789230842013245dd12d26cd20ee41d890d0fe6256a2a1c20f07724522259c83b00d6267c46c804d0a8623243888185075e07543a085dd1346142c2b592dd0f921f2c3e887ad0f2622ec259876e8a871c440c283af03aa1d04035899f0bba15c48ee87c90fa2232445d876f2b5e150c60c48d991b2233c189891291b320ec1d981e900d617bc10f831325ba1f244068719075e07543a0876507da0fbc308860907be0e141c0837f052a0c641b383630a9a093c39d88d905ee04b4098845b0d0d236630b86110db520ee47285ef91ba17bc105883b28dd23568d4817c8bdf248c46a8935120a01ac2f7818f135a236460c49358b422372492c0890e9752143a5491f87ae021a48ecb571ea23d141518e149237155c39b433b865a0cec806490587560eb449248dd82aa265246ac8d50b1601ac0aa899f003e006446e88c712ca51cc5f089190206088c69348dd80d626b40aa89050106186c01188dc920b0ecc0414901a6324cf246ec1970e322fa246ac8d518312366644817e91ab14640aa8995042a004401188d502fa06fa46ac155132a146446a86110c12022c8c848d5842a0044011835302fa4c82468cf5d1fbe0a7c7da48c99192241c2e589a29193171c2e18c0a91870b643ba45ef83aa074c474406b82aa26544f4858302aa01ac4ca8c070bde207448e45ef933e01ac0aa89951192234423384770022301c01181770bc6177400f850b0b9244f4109821b11d2035c46181d302d2137406391cf1bde1eec2f788150e7e3b9a468c583103a2352464c06b02aa265446485d1216a084c49148c98b06207448d48c1842244f2035c155133e01ac4ca913d0ba60fb48d481d503d2178c10d8ee70e7e1d0c46088c9181628dc2e688709193119c0ea85dd0b92241443887c925ba2342460c46703aa177446f88bf11ce24143e4953a90e30614a83406b83d2178c0aa83ed235244f42e9949f00d621c427e88bf146e3b9c460874311a20ebcb1088c490e3262410d88c880d7527c26b85d307da46a40ea81e90bc61c9c4cf85dd0022008c00f801910e223744cc81850a1615ac9a58ee712021f243e5873f0b962f8c0b487bd215246348e987ad00ae4e040d48469005a01aa438c1d511ca06149a587cb231a24d460c894102d224320aac3ed123e31bc49181d5183605546c488d9235221c446f818111ae452c1c387c90f7a48244694d8982aa306c2f19473009905564cf891f18de248c60d88e50bc607546c885d31dce1d0c6c480e5133a30644e289350ace05526c8c90d183244fc1c585cb266e233a60dcc1b135931be60d891f11ca31bc4d64d89919e464c4ce464f8412193a637c20d2279306e60d892318de0e840ea877f191230640bf8181292e2712644c99f09ae137c271899728fa233a637c91f11c9306e3bf9289138930460c99496923f247c60889ad123e306c0c4877f138a48f40264c1b9826302c609891f1822268c2b885c723aa51a44aa4c1987da46a44d34c11834a301c60889a7182742e44864c118b062f840c4804c926b422c4cb491f923e0fb48d489a7080624322e2c4db0b89247e4cf8c1107da24943a191a90bce24744748ee714de174c2ec87bd123e246c43989349823248c0d28c11180e243449f89a698231dfc483893f134526a61f691a91351268e1f691a91345302e1f680110046007c00c91a91205302618d839f201d301e1f68011004605d41be4c05839a300e8b8920690e31c644384c0180e636425ffd15717eb1d0c7734beba7f23b541998f7290e3178c2c194b0907751a4008883a906320c44384421841e10825f0c71917bb17a40cf94b097af0734973933c869f07342e383e507ce0e741c2834f23b92d5e5ab82b505523eaa5abce3d053e38b25aaca411736039467a4af79c2238a41558e5694ef0e44a9c46cb804e3c92364c24f220d17f636485fd0d9529c613c94ec948f171c84e4a33a4021d82503c3a11969281611d8f4c940755340ee49fd8196031451949db827a036a4e5c4d3096233d24a8cfc506ea404a03fc2e307bd01ae035807e929b04246c4494b9c72384414f8e28928f074c2ba83f5018e05a444348ef86023d3244fc88302f122160b38e9a9077008c0be48399b5e099c79d4837a4323b423d9c5e901ea40449c883130cb216dc0ec854d0abe01943068663053a0bda32cc0f520220c4c17882f903b24992327c1930c9d1806426931c881f46344a043f7940e481457b43dd8e8655821b6c0731e2507fe21280570c6218020f9d3c506d903be0c4907481db20ec243409d832603d40ff4089813a174c04480ed128e1df45fd89e907ba2ffc53b908b25a613fc6028a0515e607cc0c284bc811303b43938089243602742e98659034a0fdc5fd8885043637dc0778c090cb2061404e84ef180a2bcc5028bdd039a059c8e7916f12810fde04e85d3013a17dc076809d251a03bc2158c0f181213bc60283f5081d03be20d80ed0ae620dc32c80ef09c201cc21e882f2186211c44f80ed0e4e022404e8af307ee303c946883903e737dc04e40ef8112306c076877d17f619640d28837083610ac393809d0ba6221426b8af30f6628142e6821b251a44cc60780ef10b20fdc4a8885110ae01a418a8847108207ca450c5d32bcd196632c8a76906f) (ReplayFast.packedGroup 6 0x2042871cdbf04d63fea863c2711e7542e628b9632a16b162c8d150ad982e0daa2a8c5510aa60d9a226c44d2531429e17e828a8d6f1a3c35b4d7f9a9e09bc6bf486b851603fc5cf47ed8d2e505c32587ed10d61b1284ec5b52a2519ceac08672a12f00f413b8242a1131db45aa47b98f72139c50d50878cae418a789c4371e2541d6583907182d23142831c5150a2618dc9ab502f809e043403d50218932276a80ec0412b89404601c85130a2e02b4aa2500d8a8a531a7fac65327e61b1e3f286c69f5f0a847314fab9f563ebc71282af1c753ebe16282b11f513eae7218fb1055a3ff27cad54728f20a8c7e24f8baa8e3fba7a8cf51056a0af41518f489ea3382c70d829f1c65382e15282b71c15355615a82bd1aa90cc62b391ba865b0cc4806832c86772f74111433186620cea116c6972842438c1164f479cca3dfc161905c9c8b1c7487d4e3f9c8a38fa4a5c94b1e8e3d341518f409e8f0ad41548fa6887f10fcb134f458da64c4a78fcc5704762f32789c02d205d3c062bb8dd882af08540ab40578ad6015a77fc5792c0138b628b8e2c81530a940544ee5ab5a52ca212c56b0849286e3188a1a9dc7522c03548ab8baa22aa12dd63b04b50fa61f4937a9d47137480e4ea18afe4d12725c5e52a691046a7784109c5b154ca5344818b921202714c1651845380e38b865d06a524062e389009bef09641b54df5872e54e2075c1931fea03aa6f7c6eb2a6137260c78c229b8b00e49974dc18e82074c1c283d7042a0f6c1058a0d16c603141d781e30f76430c40588b103de0e043b780e1052a46526dacc550ef6313a624d1e11891364653c80889b1300e4058813901a9349e1e78306991318bc831402f805e4df49a6402f805e11f408580cc98df05848694c1b9eda1ca47b94c13847636b47b6826b1e71196615b82bd1be5080e7f08f61056a392a01fc03f2b8d07e67b78155857a384201fc155007e0f540cc89c9053a196416686150d42510419380db04063bfc77281f91be9080e0268f1d069a3c520fcc2c3011105560aa825f0d6100fe01f85ab0772080c10082cd03f1101e2038db51f1609cc7ca4407880e099c1348dc8880f36f41358fec81ff101c07f95be880f408479c40ff84c209947f6403f807e0ee411a81991392515c00c80ff08c500fe609815504be1aac005829d0772185435084a721a200fc2034c1382aa02c488586150772196406a80390086101e60984070409304e1dc8199033e0c9c77d804d1826098c6e2834d1b81304e7b48c0b869a3d724fac4db146927669f08abc939308d4005801f016e118a358c24504861814342c00b05391576317935a894318b4358840082ab05541dc8407859a0f920aac3b903321aac2f48203040a16ac0e585b70b7a0764aa590830a9a15740c9819d282a181430684d528ae0be4189830f26f22e7c20393bd01b6011401c84a109ae141c9d8868523c61bac1c281551392276444589f482ab2b945e68a6702aa2eba203c6ab0aba1354203850513ee2b945e68bc11786380a203c4a50a0e101c2534bff86663c525f5c19f29e12fa6303924097c7022c1af4be18b16082c97f419582fa00940ca8898951f0e3c18d83ab03aa063cadb8bab0b2a2a3a5eec5d30bee58942c2821c96af0e5c0444a018e1a062442e499f93d2301a4ccc21b271926060e681ee92d302244b2c397023d258611d8e1492ab174410890b482f70eeca62406b930201ac0bd89bc9207086c946447584364e220bdc17b120611d249ac5c723ad24162c483ed07de116422d809129ed23de2f388f692071dec2d089c488eb05ec035899f135a27a4472890d07da00440118c070ba6240c0bb89a7138a280449182130bee4b4c26b94f5132e05a47508ea3086e11d2481c5d30bc62ffa47fc54d272123de1de8bf491db08541f248e981920222470cfcf1f5e0acc7a348d78412064c47048bb8412064c8e2417b91d222ec4ca806b11da234c486851307de16040bd88f711ca51c446b48f788061df449189c50e422f720bdc04d0efa27140bd88e50312304a476c9a711762654474806b002215ec1f685d70a52008c0ba877d138a05ec46948e980d626f2473c3ed0022008c2eb908891c30f1496a48bb917601ac46fc99511a726f43c089ac917701ac4ca88df29ea265c4de817b121a074c1c585730022008c4728c07134e05dc2e5816911a6147c91c88bb133a10d421b88cf09fa3b8a46fc06b132a23764de88d78efa2712469c5cd07ea147a45dc073230d17be2e692c68967084486341af86fa49eca46417b8bce174c3a191f71dcd01ae49a806a82ab074c2e3925b018a0e44a08406b8046186c194899f00d617bc25988dd002218240aa88e112ae268c28c856b02d605ec48381d30fe60e3c89d89690dd61c6441d91e30e6a49741234155933e01ac2f784b311ba267c25984e30bde0fb48d4815511ae237c2e188d303a605bc1c788ba82ab267c25984e300d6055446481af12a6427447e41af89c60fb48d488e724ae21cc3de80230c360ca408281af11e6074c9fa81d6835f138c2b885330022008c00f8019213a51acacd88e9035e06040c488f7077258420d7c6eb24ae21d48c6857107da521c4a081af11da429c47f48e78022008c00f8019120642744aa48dd91ce26d4271890f0b8e2372259c4b3126a271246ed09d12c1)))) (q (q (ReplayFast.packedGroup 6 0x2b2615e8f6e94cb0cfc75f82b5295523be044883b21720f6c3ac875111de252ca098d1d1a9a0ad46b348ef8eb223bc57583d707b62b2404490df113a20ec57683af16063ab47a6816f02ce29941808a37042a083c52e4b03867e3afc14f8eb895d702241ed8ff3160a3dca532cbc924e62992564caed15922e7c3b68b0315d63fcc582c2b5056e0a7c72c904121be3f22581c7270e522bac19f8ecf1da63afca508b01856e3b42575c72715d52b2639380890eda2c02477c3db07ae1b2404488ef0ef62bb41d7876d15922c0611d8aeb98363d347b894a11ede0af41528e1115bb236c7a04ac995c6084c56448ef91de0ebc576491d96761dec59b46c9895a154485c83d724ea1c648f187350a8e15241b5865d123a1b24567c6050c0e2b2e92a829c923b12b42a892732b3e2ce45298551095a1c641eb91e306d61cd432e92750a92151c1e492732b3e110485c83db02d6093c8838637249d12b62a8925107b60f5cacc917721920c8c936801b001a2b749399275242a160c0268acf0792110457d8a4916062c141d68189095a24745808aca95bb1544191800d003649b486491772b3249441ed83d715ba2b3c5758afb075a507c7f34acf95da0eb41d88aef159e252c580c20f01a92bb681b8ecb067e3da256ec5510646003400d83250dce49b486491772b320f6c57c8aed162a252c06a80dd042a17648f09103113a2c3a56bcfe7206a022415e8b21202a3942538c1d524164bca2a8cb1f24a215441d68951160d12b62b285c30a160eb438887410bbe0754979817f0f921f2c26b87ad0f26119420c84ad11722c02101cf6104060adc14f901f21be3ee24a8c3d723711546026925107b60f5c53887570e9e1d542a8895115de2b5c85e8aef15f62b743c4823b1fe235347b794151e820a947a64ad7964242f43c446a587b6247c7ab8d450eda3aa47ac94150cc63cf41588e0d20d247a44f391cd0d4925461eb8a710eaa49441ed90bd0f1202244a88b2093cf4acc10795d892a31e244a848ef96122b9c56b823b041e23bc4f3495186c63fc417088d112a2500c1ba941c9fe33fc4819c76d1ee20adc81f50158c8e4d8a590cfe7206a0adc7b44a71a4a20f6c1eb928b14e22c8457a8b09202a2b5c1d78fe7201e40dc58d83351f7e4a9c7b45015841e279c85e8b0915ea2c84573830124fa1ac48eb4fc3a17a53b2538cb0701122c7c1eb836324a20f6c7e182e1202a40cc821903d066e0cd47698a711ee140ce3b69037066e0cd43948ecb1ed229c48195015a01e1db480a52a7a17a1ac294cc27921b93f0ea018b1b1f923ed47e18337066a3ae45388f40a517478cb084b1b853e0a9452582a306ea2c6a93fca4b1f6949f61809402a4ef0fd427292fca4eb468c9788736a4e742d490e526d864a0c8c30a801b053949968098335208131be35590b92b3231bc37185bf0aae4c7a92ed4811f4d496e63785bea4a3247c5a3524f9d7e3b441528eb8a20714641e4844114a60f6c0b591031d7e1d548658ed1056e3ab2924c77b15ad0d1e10a89e901121d041ed891f07ae0e140b785cb03a639c4791946d0f761efc861880b0ffa21541a383af03da0dfc1c0853706320a544a7833528063b2c7b482a529c240d21a3c20b13d202241eb838524922dbc5ca8347032e1c64b08888f24254926105924d0dd62e64923c58b1693468c026434796de2e540cb87192c22162c918836b24260c640e286eb068e09fc11d8b48a48327a41058ad29e471bbc2b48db3129e287c734c77b144936ce062901a9407059c2bb8a029b27364c15b82bd1b15364e6d982b51b25385673482b71c2916ee38a85ba9df73bec79182651dd924060c28571120148fe4fb84e9178145368a68a66a4672f4404395d481e3180c30680f09fdb085404281be9edb3fb41368f6ca44b082c0c9960f24a522e626684cf0d7e038445c876ea43b0c94acc86e52425020604081bea4370ee450b49ff89d24d9c0b788730f7a27fa7d8c5831251390e7a88f571f620aa4721520f92964fac7c54843818e1f0c42192b522e548369068395070e2c82906cb09071630ca902d63516e60e7c5bd5201860a28fa8fad5e31dda0cd479351ef87aa021a349d08329a119be349866e805f0b0c01751eb95ee0ac41618f40a3d341a488a4fc39f921ca47e151dd8d76129a8ebcff31e9a0cd47ef51c1a6121cd28dfd48d23d244028ddc39502de48248518858a34318b401883fc855b0aa41568d4ea33f180ca21519d8146098c154822ca337334c1fa8cf8998f11ec66351958df21ba2252c5d909491e560148794a32302248c7c0271c0a3c1c1548ef4a2e318f414186868947176425151638b0e116a8adc7610bb2035a3f4c06b276e1b6a054c2a5021a02a43f483088863491c21885650ad62afa8acc5b90b5246828abc33d29ba0cb267dc579278531f663e940719f545263dd853722b1381e0b38e06a18f431c6db514584e23bba8a0c25706d52a860b78167154144ce00592a8a25b0aa45fd512182ce1f6e03987da8e0715f431d87030e65447e0b58b22a20705ac3778ed4a1ef43dc8d1463b8c7618e48bd4ef987563be48d350ff842a065c8e250fb8b8e208260ec1071b6d2d765ae8c1d16bd43de31c873aa18f431c7cf50f189fe0872873d28701110a36321828ca1cb3d0c044453594e614d40774ef99df2) (ReplayFast.packedGroup 6 0x22437b85d707b6247c1eb85e313d2086c8808a9f139e1d3c3aa80c51c3a11be5878e14835729b404486f70bae05541ed891f07ae0e140d5846f0bc627a410d857914b62a7c4e780c503ba1eec861906d151642f49e2874f0eaa223c70e94aa88df175c2888977196225e454c8b77042a15fc0f381dd0f76430c8368c65032e42f49b0824f0c760a241b594f1012206e4b0185570e4639140b0846f21e515be4418a9c835729b404486f70bae0e140d288830ade32bc5bd821b039a06140d58a2303ba1eec3df90c3231a4d2c4a08ca32a0a32522b7ca6d01120f6c48f838515ba086c6588b770ade2ac45018d130eaa513a56ec1a514da022448f8385043e178c5588b7d28122892558c0890dee175c28883db07ae15bc6898bc915ae3d82536c0890dee175c288891f070a17a4105820f042629b46588a9903ce059c0ee856f0f7e344c5e487fd0dd62b5c1a44a6d8dee082c441891f142929a654f877b15392856659877b196928160628e6903551bde0448155123e0e1437b8a0502de32ac54b89e9041608546528b75146e171c0e680c503c61eec3de90c310e641b43bd90fb18c632a425f8c8e940b247c1c2856f02f227a410a8a05142a32ac9d28ca8942b3c8c6594a0587b605542b7817903720a4c10a820b13d20e143408cad16f2143c3de8873144243ec64946f7834a059c0bc856f87b63ab41808b011d7d0c061ed87590eaa1d4441d90b91d7e0ad414f8eb921be3444a094155860205545d7430182aa0c04618440d8ef630ca180c3db140a0e141eb8155081a0c0410d820f0ade285404486f707b6352c7b48d4d1c221db409a8add1ee236b435787590eaa2cec13982671f0e20ec7b6832b294244348b44a1584da08ec50a46f78602083c10d856f02aa0e1437b82b504da28565778a6d17e62d4c4f9c1cd27fd1bde05e808903f20f6c3ac87511a96252c6a694128adf36e410a830182aa02241808a20881b247c65a8155923e1bdc0aa8c5e83671d5444e41558dee247c5e981b30ade1bdc92881d3123e0f5c1c2840d13d2082c10a8089060208ec51e89f302aa28dc0b783650aca3ac4521894f142a27ee2c586eb2345055611d82150416175c2bf917f0e9e1d546a68f6f1c3a0552206c1b30dee0224928891f04762b140b38eac836715bc37b891f07ae06cc00d851702ba056c20689fb02f2175c044823b1636353487a8f4093f708545d6440d836605640ae86f724a2247c1eb8385081a074c5e5817906ca48241058bd50f762d34b0890c329ad10365cf81b30a2e15bc37b9251123e175c0b88a69081a38f44fd8ab0881b086c1078bcf1ac22d320d9c56f0dee494448f8aed0366085410d820f02ea05e44418041011210345348bcf169a4e8c5ea440d82f20f6c2068d0f0bae144411d82bd17923dba0d9c56f0dee494448f81b313f62eb65208b5b860202224fdc9fb018a2e7a0d9caed0ade1bdc48f81b3081a2f4a558ce111a3a2f24477c2b71cad1036708826d1b1906ce37b83db123e036c80e80410bb203540be8175003a007c2bf81b903662f4c68794fb0e9e45ec2069243223649ac07f456f8dee49441ed891f070a23bc55885d916b602246dc89fb018a38e471e8fa502ca01040ee932f02fa05d43dd87bd13d2082c8618873179e2d3497990fb175a2efcacf909317aa2f0c2b74fa59ee60ca486986e70eb622749fd8bca9ee73d3475f83331fbd38f600d800d01a936e61ed8a05940a02225adc2150436083c0448db9140a29a46b08bce95630fdc558820f16b636e65028b4c95630fdc10d8215156202240658e392306281453481671d7d2ac65588ce51ac306147d243f781b638e44fe83f691df1bdc48f8c5e8def1bdc4778d1b87b63d32477c8ef174a0f5c37b8d1b075e3da268dc8ef01120c045b2820f141d1bde04488ef174a3dcc68d90df0ea21d6437b829f04da35846af8e3d1b711bde7b98d1b20421d543ac88ef07b6247c1eb8ff31ace3f9c7f58fe1075e3afc44e84171fd2146c5b0820f042628dc6278db509d61bda7f0c759203a2cea68dcf730ea21d641ed894b1a36359c6b294129a370ad468e8d1b28253dce1ed8aeb07b60f5c5904e3d826a47e270ed3dd0af215fc10f4e159c2a38f2101c2031fc123be04488ef0eaa3dcc56bc3db07ae2b5c575ce1d15d63ee615b94d89ee70f5c1ed808911de1d547b0cb210eda3aa2477c0891a2623ba7acc00b28093b3e058911496771d4459d4d1387b60f5c6898d4d1ed2352c3b68ea90eb22f22754cf4d1ede2b740aa4bc98ea22f22689c3db07ae344c6b391d71aca3f9ca6e86e71c3a1d645e44e1d95d6382e7f782c31c71344e1ed83d7056e0a7c15a8d1318361d645908aeb1cad344e3a2875129ba499260dcc1b0eb62f2468e90df1ac1306e80e8d1a97930f6ca09894b1677419c8f489e7093d2c560ae8aed837200ec0ba48ef811223bc3aa83db07ae2b5c57688ef0eaa1d3c3ab83db162a2c3c4a586ab166e3fc441b9415057a359259bd0b924b52c561ed88ef0eae1d3c3aa8aed289e2c3e68e8b052906346c71c941520652c163b68e1b1a26383470e94151c152bb6477875507b60f5c56b8aed01121db456e4aed81122baea4188db1fe123be1ed83d701122bac4778a6515da1db456e833f1606236c7694add9e9a3dc47b782a515b9299653281f91e99)) (q (ReplayFast.packedGroup 6 0x542a05ac00d00360224017815507b6247c1eb894b09121aa414e90bd0c0a1a9c0ae816d206631243ad80cb0bae3e44a558e5918aa146c729402f811200bc1ed80c1016a06ac4a58d671e9a3f8458141ab816a03043aa83db1fe502d60608755005e02d414f8fc9016a0ad414f80c10ea21d543ac833f18360c0205ac02f07b6252c0608751016a42e411b815507b60f5c6a69067031a0c8c194861b0e3a095401280392a150636006816121f9030601783db0182056ea418f41054a3dba060c02f07b6520c68d40b5805e06ac1ed83d7011202d4060948316420dd47a040c187ae0f6c0d5802f011202d44a5831b0eaa20ec7f085590aae0d9c02640b5811200bc1ed8f4b0eaa20ec8eb80b51fc238dc9f68e26816b357414f8d48813f3d6441d402f8d5605541ed80c1005e49b404f87570e9e1d5405a80b1017244cc7b9808902b63554a2785be82b70f6c23794aa816b0304017926d013e1d542a881ab07b6247c1eb829d0d4e02d47b9808902b6062e15b883682b70224590815b1d560c6c026415b8112059c7ae831b1fe22a4205ac29d0d1a0304017926d013e1d543a787570d5605541ed83d702ca05e42928511016a056c0c585bf2bb2279c10784a701120b7c060802f24da027c3aa855107b6247c0c68ad713fa23bc1fb418d8eaa1d3c3ab855103560f6c48f83d7164207bc0c68e1b1eca0c6c49c41ef8eaa1d3c3ab855107b6247c35283f6831b0af46c98e0f1bb62c1418d810d1439062e0bc85190112513c0c58d151aae34346a99183005a11dc250418b9ace0adc6bb415b8d562bb40ad85bf287a0224a278e391a2a0adc69240b58d4e185c11a828905f200ec9cb8059016a16fa04fc83b02f244cc2eb84890d521d6a017c0c10aa206ac0aa825f07b60f5c85e9361049e42e4144808902da06340c585d30bb21d642eb817903de1854190910b053a2fac532809f016e087c7c281432076410472c802f1d0507be0bc824f051242f4194931f0036003438c829d01ba10c43538a65129e49a40968a37018a39620c6c74524aa1aa20c5c75b28261a849f8901682db1d5c3a78c6e81830224105891f01822e6c060821513d206ac2a881d302aa247c1eb838502da3c8c90487bb21864bcc0c58c851a12093c0cb91da831706ac2a881d3070a05b490487bb21864bcc3df8855101608540b7815507b60f5c1e4924d010642f40cb818b2aba1d640ae8e3d14c9062e3558295070a42f41278197063242e4aae836b07060584981416d818208542a881ab02aa0f6c48f816d0f761ef4861887325e6062c0f785d7031907be51b8c7f21f6093c52d8cd0831b0304355823502aa0f6c48f85110afe06340dc817102e60a24149935d04a6093c31d945712ea49b405c829b248616fc31085572a1906362bf815507ae0f248bf874f18de42f4041418b93d21aac11a815507b6247c1eb8cfd136a321428885d70afe42f41278197159e5574144836b001a05740b080910aae1c8c879928482db030410a89e90aa206ac0aa83db123e0e140b68a3d19fa03142eb857f03ba05948bf874f0eaa07f4237416d842a0a540e9891f07ae0e142e3850f03c6059406289fd146e17642bf921522fe290c3a78c1518de42f450e40c1842a082c4f48295035615440e9815507b60f5c1c285df0e820d1c36483af14e20e04408880d102621dc3e1912f116a07bc99e80e10a6e14ec2a0818b031a1dbc35f926924da080c11780c1143203140ee83331ed10306a9f85c70a1e17b40f185a302da12c406083eb0d2a11aa364c1d30d920c6418d90bd16de27ac2e380c503c61ef443990fb0ef62dac5b980910d020a4a364c741052a074c1c188110f8654fc364926d04060eb45b789eb12f3171ca9c46c98d5608d485e824f032e42e4567836b29e2155c391802302c2490c87985bf0bae2e122a8c15507ae494425686c9041615449208197049e0dac38c92488aa30e140d592510aa20c64256874102aa0f6c1eb81d5075e0dfc408880d225e22d40f781ed01c21504536876e8d9312b42a8815507b6093c1448b15095a05541278979168a12b42a883d70e321b2437194ca92f3154418c81ab24a21d04256815507b60f5c1c2870b12f229a452281d5075e0dfc408880d225e22d40f7876f01c229b635f926894d325e492882130ef629424bcd2510ef625e41098b3e92f30e140d592510aa20c642b78ad48def0f6c1eb8f6916423f9c14f875128263efa2b7c74103aa0ebc9d592dc83572c7c0aa83db123e0e1437b8a6d035625e42b78215196a1dec5bc850f0f761ef4861887320da29a4acf804c94d341b45118c6921f632541278a5b81220a222b7c9790356171c53686f702aa0f6c48f83851106281452d856f16f615c428781852b6e0ec43df8c69231a06a4127935e94b70e1448f8a6d035625e437b88830ef6281654f8cb716fa143c8b7958e92f306ac37b891f02ca059c90a8979042a29a24bcc6f702ca48540d585eb14da02242eb815507b6247c10f857f22fe1d3c3aa81fd140a11be1ed83d71c723d446379219056e38420fec16522fe38f49ee93bd21a603547b9921901620a9415b8d408357022437b85d707b6247c1eb81ab02ca059c4bc8cb1153208542bf8a1f03ce45fc294874f0eaa11bc71e80db27ba434c88e84950bca32440fe84e1193d25e60b3816514da) (q (ReplayFast.packedGroup 6 0xd020d0c1d3280e171c53d8ac715524e0c531820f13aa0314a0890fa82db00bc060857b0afe158c93181af2352012c1a584ad21920f6c1eb838502da06841d691b88343068454c816714e61ebc3d890c30f7a41b40ee8b77041e079a0d0c34b0472171c3bd8a9d192a059c0c48f030a621ebc3d88a2321861fec107906d27520d020b6c0c10af615fc93181af23520684044874103a60eb40b68a83188206240968a7107022d8c407820f231a46bc506416d8ef63172060c5d7016b498c14d404b81120304017926307b6247c1c2804b24a205b48648c6b03a602d493d8bbd008e538417c873519160d9463f91990afe44cca598382816b074c0d581fd18fe0d949048c8b0f7e215405a86eb1116493454889e9190902d64ba82310e6a437431e86810cee490c638885918ea02d48f041fd8356498c11c81af07f6321437585c728da530c3df41aba4c605bc0b38c7f1522175c2bf88f107f505b601783db045e06ac10a816d03f906ae48f9251005e498c11790cb07ee0fec23783eb07b606ac01e9105249d06ae48f9251005e498c11790cb07ee0fec23783eb1d72247c928802f24c608bc86583f707f611bc1f583d707b606ac127935505e618f432b936304061a6c1ed891f07ae093c0b682f105e603e436d440da49e3afc9dc82a31bcd0fee2eb852e845f494401783db123e0f5c1b183fb08d6425c20694cd045e1d5c3aa901511e211bc101422fa4a200bc93183db123e14b4237822f05463afa237c16f02ce2aea206c197081a0712235c3d71f8600ba206c54b06cd0be601794e1093649ec17c43fb87ae00bc95383fb277240549b1830105f30be410a813d02f2460c8ac91e087f70f5c01792a707b60feca70838287f70f6c180875507050c0675c8fc9066e3ed2025c0c1009a012c082816d009604141eb802f07b607f418092a7070507f61f581fc868f3adc15e8de286673ecc71a82bd1fb907f60fe8382860342f487742f9a9c2498c1fd8bf10d22036a117c02f07b63afc1528ed12772379a101c20305460ac476242039bca0a946f8416d805e0f5c9f5910502da093c0068beb29e2065c10f41fda6c638f4ab2412d9fce0a94151872a809700bc1ed83d7045e012c09683eb1f7d04b685e81fc809700bc1ed83d700960c041a38332809700bc1ed83d7081a432c101816524c60f6c1eb82f9206204b4728851b009628da206c295005e0f6c1eb90bd03574fac87781aa87ef126c30394dc86030a8c1588ec329c2400a17cd0051cd60a949dc905e845f0fdc017840d025a0f5c017822f24c60e144f08301144607341b28a370bae06bc17c821e881b0f5c117820f0426288c3bd8a1e87ef0f5c01783db07ee083c0fe90bd049e0fac5f5800d1c7a44141c143f7875e0c04017812d87b607f411883d7217a093c1f582f105e6049c09680f907064d54321869b0cae1fa21f5cacf2b5a09221c1cf951f150c061c2891f005e0f5c117830107b6087c0b681fc8603498c4f4820b042a27c44eb8f23060228da1a3d4e11fce0a9481a43339d8637ac15293b91dc10c062eb82f98afe0a6e478917a84ab171cadb420385463f9a060c089009a0304101422f845e4a641b190cb033508be38c87350e76432c2a69610840700bc1ed81fda7d643bc35881aa83df0ebc6ca41ab9f2a483a060c02f123e0f5c12790bd219605b40cd80c1186a06862068c2e81830f5c127802f217a432c0cd816d01822e9c928419b8e32478c1b5416d805e0f5c85e90cb049e38b411883db0bc6174c10d821302da1b74a7883290eb61534303860f0c2a504c2f882f305e2131c3f4416da17a093c00a801b03363b941b582f305e2152c08184c70be1030601783d7217a432c18c824f24c60f6c48f83850182316c62c870b02da2a0c2b78b63041e2fac506801b001a38f40628ee5220a51e20b6c3d7032e3704a7885c10b9605742978c4e8183074c01783d7217a432c127926307b6247c1c280c1041608540cb836b29e2152c38e80150036003471e815d0a5a5704882930505e60bc408184c9098e129462280cb141642bc0aad47718a503061eb90bd0632247c1c280c1215e31845b3856f150d030601783d7217a093c1ed891f033e2fac1b5801b001a42043918ee50492040417986050db502d635c907d23161ba2019ce4300660b0cb1440339c1a0aac712402f805e0f6c48f8089018202d47a6803315d6317a019c3db016a3d346b38d650112055412f87590eaa1d445e48ff328263afc4a58033204222743ec8feb082e20ac7f48a1b0a361ee421a8a37026a36f205ac0b5018302241ed83d71ae62c846b887590ded02d60178b07011200bc0aa83db123e02d462f876d018205b446d815b0ea2068446890b90646006c71e818d026a4fc414941a181121db40b688db005e06847a08375186106863a887550eb202f4044802f02aa097c14f8c1b1f92227475c86330dbe105c0198fc10fae146c44a86f482db40cc7b890df053e3f1a060c08907b6252c355816d0eb21d44350954b01820b846bc8d7b0b7d03061ed8155051602244a586ab046a0f5c84190170d7e195c0b6875920c64fc42df40b5811205541ed83d72c7602d485e824f21720ca414494f10c2a186c37385590182252c34990170eb21afc0b6cfb91d5103062ac8039026a53ec0d040b582aa0f6c05a8e3d026a) (ReplayFast.packedGroup 6 0xa7c7f246a58d4a3e9c1598f408d4b0a9c1508f4c8d2b175c3a286fd0ebd1a4e6da8c528d231dec55c46598732340c6708abb0196280a31dd3ad14a918ce375894e8af707340c28be703ad15be00e8d828aa3177423381d30e822052297c52f1ac60ae468b452f85460a84690452d9f5614b429782a31f5d14be2968fd3057238ca296c2bb057a0a9471544ad8036003406e440d887e02220f6c00f004205f20c6c16f23e2428cabb415b82b61032096cb07031a04b44f48a84825b04b4583818d03da30c40e984ad005e0e145428c57141e2d942e380c50ef6078c62e87bb21864bcc02684c98766126a0f6cc31160e0634256812d005e2a144f481ed06261f243de880d03a61d041c28c5716ca171c1d7850f03c60e040b280bd052a4c540f3843e83db0e140178c31025a12b4583818d150a27a40e98c5716ca0ebc979877b009a07b462e85370e32567c89a92131bde31420dac1bb2b8a06d2256c5a118bd128600a800902f9126e2c591a3032e44d4447961088df0d3405881aa88d702c4a2b446382de172ca3f91f088a33f7c7ae82b7202511060b78167152d106607d8462881b49747a643eb849e2faa1a7c57f01810be60cb90bd049e0576a78836b02ba4c820f3c24329da3fb20cdd18b0e6d06360d28c3103a604b4017838503ce44f40c682f907aa47bc1678883069e05e42e581691116078474f8ea70dd61eec3b690c316d24bcc164819b184d0be60c6829503ce1c9c0d28c3103a604b40178385081a05e417c85cb02d2222c0f08e970f7e215402b863108323a441f586b11d32097c36f83e505361bcc16e82e51b32226c7498ea721d6508220cc2b5056e377c86f8ea4881b1aac28885d72352485493191332bb2122435483799a7e16fa17ccb610b4231543a082f9075e29c41d98c1e831b00bc0f3818d06f210fc337926329c246a48388e951d2e0a8c6ef4379831a00bc0f3913d034a30c40e9812d070a47bc4418179069e05a44458e951bbe1bac15487352c3a3a421a7cb61189e31540c283af20ea308a0c6c02f004e079c0d2888302f206348388ea4831b06940f3888302f202f4017913d025a30c43aa93b9082e0d3c1ea8c510ea202f40e9802f0a16172c0b481d71a5634b474f8e951a5e1eec833837906ea205474c8465031a076c949434f869e05a47798e97053e3a521a7cb61069e313a1a6c02707060d3478843f7807203721c1c0271e0d0d3614f8ef485f31d0496e83af0f923c34406838105460a9414f93c083cf04b40f38b6483fb0c3c48941e78b4230c4017838518be0ebc6ca8c5d0ef6070662b928d18a106ae0d586591dea0ad470241ab9dd2557c6fc412d877204b20cec02f07c904b601783e5025a30c4017830f035606742e9881d25a6153434482010b7a52b477d8ba4833b00bc0d5830f077a2e8c0ce89c90d620a74a738efa833b00bc0cc81ab17d606720d5c02f03320b4c1649441033b0c8cae8412d825a0ef4618802f110606ac1ea803f061e07041698205288215342af819d28621cea0e0c19917d60c8c0e0804d075a3c7201fc2c9007d07060bc8b0b151231540b48e991d2a0dd474f41ab805e571a096c02f025a05561dc815480673d440194155a2722f8401d819303320814ae5817d00b204bc8d487010e6a0a1c2289424825b064c4f483bd005e0e141dc921b033208142d581cb2b9204b44ae8b0918b24e4408080fb142231340e080c509c605520b6cc21184e1dec612412da926257a025c3b9244900be1c2891f00960d2c256816d025a082c10a802f011206ac61a8c2d16be28242e5906d039a56a20d5c12d041600bc5b2804b069612b40e9891f025a00bc044821513d20e1497987c90f7a06ac62d8979142506ae02592f30f921ef41a584ad03a604b40178089042a27a40b683850e2206ac6e085cb189d06ae2e381e3018a283a017c089035604b410a820b13d205b4025834b095a247c1c2802f196a079c5bc906d039a1f243de920903c6171c65241e7818a079c51b89ed02de3722017c1ab005e012c1a590c912a106ae096820b0096247c0d58cb507562e6a0d5c04b025a082c0d0c3ad07622de2096c16d00960d2c25683c9070a11040d085df0e2206ac0fe8189025a0eb41d88c2d16be142c0b4856b041e084c5048c2f018a07743dd87bf0f7a21748c6887308323c040d4894118ce4d9c619806918562e8426b8460825b07f40d581a102da05e41e4844100960d2c256802f07b60f5c1c28ecb025a05a4616874103a629c41c08b611022083c10987c3146e25e4627429b807a5124117c8a90e6907f60d581a1079205b4220804b069612b401783db07ae0e1453e8a810e820eb42e5812d03a629c41c08a591022083c3e19539139906ae0d0816d02f20f24220804b069612b401790c907b60f5c0d581fd1ce22ada0fec04b069612b40b683d707b600bc86483c9088205e40d08a9b0357059c7658ec70eda0d347698eb305c2103475c41a182da05e4025834b095a00bc8648239123e0f5c1c28c5f08de068454f8cab2446277c7658ec70dd632dc1a6873525323aca0d0c91f00960d2c256816d18be11bc0bc802f219223620b6c04b069612b401792630472247c1c291a9035e03042b1857f0af605b462f81a1153e32c464b81670312171c5028531041e28920d0c31b03422b040b38a731102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162c38a808b0e6e0a24118960892a348849044749a5121d22438c5870e6503de07b91608e9351844388a5f0e924572438d15d073a3c3c026946515091fbe27e909e8fbb4b84026474987822de4349cc6d0099163e38a83c10ef21b64035963b0e910cbe2ee8577270e138420d87af108e4f2c50041c183120e9c8f9406d99fe020c65f869303820cbc2c7806d171d163e1978cff010632fc0e0858f0d271df4680458f997e07342e992e12bce013451b83a5181e27b41819258880b074c1c581e286af11b499586d10dae1fbc310907d080907060e08cff06ae1df4680874322320134653839f078a31449e391b886af070455b8cff065e174c0418b8f039a06143be8d010d260134386858f074a1f2c861918d100e205c3ee835700d2092c4168ccf07ba01dc5e3829105fa2d5c1e9482da1e24b4a349ccff0efa4b84680467f82024efc847432f838233fc3c08cf88383020c65f412184c23de2041cb390242020c4d289a713d20ef467c804b13cd020e0e08cdf02420f2434987650cfe28dc6538b8f075e27a467c89e7105a020c1978c50905b329c2648c51005e0e3c4f8467f8d261d9409081c119be27a46538cf913ce254450587c90f7a19fc60746938b423402348c4db19f104860908b3881db031c2e68467258a03b232cc03908bd048634881210426174c9699281038219644da85028cb323fc40e44418f9a1ea408e4121905a1a442e981c119be04843498a9716ea327432c81852a0a28dc647857500e630b422090a08d272adc0908691038219642d08b8f030a28dc66f8d01075e275c5eb46598ba6368c6764121994e2adc41681c119be048451b85a11a021d0443841218382337c34885d30242168432c8693171d19665c88c550cb202224dac213077204049bc491d871e43e2438c5cd10e22e3a416c1cd03a62dd2373c39901110ffea268504800f001c316882d07fd1a4659c8ca7156e247434881c119be1b9c504895f041e28dc2748a4718a11b9e48e81c119be26d43738a59073a284c1d5808718fd26d60e08cdf076e17346288b8f071e43e4680491d8382337c2e68691156a329448e83bd19fa289465283bd19fa257c1078a37189e0e3c50d491d956a070466f85cd171a247463c92f30f921ef48e98c4e92eb169c2dc875e923b2ad40e08cdf076e33f4349d2dd0f921ef433f80888d231a4c3488ca519521dec4ba4693923a26d2348c1c119be287c5268691077a021c1ce8a590d262a3252cc5cd0dce4e2c3e487bd23a63142526ca1f156a31e462781670fe62a3c67e83bd1719287e67c83b713cd19fe0e9867e93e30ecc81141c188ee27c40e0893b19f1070655b8b39143e11dc4f88179110a0702522c3b907c1287e50f908b199e287c109821b148a13bc2368fb1125215242b190b301c2168455b8b8f146e01cc0c28a4d14b2329c45cc1d50e820ebc45c4a598e1633fa526cda11955291650f821b146e084c55b8ced127a2e3a51ec0e50836138499c4a2598f21fcc6274a1f88ee27c467c4a1d8626281250dc1d30fe6381c63c8949178928660ee92030245284e1d683af16d927c63568b38936b168459e46ad8d5a26d44ea928913e126d666f86ad13aa17644f885e70e863b9c1cd875f134a5822356c9b5194e1ab466f4951842a1322356c5a113ce1ab45c7815584160552356c9e70b16284c0cb83b329461c645029611234643dc1b5895121a61b8c12c82d5004641f431092430d59284e62889e70b8e013490e92f306361f243de8a13146e27f40444a13842a3c52508c80b234d28360898f08941701349798b8e93fb074c53b49b5994e27f44da8a0a93fb329c66f8a0b156e31445238a05062628dc4fe84eb2b2a333a502c3b31409282e55b8a09809a501c62849b5956e27543a1911918a227c44ea915d073a26d24f3c9e71a011a4e5408ab9077a4e0c52e46918bd61a443498c7d280e4e72348c69115752816489802f07bd27f62718cec93e332fc3c08cfe93db0e5c1ca8bd893ab275468049eb89aa01aa4f3c77b19fd2786062808893af059c62840d181a248aa4eac77f197d273606281dc936b32fc5c78b3912f30e5412a49758b4232aa4afc19f076a1c641b595c3040925460cb9008878758241e140d3839a059c069493982e63fb248fc07323fe048a203c587012903fe07f840711e300f457f48e195fa29fc61c8c3d186e30ec0b492768faf2a8488f8a4c8e4b44c43ae42b9a3d63f1457b82a91edd0ace25693e8854f0a9c15c82b3056a399a15cce4120010a9e7c08f5b0572387a150c8e105420a9c3eb42a185423de2370c6e10e4923be10a931491b738dc9f748b59cda0cdc726489da20a22a43ae48958012004c06e4881826a0f9a43bc6270e5219c242ec745064d20ae6dd8fd51027555c7c447d99b1e3994aab8e2280c309e432e8060854323841508f528faf3f3c14f8ff886e33bbc782829f1e150aee1f783f1099a01aa157cf4306e20abc15082bb1e910abe7ab82af1e790dc67a1937505820dc2296c52d01110b163eb82c51c720aec72b42c5858a0ae47f747d79fca393c15e902a8f7302c486f872b8d521d8238ed4cf16de2ddc1d68b968def0c6c78a43f781620fda37ad18b0e751a1634282468dd304b404446e796da2d84a038b748dbb0b941ef43318b920cc2364ca9515251a963528f671f7a) (ReplayFast.packedGroup 6 0xdfc36f87bf10aa22c42e5856b0a3e18c42ef86f303fe226c38787910ede0a643288183238d018e3a4819f077e24fc031805507d2172c2858cb7158e290c0e9838b14de222c3dd86eb0b02336c03992388b03174c2c0867f2116589467b8ce909ae119c335930d0bdd24fe1f485d32bce0fa402a87490bfe100e20185ed14162b0a201c05500c632dc563840317391d2602a87488cab1db41e9453799e614dc49484f324521954673478b80aa018c685477986060222335c5dd26450fa6031805507d119561fa8cd68bdb0e8c1d48b7a87d30f243e943cd82d20f321aac39b0ec10c760838e4e83a3032c51641cf858637f20e4c0c720d5070e2738075126d06c61c5922128d9052e1ca85cb07a6206440d87bd21524634537920903ba109402b91ad034e25ec0e786f1030e0fa2061c5d92651015603185cb0a1607242f18583293e01548fb913f0ef2177c061804d032e42d491886eb06ce0e740e1814b072a25445bc8a6503a61d044a787bb0ace20545c084f909e62e1c2338b8a829719ac26b8b6518620e2c4f38165038a01a422a8c430ace395462284ef189656444179216818727c4061816f072a298c04440c38b962d94512808880ab44f42e985830792171402a821d105a17b43f780c3072a052c0e68a5d154a46ec556414b96f22e040a58b8681872a1449f8b6480ab171428c8179293e135c2c185e30b96230450c8055009a1c641df8949033e030c0d881d307161d041d191751a621eec2b0880b06fe0c648e841b1953630c45d783951c0e0c140d840c38b8a14640bc83c9141e28841ca83a307363b5a02aca4d00aa39c46368a8480ab0e9c38885df0b8a2a6c4bd897f186215ac96f8189264a0e543d787b1231a200c3de881b06aa56e490481dd07f20c7432a805503a2030c182878b0499298e4fd83030f7a20641fc4a1991821714a4f84d7158a317c520839514c601344a48bd3060a01c44f08a18949b27446368a208ef32e6c62f81cd072a5194904804d0f7642d486186eb112e14dc2b381eb19b213cc5aa45c582de05a454241c980c617140e487790efe2e4c62b83a9072a29323bccd071736317c2b281cd072a51944368896839317140e4877f18ae0e5453443f9874e0f4a0e4c5c50b960f246838c5f0aca05bc1ca8cb5129e45d437587bb0f7e42d4401880b0ffa013418d83f9073e07241a883410e7e098452c8bd319d2193c4ff8a408b8b17142f6877f172624fc55e45ed958a2e6c2f68c5e8b8b14640bc85cb079217143bf8abd195a315c4eb81690ad6074c3a083a323a639c48ea87bb0f7a01342a0880b116220641df87790ede0e041e98e9f0d7e0a5417e81f505ed17162e583c91a0e2b1462f8cb50aca474c5239407129e475428f92390f7a01343758181086a21cc38c877919b216dc2de858724762964aee85c519d129a60c98cad18ae074c3a083a31ce2482402687bb0e320efc405919694cb172c5bc8b6502de45d20d8c0710396069c0d8820694c705a496f88bba2de27ea1fcc38b11750d9e91881970e320d9c1b590b9049e096422283f8879b3c3c1e68a5d839a172c0f087bf231a15ac9034a5b8dd62d22526d46510da254250dc4ef250527ee5ab89cd01110fa603983e890db27ec0264779877e57f2319c73721621cea2f6c1cd0ad60e5450d44e58e22177c836818f217d018e9708a4d14b6018c3bc84e523ee2e62272c0630c6629341ca8a5d02de13943a183c9173232cc43689e70dd62962272ca5d00c618cc526839502de15943a187790b960f245cc8cb328ca143c1d0894f009a1eec3df87bd18461baca84884710aa21cc29f8a590d7e48a42f68ce725ea0fcc26b84e519e6335c20e947a94b75194026463394b629742b28a4d0e86018c1e4886d196618cc52c4a5d80c6341252dc8d70ef129662ec922c949b018c62e4a25839a41e48928df4943f159caa1486d947e32cc67381d3071613a406394768d6721b43594a1b8d9a45bc9044a13a4022f42504c1cd17311de6504806315861de41ce8a0b9e1e2e623bcd1cb0ef108a61138228941348f43bcc0630e9332cc0268c6d1585180674e8f290a363cca2c7c7790eee157caf544df878a0bda076c4dd01d90f0e00a8191251d052e0e991ba80c71d2426f814b00c6073438a87430ee6163c36c804d28ca30c4625838b190e28f4622908b1885018e031892312420f0a0a5c0630e2a1d0c8ae8773073a1afc0a5804d216a1bac89f81c393de283c1ca8950829727c48c9821703864e340a5907928ca1f346228c4b0c02310a0a5cb65170e2e2c5c0816f029525460e692092292225a2d2c6d900d64592031c58b0e2a179c0c980632c3246dc2d28561088a47ea26fc3c909be2544944822322ba4c4c1ce83c10db201344f88a0916ca58b40b795e2941351944278c4a93e327bca328a0e934b4614988495198ae4a244f88b929177074c1cf895089bf1d2450488bb22ba0f048ae839d2626172c02686d905b20bbc4d28a0b039a41e40c794650f9205fc6188c4b0f7a135c26f8405188602f4046814c941701342e58b7916ca58b45a581d3071605bca3689510f761efc40187fd22a20d42504c74911ae2e4c62b89f1a8ca518402648bb8e86518c37f864f0b161c5439d88bb262d279e0e685cb03c2555489d49d787160e5461749a5a6261b64035915d05d6)) (q (ReplayFast.packedGroup 6 0x422c494923d09ae33cc51f809d241a32cc56185270982335c0e9807306fd130668583a31965111e0d8811f0b9e15e404e83c90be24a343f7892909ae2e6410e851f12d233ca0e1c1970e420f0485641b1813a047c0e1923d19ce173c8db85ff0a6e13042238cf3013a047c2bc85cf0be2135c6858467018e173404e8cb31586317429381d307461d0420287bb0362461c423866b021a52ea29bc5cf236e15e447383bf033e040433f8fd72102209c67d90d30e0a1bf431086d123a211ca223c09d147d0dfe8c381a70b261ebc3d8918d108e1ef440d929b03ba04241e941c389824b8404e811f088e0f24946821d0b9e342c04e811f0a3e2e640e685e10bda339c65985cd190e45cc3a08cf30f761f04a8290c3101622c43d48cd72952452c1bf80e10a76150418c88150ede119435f84d50ab6517c50981c317a114d640c881f0f7a210c96881dc888f047c2e795e7013a111c04e92e11a1602746738b9915861734af485279586059c62e451f914228fa211c5e50e46108a08fc09d0792047c3e944c1813a111e1ca8c5c87f30fbc1f889ea823f015404e806d023e15fc65983f918b9104e3e587092c150fe604e8d0500aa01b43a190c10bae26e446993b5014e0f045cc804d031e41e4b0a87cb02ca201c8bf90770dfa1c242d29260874f1d0ca848721032e15fc860851124761b4c37e8412823f02741e487d3023e027490683a70b8e2e6465983a1158656dc62e43a780aa027403689b1135e2afc5ca8caf18b2059c54793b50782320a1b3d4070099047e04e83c90fa6015404e806d078a234c4dc93b4814f0f149da409d813a0e9c08f8367014d0f0e2e68c02874b1c0485a43678e0242d438087190b060f24880948d00924a349338733043a13f493740a7874e047c04e805506ce0e9402690792186205c60c80a70786477c4ac89c1072a0fe21e1c7790b9e579c46691de874b248449191de86cf220c08f435b811e41ca08fc3a70b06178c04e8055293e174c08f83a5227e28dc5c781cd18a20e54970844706b60d9c676892919be1734063965686cf03946d2435ba16a1be4918947329461c641828367178e517c25f93090cee42e4869911706b61d1c1e184c10b7d111e1d083a919550e962e983c9088e20b45c781cd156e3144667818502ce0e54293411f874e027402a83a5227e28dc5c7804d13da527c26b858310a6337c4948ced023e303a1d2c3a70ba6027402a83c9105a2e3c0268ab7199e0e942ba955918a1111e2e085cd0bea17c486c8cde888740dc7b48335201d0f1e79b8ef1066a3c5a1d3c055074e567c1e48cf928c227521d3c055013a0e9c90a8165014e0f1c3bf804d1736585462f43c7814e48541e48b93078e110c0268c5718ee32b2221d17718b632146048cb0874f0f241d389d519f10e9e98986bf074e1ab45c78c51009a063c83c87cb0f9a201c42686d9194e33b483b869124bd0e9e8ae839d074e162c4d189a117f90e9e1d38b8f18a225e455b43a782f20f241108c4f110a2ad2104c0711b5103ee39b87350e2e1a1a04ec055013a03ec10491f711050d2e3f9804c84134a2451b91f7293e160c2f482090e32067c4a483bf02f2340465383a3156e31445e3816700e234c42238d9e8413340455b8ca7009a1fcc62841ff901648ba0e4c20d2519056666c80c70fb503ee04e805502b21dfc07d81c919f21c0492341c98792089c4418c4f156a05e444240fb9472275c4d1834b19f248548bb8883195a48540b28c57135648bc18d81ff01f620443e181dd021239fa0acc09d00aa056438080a71106082492385c7242a05949ef8cb522ea0e7c3dd87c10f7a202c4208873104246a41f98c5f19b2469cad0859d039233a2104c159014e341a0ffc39f07a606c440b8595142105661e4928913aa33f207dc17102e603ea04ec8c1013903ae108928c813b027402a80eb02b21dfc0ff92152352059438085e9157a064c327820921a2454c28f91f5184107fe3bf9215069645dc1d391a907da220c0c9864f041205c4868915303fe32b2209ca591d4107fe5e68c57135648bc18d91c3101e3bac6d3880704c60d420acc055013a03ac0d2888281d71dfc67c409d918207fc02a83c9251203ac0ac85d70e02220c104809d0b7a48b20acc3c913a903ae4d485e919fa26cc6728701242a17340b28cb1071645d43dd87bd100620640ac81930c9e082462d8171216a2f3c8a980eb238632148bb839d06360f4c1a882671b4d056667285cd242a05948ba87bf231a1eec40191a900921c042eb857d0a222b0462d93c30a6a056464287190e661c0c22184128a6b0e7c29a451fa94651cc44c4403809a32b463d8c5687d3133c03541ff80aa255423b85e907924a240ff88ab0baa1c044d48a590b7a0fa4104809c87d31d1c90a87010afa14449e192b102b2490c8c5926b0e650a668be868683ff1ab467e414b818e4d02055c38b190d018e1df8ed680ab0fa402a85cb127e018c2c291f72c4a282426b878b0bda32cc5cc8a3f071631740b792090f761efc861959110aa14dc8a5406380aa100c3a4834b127e01542e58519077e018c65989b713762b0c51f81d307161d041d181690ad629bc5a887bb101622c41c080ab03fe052c8ea8e0702f20c0c50985412472093c3b7822d1d6907fe5a883a30e82074c1c58a6f0f76202c1c086991116) (q (ReplayFast.packedGroup 6 0x3ca0acc06f141d047e036806f079a2a12053c1af01c6047c03780a6823f001c04e806d023e4b84349806f1509047e0378c3081c701bc62f40ab88e24c6a037c007013a01bc2f6806c80df174c055806f23ee0562055c055000e027403685690b9605bc377839526fe0c644ef823902f2406c7648ed50eaa0224161883680df0154003809d00da05bc8f8885b0f8a27ea003c0550efa001c2e780e32bce01bc08f9505211630c45078c450156312a08fc5cf000e01bcaf38a0f0af2173c003806f0be201541e480e32bce073461880f3023e256c4ac8c5f074e140a08fc0550af201bc07181cd186203cc1c58c4510a60132079c9291886317c62587432c5e28f4390804c81c701bc00380a7a3ee2d92037c0550efa015400385cf00de579c05380e32116060c3ee839501e60152071c0a7000e173c03795e7072a047c52040a780aa001c2e7806f2bce029c07181838da62882071c5790b9e17c43a180072bce1444071818328e2542426185028307038c1ca8055009a03ce9c188531931038e00385790a22178c49480e303860132071c0550e1a4e0c83c818f19422cb464940a7800e173caf386df00aa029c674800701c6065c03781cd072a15e42e78511013a321c8b987bb0f7e430c4198cb519b233d41d094a9229615cc2738423088e14fc17e8305021a17d45e9843d049e0fcc85d81b90a51029e00385cf00de579c2bc80a7196a336449480550ae60e840e681e9072a33d45aa84e1083652a40f88da52b2225943e687bd101a20bc426945b01e616742c984690702078c3f68113242d038e02a806f196a4e0c026406f81c6001c2e7806f02b3579c4f740e38b9e038ca82800701c6422c1ca85790b9e07245c58b8716f22e6c2e680c709ba101494f87bf0f821bac3fe8841257e0fcc294816520de1f72071c055072a001c2bc85cf013a0f24071892900de248c5c38b8116f22e6c49085cd018e1d0c1ee8405074e3a843dd87bf0f7a0134b1686eb10061ff441e8819073e0d441a1872d07a6092c11c90a71695038e08280070792038c0e4850317b9038e03580070b9e0f248db85790b9e2e6c49087432182296437e85a50ee61c7c83e8354814f001c8c986de80df0724003c5cf079205644168007180e2564053400782b2173c1e4882d0b9e056477b805509661b44037877d000d01be3688167247a1bcc0268237256223644be400782ce01542bb8395085615e42e78519138626fc6748a41196a173406381d323a647548c387bb0f8214fc0c1818700de211c42085f12a0a135c67a84672a4a546c24380e3000d05660ac81fb00aa15dc25985790b9e02741e48c4307862d940d78c5f0e8644ac1ee85f1218208740a38c3107420dcc5d58ba502ca4bec1be43c382b212cc4138c07014f029c38441598d5a0e540fd816700aa12cc0ac877d078505660ac86ad03f601542bb84b30af2173c2f884f70e861a64026950923961afc1ce9559170e2e045c58b790b9a54bc98e43c380aa15dc5cd8ce9039a0f0a0acc6ad03f612cc2bc80550792087489581588d5b15e435681fb00aa12cc41386f302b31df40ac46f3980e029a0acc39502ce33a40ac8a4083f72a140d781fb00aa297c5628a9b0da74e0c3ee41fb8af207ec356c211235507ee2598827180e15e42e785110d5a1d0c89585f12182140c8df86fd0da61dcc3bb855b236207dc0fd887c896715e43f783c90af212cc37946df835e2902259c7030dbe12cc60388cd014d1c0e02a84b30dbe1df452046dfa11615e41e481050de61b7c91e87030e1306bc62f47038dbe1c0c91e81670e1201cc45d81a68e1306bc66c47038dbe48f435646df8dbe15e41e481050de708748d546df980e15e449486d10dbe013434c8959014d1a660c480550e1a15dc53987af100641dc650869919251b7e02a85770efa013462f94b919ea1a6466c46d1980e1ab447180a68d5b01543be8ac48d331774499469195e23bfa33fc5d923b913f61dc84fc8cd711fc8d0464b8e264652301c1251b89015e2e580568bdb54b402a45c181062c8a2cac045104516063c08054813b1c9c04e453b88ee1eaa29bc3ab18e514d62c4963c882b180c20a45278e02587a225c5d70895147e2bb8a0089fb10843d9441394ea1d72205c64b25590dfe5f7962b021a253210bd069081506c62588ff4835f1df402a411fa11654146748c8719e9034e93181ae80ab015404e806d023e4a3404e851f01a606c4106920d1966104c10b837f19cd104e04e8b9920f21f244068d0b245e317210bc11f0af224a4845809d0a3e034c94681b1041a28246598743013a2e6466b8cf318ba063c83c8413147906c628f809d03622b0c6858cb30fe631720d8c1b1013a0f240698105023e4a3410e857911ce147c10b83c5278e13f210bc0d3020a0f2408f928d043a15e4473809d042d13f61e280a71812257210bc983014d034e08f928d013a085c08f928d013a13f40698211147d034e04e920d023e0f2404e851f2522173c41681b1240a14d406985cd0a6e149c8944537813a29845c1897116cd034e04e8b89155e33240698c468a6b2a7464d8c3312222dea27ec11f24ce027427e8a3e8a3f06c402644c1878a3e62223c0c70b9a14d41e94217842e28fa1bfc1b1013a01344298b988363015404e806d0362047c2e78579013a111c2ff85f1236e) (ReplayFast.packedGroup 6 0x19ce00082790c82041406b90e10ce51a3693087d28ce7370c72782c5205a52547c980292aae5474067455d8aba0432335d4e90fa5130e727902b09864092329cd8f022e371a320c0d70a5a279431a810c8c5f01ac9dd410d821a363c0848d968613592c6c7410d821a044c6ee43058226375a06bc309009e0c24000804327a6035c90f89e505ea0bdc13b8ae5060a2c941d983b900ce2b5484c8b3501ca3a021f1d13123161cec2a48668812f025c04d858b11590c2600080db06120ddc1f1862981522b92229c77b168d0f8e12f83e288031e043be8b3f080a2d1a1f1cf1b024e00da184c0db00020ddc000945304f23c6c09382f4860f40b48158f931d02409c34781b084e709cc1338f9e85ff28e451f877b148109b608c8f2a8483152439940059b76375c6db83070fea1fc426587e700090696874955681d304346d540a9a05209cc6e140379b863a0481580a91f7900067f280011b22022401b81a50cd609840748d910072113c87241a58002022401b824105fe1b446c890e505be57bc09c81a52b0e09b459a8e7509623de2120cd9100d20bfc36890e5048204d4777826104da0694335426d84de0adc82c41a59b2204d4a1682dd169e0f8ca64876d198903a609a8eee81bb03746d782731ef50376137826d1ba500de7b3800104da370a015c83904da09846db4001805600047ff8dbf006e03a47fc80dd034903a66c88d8921c900de6c8803921ca4f4c001c1351e15000601580370002000c04486d101d23de406e958708a639d2074c0890da200ac01b800100060adc82a80dd2b0e114c33940dd8c063642001c0dd0111000601590e51b22000412080dd026a3bbc15b8f2e800300ac6c890e5000236bc027939e800300046c88003009f04d478d40039b2200e43204001806e00ac6e88dd51bae013c6cb811109620c243fa87f1219a1e746448001000603a2027c02b1baa375c02786291b6d013e317868f009e322400086b327cd00de8168d910056439401b84011b1236ba200cd9121ca0adc6c48dd4806f3644200849508ee439401b8f7d1eee1a3c31686b511121e3c87587f71a4e3dd41718e7527e60b7479d40378802364424a847720561a6444690cd006e409231ac07f0abb2c941e782e3204510060158d91080204f409c8daa880300ac8728d91048302249e9803901bb36bc15b8dd4809f1a3c3ea402b9b22037401586931ff23ffc0278f0b024e069673e958708a5013e23b8f4f1ffa3ffc347804f034a3ff434790e505be194c7c641a59ffe3fe473e810f0ce6561ca1f402b80563f92027c62f219e1572015c0dd01121b443468f670112364424a847700560adc3399051009e043431a86ad1f42555c12087df0fc620943cb840100f214640d2816b02f23b72356cd9101120adc356810d0112439416e8b4f07be0f3c4f1468d81121b44872868d1efa0b7c34786531e751a3604486d121ca0adc16f8fa10112364405886530d1a0a7234cc62f284d00b621b802c81bb364434c90e501621a4c7fc8ffd01ba2cbc02284791fed1b7e08c810d1d111b4e09383e68da3417415b8f7e8ca7194c17194210fc22d3a363c6530d8e5082359c6b30fbd1a6634c86938d263d9a335c66b1e751b16921915a8d5b04f4797469993b63c2a349c089056e40aa339ce7d056e3a32335cf8d056e3e82320d3d321c918a616f90e48be319cc85b45ed88aa12ca2eac2eb0fd100b60168629205e4e9c9fb447188aa11c22cec039027250da2c0c9f5145d15a632187ce898700c415e847f0cd6435c06744b38cae0a148f24471828a1422234c64125b5114e2588b34888f0324597442393ca2ca40398a52880b174ca5f440382d615ac22943eb80724aba1cbc467072d0f4e1f583d3140e33121f5cb7f17360e8c5bc43d387520ebc64643cd9bbe380428d8e0887873a5c74882b71d490e9e4e484888743001c661439f804e3a920e4c0730aea20cc8c681c8872f17843d687c910924bda1cac0271e5d0e2e76e82b7057a0a9475795a71d76010c05894b28703393c7b382a91f79073e79781cf1ddd0dce01c896c86ab034c2bc85cf24ce4a343f7813d028e085a1a8c2b515910d264b78243008e06fa1a1c23b0691092e65c83f5197508e67bf8e6505523f5210bca79250e553c86d41fb9156149a0f8c02f2279078eae6820483a3144410b41c9a54a25020d7c3b904260f8a02ac3b907d5001e5ab800700aa06941e481af03d208841e4839b1e35070e3918df683731c8c8a041af8b02001c1e481c303721d0c1cd8b93078a44640d741c3800e275a053c26f1ddd01562c0805480df36fc7fc84351fed015602a92e103710156037804d00aa001c656938318ad01be003806f172502766df81071cf901be2c0806f0372027446b800714710276037808903721d0c06288d7072e17a4003809d07920e6c053857f01e6393a053c06d014e315a0dcc09d0792001c3e941afa78e100a0c3c69700a2060e329824d0fca1b120acc603015a2fc4144411f818a0742079c0db0baa4f72053c055072a406a037c0550f022af4003c007013a029c2e9806f2bce047a037c0550efa01ba071c5cb0b9a337a037c15900de4b84071406f814e07a40378b5d009a029c03790790f921ef407985cd018e101461840f3814e01540e6806f000e02740368c31188a3c3c8458a850b0a)))) (q (q (ReplayFast.packedGroup 6 0x3f607e81450d6e1cc23dcc71706a51de601e94c08c5f35b46b5862e8e63051407e8001000e1cbe5dc87098b42575a35bc001000e2ee45e6875d0e021bac5d28bc707ce05bc2b286b7041e44ec0e68b4a8d6f00043ae8ba50dd61c045e685c70d6e02f447d80cf1b211ade3ae87010dd607745e342c58d1e1db40c1426984d240a204bc72f0e62025a130c2611e9d025e8f3809684cf438c13482671ba505167c982c501fa051420e462f8d6e3c2a20ecfe504ce370a162cf9301fa3d9c130c2611fc90996015862f1e9d073e02882c4828b00f4a60875c81fb03f42d0814481fb38c43dc89250ef20514044870901fa17643b082cf0d520c4c1658f470eee1db40e7426389aa141a0e7cbd314822d1c0628e1304ca098c40b8dc281fb02243dc89250ef2073c16685090a0a0b3c20e80fd08e60a72444c5ad24d5221623c887c8ef338c43bc487d99ce338c3bd8ce88ef302243dc887d0eee249416782cd1e8e1de43b68bd30e1e1b7c8138a6b10d2272a43ec14510a70f6478d45a98b524b3a0a2ce3102891fde0038a528fcb33a465d877f19c5051e0a387e4828b1ee418b883d0fee17643b085b9028a12923fbc7f710922cba426c66b0f561ad2424c00719751eae13581410f5504be09786de90870b2c93c48238b7212923dcc8430626208c06d85d90f71210e18b813b026e209c40c87e4907b2ee40038ae4907333040038b3e83bb2e945728bcd02de172c2b281dd21461482413c6fb106e1ad641386b4906f4c4c16c915c8df71bec413c0071771208e40c881f8fce022240cd4510eb910de06d84770c064cbc135879d008a10da40bc4552be905160a381450fc91ff6701873b0b0e026a3fbc70f0dbe11c4493847889870b5416984c307fd1fc609b803929691f9e7de902b05563d9a3eec7dd1ba11f9677e8dab04c63bba3d9c9ab13221dfc4e046df9f26370c1318f668be33e8c7bf82631bad11868fd8460886f1ecc36f86fd0c56193421b85f08e1f1c3c81447e19cea098c73b47dd9ef2098c7ce47db9efe0aac7ea47d59ba2363c0858d968f9f36dc6ea8dd71b2e3734347876d00a6060a3cdc79b1b5d1bf637e9050886710cc21a8dd284cb384c1328e608c5718943158f7c8f671cb482c47ab9dde3bf41328f2c8d2704ec349479d9b5e37543cdc2ab1b751c3e3878f928f231bd482a478f9ece40a41388dc28f173f2c7ba82ab20951c3e1328f6688f311e482a870f1cc509ae13590c68ef33a346ee82c31ce91dde7ba904b0586396a0e7c147039d1c263848fa081e355ec16880f104b91b7e36f8fa08e5b3dec1558fd084d71cb4132826b1b5d1dce1358dc28e933a34399ce75055639e2396cf7b1ba6098c7cf4725a09e373c1358f9a8e1f11ec82847099c460b0c79d4479aa3211f423c8e5c8e073e746db810f1ced1bf67bb82ab1f991bd67e782ab1ef11b7e79d82ab1f111ab61728f988ce30b847c68e7b0ce11a8e73e86711f1900060008fe48c5f098c6df409d813a38ea26dc277063d06be0878e7c80031b44000875d0c5e136c2e987610d4606bc37f8583121a1bd20d7c4db0ba61d843a1873f00021afc58f8b4708022d1438589e914a606bc56a83af26a21dba26dc62f0eba000448686df09b62b9435986ad0cc61a64a60803d0151136e317875d0dbe1c0459c8b070df21bfc59f890d0dd61b4437e94bf1e8a176459a8b2f09b65224acd8a528dfb18bc3ae86df0e022ce459f8001168e1dfc5928f1b07be0e7436e852d2afe0c7c1dc804d026a2c7c56a821f031e27940ea809102ff05fc2758b288df72ba456f46f3921e1dfc47e46b7837a06dc2b0462f80021d7431786b721ca4054296462f94d6000432b875d0da241fc36f85d32a0a18ba36fd42b0b421002368c231046a439235bc657121a1ab235acae715be1e0457146b39c624392356c2350d4e1c9204cc01300160262329c6fb2245046608c86528d331a6413082691ef51a6679d826f1f3d1a4e1ca8088863f0c7c1ef41198232044c72f46738dbe37440888d9681d303a473946499e7639d47bd88771f0119063bf9313168d18f64ca89c50efe26b22aec03d28b100060008fe4812710dc7fb40018002024c2ae80cf8bb21d7406787608abb0004049855d121a08c431e87350c8e17643b087472486094c1f1463d921a08c431e86770c5317649dd43078efe0c1a2aec09308022d142ae8b3f211624ec5948a530c522cd478d821b0426279431ac93d15a918a650d8549125115763bd8307968e035e2ec94be819f16e4a2895488127000406b8093060e033c31489e50aba2cbc01e8f1b04362cfc31a8b4529821cd231ac77b168e5254a5f86491f2118a61838b5b15c914de0c78536860f035c29686350002035c0678b2f04ee097ca4a92f9060d033e04980cf0c5115765978b2508021d74380931329ca4c1c59c8b47160e11fc3bf816b167e44fc52940cf8126035c29680cf286a0a42162c02900f5033e06b8001058a0414200875d0e024c1c06742c581ae14b42ae89e481270004a2482c480b7016c04981b707cd18b665d8cbf197249dc66044c38b4e16e43b042c58002035c320810509864344067ce4f058a370c816902b292a409401480cf0c5a1e6c3c786b688ff3b746f4847f1db1130e320810501ae19cc2158b2f1c9e40ac261847d2691100659284011689) (ReplayFast.packedGroup 6 0x1d0c3b080791b2217643ae8647000e014c1198995144e32ec0638dfd0982088a073c0bf00a601e42968001286a03a203cc0bf00a601e414080bf01ce014c0de827904ee058c0008007144e093438a85bb06a632e411383a11545093605f8053037a0004003875d0c8e2654021816300f2198c05e8233028a1b14a0c843700d906f603c80bf049a014a0b1c05300f2039c05f800105c2439413c84db01d3001c66085fb0fa501e607380e900f20eec9a9407981d2014c0738253017e08cca1a90e5008609e413b83e707be0ee4174821f07f201e439a83530b16191c2af81c50e023d64362407987f2039c0298277008602fc11982ff0eba191c3628629248602cc43e83ff00f219cca5240e980a6039c12980bf0002001c1198995144e058c16e82e921ca010c13b80e90eba089c11186470326137c3e987010d8a3d641af40e781ce02fc02982e10d6502a60548fe481cf206407380bf21ca50d402940dd81ba3d3c6df82711ff5058e0038cc10bf60692073c0bf0002001c4ca8bb921ca02c4029823301ce1e3c5d48d7500ba00e492281b717be088c01281bd0a2e058ca7c832b24621a32073c0bf0002001c4ca80530cba08cc07380da85030bac1ef427585d20f7a12ad18b06a5093617090e4835f19cc0d78dbe817f014c16480be821f125c3ea410d8cba261207ec31d1d0102fe05f8053124a09d471840f1807a227205fc0bf2055039e2ec8a32817f014c16a869300a602fc13a8818817f014c07e810f0466022406d87db01ce1e749b6805d04f61fc4301932b07f21ccc16880bf01e20432073c0890e5a02243ed868f01b611dc16882d30f16039c43f87a511261bf486a90b6821f014c16a810e8307060c6d5410f80a60b4c08741a5a4f21f4a087c69300a6069413d827505a2022406d83950f36088c073858f021d073e9188e0304b90696349831683074514796410f90721f4c26185fb060e2c92086d0890f1503f604494750fcd039e3ed87330dea561c087943e81af00244b540a1826e0c5a029cf9301ae0a046c8844f01fa039c02982850e6a191c08683e702860f7c047803d073a083c10a80010142438423c8aad19c62e1c12a8c4481cf043406b82811b22113c07e8053007a023c1f383df02861d7432380a10776039a050c0a10951039e870888480a7035c140852d089e0f7c17180528143208c03ccf910ec1014e07e80d7050214b4086844f07be053417284d7073a0414000800704be01e4184830b0fea132c0d280532bf6093203cc0011ad23ff46df8e3b1cfa3ffc050802900a2097c9f9868f0fc63fd40c187970f4212dc0e7807901ce15d448084e52afe32020d2cd97034a3a3a086c44f01ae0a04296807f1fca393c08680fd01ae1b442278281058a19046c8828507be1cd432383e7119e19f431583b9043e0d4c38b86288cfb03f406b844f0c820f7c1f380910c9b0ee410f4641889e035c07e82c507be0a0429682910cee19f434082e31b221b4404e88cf0c5218ae2848a2f21c211e2162c0d7050214b4227807f01ae0a0422782c51fca393c086c1091d010276086809c858b168417f4281850218ac1628039113918ae140844f01ae03f414290e5016200e41f3813501a90a0606b80fd0522266c140462581622fc2227c0d70002113c31280d71b2200043e987430ec217642eb9307000e32ec23c84d7107201b43ae86eb13ba001c3e987430ec2175c036816f187d113e06b8001089e189641c85fb8eba1bac0038701197e30fc2b2894f1919113e06b87d30e861d842eb800100da02f40038145086f32340e98463187d0c263fc830888031fe4200424d849a4172184c40106120af4aab905c8803363caab8e64874301cc6d5424d8bf60932162c0d7051603f20d7c1af1ff10a0607e80d7051103a60748f0a81af3e4c07e831101fa0c3c21b82cd01ad05161d0840081af035c41c8731086e0b3c04481451cc6031420086411649051607e8089086e0b2c16780d7028a097c1628625089e0a0435b444f8e6203f412f87cf00a21d2441482230b1e576a162ce8b00a60b1206bc437028a03f412f82cf0162113c5f88039059a0b2c3e7805101ae4164162d05b058a412221bd02b086e1ddc04444378c5605140568bf1086e0222315c14501fa1e44746830f04be3f4c82c864d218a1f7c412862b0502375406d8477216e41443d29055021e1cc2315d05900a6035e31580d68f2303f4187814501fa207c1408dc300a240a431280d784be20a406d80d72bb51dde72782b11f7905167c9902b028a02223a4cdfd020e39ca24bc4971cbe041c7444497822a043c6ee414581fa125c1418925059e051235bcf670586393a0a2c283050e0514028825f1e8e0b143bb82830596249224bc0fd092e0b3414187e6892f03f41418497059e1f9a24bc0fd04be0a1c35b813f1b86036c24b8f630e920144165902d058a408a3a4c05101fa0a0c12f88310e920f643c582c50fb51d261fc822305f60f143e986770cfa4eea35bc0fd05061adc16687e68d6f03f412f8283050e1adc40b82cf0f221d24087830f106204ec398481781fa097c14182870d6e222c028825f102e415c16282cb208d205e028825f102e3a3c16282cb1d09222e3c88749102f043c18783110e6327940038a268d6f37443ce82cf1bae1a3c0d882cd1b2d05166d782c31b1d)) (q (ReplayFast.packedGroup 6 0x99c028c2912bad00a6014830d006e02fc051802905ae0bd435a8743226e42ec18281311e3500a60518105017e1f4c17a86d3005201443e983c906160222028c0bf05ad00a601b80bf0fa6028c17a86d3020a3e347ff8dbf1c76014401482d728421f8c3cb83e700f604c418440a3844a0c34051422585e6028c3b2840104be02fc112838b0482044c6e14305a4c2156c2a5926308b50bce05180370002036c179849905750bce321823124c20bcc06d42ad860a3992051c0a3006e02fc17f82f508160224116c2ad1c9d028e01b80bf08020bd4205825f1f1a3ea47ff8dbf1c76028c11682ff018a50aa205c043265d100605f94e90fa60f2416b872e8743050c1f3427384e636da186c0bf03e908ae05182a30fd9001618680050fea132c1d08fa30456416a1d0d2bb10250c2e18587f509961f64151882a8613498c03742d7883a3e4a134c2691f250ab615181131b7504667c68fa91ffe36fc34b86c6822b04646df8e3b022a3fe2120ce651c4638ac0c38d8e844b08947c641339c76100471140bf84820c4c12080bf02660aec00080370c8608c43e982d727b102fe01b8241062600042b487d324c20c442a5855b16b234dc8688827017e1ae4239845f0e4a140472790270866331a120c037048206c418782ac85e71ae48d842ad800215a432182310fa649e493082d70e361c7c1fc907d0742043c1c5424180024ee401b41b1806e01169f58000806f06c402290e7006e0bd40928288844f0dc404442259f523ffc0c38dbe83eb0eec17941b1808a00dc17a815921cd011601b8311008905ee46788cd23824c241f140e9872a040a022c17b05ae49e40bd82d7006e022418780010fa60e540228239055a0cac3b680e917da06c42458309044a088c2ec87d30bd204040fa806b0b7e1d343d98240844b0a1c7278dc31f263d9c8ce8fbc8363141428481010d020c242d8822481d30c7468380e909d6138c66c932b2bb9011601b830f0fa605ec00080ad0362126428285092bbe03642628681008a19620d8c17b006e06c401b8603051d07de789905283630aec18787d3072a102c000417b82f620dc01b808903620ab40bd82fb061e0004113843701be122c21c82230bb217a40fb85bf0e9a1cd2120c6b90d7641f48c582410cd10ab66af82ad1a3d10e62ec848b0d02141c26a85490ab61cdc3a68e4b03ee088a21bc037061e02240d8817b07f200045f687b3063a043c143830723f61cd426983e32bba1ae426e87e4863b567451c4227811206c418440df87fe0e842d380de8363000418e81b081bf16e406f41b1836200dc0bd830f072a0fe40008437044e1ee4081443787f2102e33b8102836300dc12f8f311dfa3c140d88f2a872b1be4209417b85f600dc044830f0fa60f140bd839487431af434f83fe872b088c184438b944e28fc3c08a3882f70c3c3e983f90002498438d871f02073d8c83e80da806f040c0bd90e7006e0d7e36982f4820705ec08189f721ce000404480db21ce12641508bcd09d62f0c9958bba853f353c6b5829f1abd0c1e31f95fe82f700dc1898307006e022411c81030e1205ec18483d906561db45e9432b9eea3f2c1548e5a860f0004183831d893257da183c103204e09865e6923f13ee2f0c2759595177506c634b81b11ce5040e13090e70056093401b826121ce00ac097942f0b3a040a130c30704c10c2615f8dfc860f1b7c0a0c1411e350986387803704c21b7c989872707923c6c1ec9023205a1db4683876d14821e0c45e88670bfa12ac271941b204d0986130870e858b538ca2e4261800200dc13094e90dbe538c344808920c208e45f6932b05fe09c4683876d1e360f64811427189c650a467a4265a7362b0a130c261006d098e898960684c31b7c589885305f5093609a81bdabe63bba081c2f505e60ee4a1780ad27fa040c22b8449265657b201bc0370df64c4c35a4037806e439c17a802b024a058e43782611f1904867fc81211f3904be34c8f8d1cf63fea015c26500563e3201bc827006e04bc18b414581d220e207bd131254103a627487e4806f209c740870f01d200da067c63710d2033a074c839000e1dfc05f8b46806f00dc38740cf88e21154245826280f330747114037862e00dc2f88f7f1faa04dc8968e64806f000418b8053011200dc03c936f028d02fe41b94e880f31f7409b8bec80a718dcac49501288900de2588cbc8003014c05f8001286a033c3ae80bf0a5a51440008079017e014c06783e70a5a049c13b825f006e3f92073d0ed07cd033e02980bf21ca50d4000c079017e000400380531982033c07380e90e2a051413c85bb0eba47ec1a9873b0dd62a8c2be8cbf02d22fdc4ee862d16fe03dcab44145819e03a438a80bf00a6051429682e124c1051640c80e681d3039c06780bf0002001c0a287430ec217642eb9307197601b4a4a8007017a10da073c0bf21ca033c02982e101ce0b74a6240e780a602fc87282e105ba0692067c0bf0002001c660807900a61f4c3ae87010dd632fc61f816f249a216c3e2850f16fe039cab6852d05c2033c12f827904ee193c55181792b363b0476e8edf1b3a37a476d838b08fa10e420540cf817e00040038cc10fa61d743808cbf187e05bc375924d10b61f14073956d019e5394868847f0fc9039eab68d9080f3014c05f80790a5a50d405f800101ce) (q (ReplayFast.packedGroup 6 0x424c8bc407980be000437d8079010b04bc321810a80f30c7402f8005000201e469b809d0bda010a03cc001000a1a6c32b86db22d2424c18e86fb00be00ac5ed81450241017e00282db01f60c4c0008005008a01e434d93eb0e1e27dc02f8089059e09845f68085060e4ba472780c5022e026c1a988eb017d045e2c39595022e1cea042c30725d211dc2498111010a04c40838e771e263a1a098cdbb055236ba088ce231cc2363c7898e5c80bf00040228079000a1a6c9f5870f13ee098408888af00be00d4aca8353022f1c5c36d4111800a0004088830725d1044623b849d093241346e881f70e05017e7cb803901b2127424c805e81f701e400093eb062e1eac37d40798002001434d86370cae45a436d959525d1011600080052942575c07d87d30626575ca5082ff05b601143878569246a02143b980791ced02166e981071d15011669b870e8087010c0428044821704bc051d4470145042617783de81f709a47f240ab9c324a1c09780ab054e042439486270ce239f203fc0391ec601fc06a405f813649142c3805f08b1033e0518f8d1c763fec3ca8dbe8177411c72d847b208902ae09780cf1c3101461f783f107d1010e07d8ddc803704d41b8400580020014350801b008601441dd901680a3006c84e85e7000a000402886cf0bb21d0ca0940518036001493c82e30036010c00080050156097c1fc86a1046a498438d871f2362022483e828d14d618fc1fb80511c3102ae021801b262619ac09786b480a302ac39482a6808b39f40858ff880870014421801b800200140288643008a010c00d80ba80a3011400d828b00360114097801b2bae000400282350d4224bc02840ab9c32188c31f82a701561a8c084c2b50c9103ee71d81111cbd033e05582a6808b03ec067830f008903ee067830f019e001400082cd07f2006c350823500a20f24387872e819f001400082cd07f2006c35082350fa6014618380508177190c148803d049102ae71188771bb901fe00f82551f2d01461f1873480370014000801b0d420a74005889c80871a84342401b8002001402880ab21be18dc3508295046a022435e8d19028e1764021807f07be0fe41ce829d0766006c05d80b90b7e43cc39f874d10ba19dc1dc832d215e05b46188a7116cd010e0008637000a1a8435e85d90156010c86f8089028e346411a80cf0912004c00580bb017216fc879874d02124e5433a80fa82130b1434440cf8c2201ac99586868157014418980050086014400082cd07f257c431b86a122220a1c11a80cf059602ac1ca86210cea026c2c5852707c241ec0db84a30b662222055c0050002010c16582cd0d424444067958705fe408c813902d04e21db46834085822e042474440518fa6010c0008637000a1a8411a80890d7a01bc2ec86110cee19d438b865b0df602ac6ac8131049a051c028858b24d602148f1819109161d3488491c2826321bc317809a81571f4c00080050c6e01bc33b804302820c5a04ccd851afa57e469440858b16021432d87170cea18442ec81b524d648540c880ab2385014604c848880870144144804282332f345d2959b14cd010e002804300a200ac08c800121be04c409986370d42022435e8d190bb2124c24591a9028e1a841f38215053a002c00d80b902ee16fc3a6833d1749051e6a78d6b056a347a099c00121be27dc03f809c82632f3408a89f702a6053410a820f01c2299c5728b4b039a4a543e487bd0a1e24d40b29215178d0466028802b05121bea089c7d711c101be35082350d7a0e5431e907c80a3010c0008637000a1a8411a82cd22220fe41ca8621261219d432d805100de122c26a83130a0d01be000800506260b3436f89f721be043a028c005046a00043508043072a0b341fc9309062e1bec02985f100a257e40a387dc80a31f846cb4043808600ac14495d680871f4c18786df2bad00de1a994670129001601b8001000a00a601e9104800b01440d88005061e0a42002c005020a06c401b828300a2097c1e4808900520c2c7f2402980a200dc141835e800b06c400286770d0200dc141805104be0f24000864301120e5401480430a12141c35c84ab02f608b408c40438c8608c415d81150a4e41f4514830b260e01ba014c04300520fe408140bf925e462a03dc601146d0146002803700f6014401e822e80a3001403d931300a2028c14886fa815b045418e40a384ce028c7c6407b80a20bd40029313000200dc3218231011251241ca807b0d0219dc05680bf01f201ac293907d260e14043f2811302620a8c7de41319fee11ec7fc41138a02397472f91b5233502fe118804302560aec83e88a4815b02b4118831d0c7a045483e8508815b010c014407b80a2001498982d70df50146002931300a20c440d84051800a00dc0d8828323f61cd400080890ad2190c11893b9113a498c008854f07c61ae434f8509099a40e46e38e5f20a63e748268f1301920c72014c231015a036424c82bb20f9001601b80f1017e00dc000802900a21d9403d80a30226041409883c902660c2c0024133852234da098c029017e01443b2807b01460a4435a4113817e01440fa8029017e01443b2807b014600dc17a840b0716090415681131b7608ac6e9407b9f1a3ea47ff8dbf04ce061a028c029017e01ec0518050800b028c00281328147099c139407b9f1a) (ReplayFast.packedGroup 6 0x2160029435000a08cc129802b07f201ec0ab8089049e094400082f7250e0ee432182770c421af40a685150d2a104cac484fb1fca22a437084290a5e0034049407b872a011689891c08057001417583df0c7a001412980010d361b6c11982eb05c200ac87383df0fa60e5404491310c4225d402284cf009f04f41b840458a92156c39c4043a2621cd2015c2790c86094c119869b09b61f4c39a8753019d00a6021845501390016014808f0002013c69b80050cd61ad409780a104d500160008005008a023c014804f106e00ac03d8d37251220f419d81bc805700ac04780290002013c69b8045106e04bc41e402b808a20dc8ae800505de001400080290cae18dc0278d37011e1a6c0428051072a188411a892d021600aa042d1691a6e02f435784990272165427a802b23522b940038bb1176e2ecc8de8bb4809f00a4047804f062e00040028045011e00a43a1804f0222021442641118d362d644614085809e20dc022404f8052023c000804f0cd6021435a404f805201140008005009e1aec718811121cd013e0008005008a4574974864305ca439a014c00500520b6c0008005008a00a4027811300a21d0c08b86d505b21dd408cc71b0205045e1888028822704fc03dc49900f502ae66180071689024e2c681a2809f00a4022800500021b6436a82cf05b2017c1c08088805300a40008045000a4ee402782ef22ba024c0ac404f8156176401480450bce1d0c0008089000a4ee435d8111053e41a424f82f1078a013c07841118db201ac11a86ac821704d411340ab800200a49dc828b000a45e4000404f800200a49dc804e80ff330c5bf8c8d270630fa027c029009e0a2203dc6d90a0901e68da8cd319c613646774029811e011400280010db21b5403d807f071600a4282807900860bbc02f40298daa1b6434d86bb0052017c3f4823521cd00a617782e5013a00a4873407f800a011436c86d5011e000434d807f0216017c873823505ce1fa4535863f01560222085c3c505de053ca25814c80ff001402286d50db2000434d807f21ce08d417287e90d765244146407f80f6001402280010c864ba42ec84fb113a0f7401e829080f7001402286d900d61b543a1808f0bce000434d92890e2a457417782e50782439c11886430b4a03dc89885150d2a192c2ec930722ee0c8c0af807f0086042c19d807a82172f8c110814e80ff1404222807e81e338f40ed409385160a2432b9502811f16840224079a1ce0b9c021405f8d3608c432187e8808b01e402f8045011e045c148408f812601e40228001011e0f9c0788135022103c6047809300f20114000800507be0b9434d86570db603e431b90e7050a053427892e8811f03c400080050cae011402f863700f2023c142810a811f03c4000800501261a6c32b86db01f2011402f868100f20534a0084f10896023c38986f9242620e408980070231044e089862c82331dfc5a340f180020014049869b0cae01e402f804501e204d414280010c6e0224037837081e350041ca808e812701e402f8045000a024c1ef83e705de0ee417280f121ce046414883df05ca0a6c873411984620004183869b0cae0a1404e88cf022b18848c586f92426087a078c001008a01e40788001008a01e4088811509322f6a08ac001000a017c03c809307be0bbc028865701d104469dc8288812701e402f80450002001434d831d02220b9c04990e70462190c08a8059007a0a1439a8753019e197c39d8353080d045634d8115098e4e8436d85070926195c2c3841e822301e418e8093013a017c0228001000a0c1c088811785360a2a088c6570d0212cc085c06f21cd0426898819a81270014000804500be01e4078869b072a023c30f809281e34ee4145409380be0e540008045000a1a6c3d9930880f3001416d805f008a0014187831100f2024c044831d059e000434d83070e6a4ba43a98117070208c42b480cf021e1b5c28340cf8c7a03da049c045061e017c1ca800500021a6c3d9808f8c7a4c2203cc04500be0c44002807900024ee4188869b060e0a3c8fd92e90072124424c8117099e1b6c32f835312d901e61ca80010cae45e424c80510205017e03c805f01261f4a03cc07901e2023a051d3b90001023e047805f05160112047c07900be1f4c0228001000a195c34183df07ce0244047864c80f3017c022800500020a44146869b0cae1b6c341909325d1017e3e9830f008b01e4022805f012704240024079808a017c00280010df601e432180a3000234dc34d86570db603e4263831d2892045203cc6fb0d3604bc32b86db01f2058a022c00127d6042c37d807900be011403480930742053c5e68ba5042a083c5338ae513e62d2a049c10b0df601e402f8880808b01140008307012502fe38084168127042c37d8045017e01e4082805f000a000404492e908ee048426b84990926052470c91a9042a020c0888093056a3cec73a88770231024e06780931b7d048637d8001029a12748d48083017a1cd437581dc821702fc02f8085000101fe0358501231621c203cc05f000201e469b807f13ee23c404e407f800201e432180bf00be042a03cc0bf00f2017c0008005025e01fc71086dd21cd01fe02f800113ee010c0028045017e03ec34d88af114e01fa07dc001013a06bc24c92ed224e105a05fc001000a1a6c32b86db22d2))))) (q (q (q (ReplayFast.packedGroup 6 0xa400180050002168439782ff00be01740158d370072491401b94b500b616240378be529f101be6bf8d6a80570014000802900ca0f2401685a10e5e000c17f805f005623c40004065800a019413b8253005a000c00080790fa60214873806f07f20464930406f8fa61a6c03788df0c0e040a042c2e105ba49e203cc00500ca09dc1ef82dd008901960168003000201943e9838b035e027424c85050db2037a032c02d0052000c00085a105fe06bc04e8499063e037a01bcd811ada09bc6a8402d800a000c014802d006e017403281cf248901960008005000600a4016803711e201941fc90e70d4208cc183804323161ff2032c05d05c250e491892450aba439a02fc09d1a6e037201bc02d0052000402f809d1a6e037401b405f805200b400180a913ed00de0168029000603ec4fb402d8052001402f91fb0e6a0004183827704a6000c119803700ca0fe4016804324861d4c37c907d0d4211cc04480df21ce026414f83ea80cb0c1c119869b00de024a01bc029000a017c000827704a6094400183df05d60b741fc90e7007200dc389810280bf017c001800100ca4c4c03c831c80cb0014175805f0052000c8ae80fb0639017e0028253049e00a418f83df077201341fc83e723f61cd4000830700060014119811501f6283cacc86b908e628e451080df0112160469e402ba86a439a014c0290112001416a83f9000200ac32e9113059208cc1ca8e3120fa017c01a838080bf001401482d50cba00ac00086370d0e000c11983f922260e5483e80df212238c404482c901b6043c5f680538b0228e2014c0010056001432e91130c6e1a1c001823300a601941fc89a5063a00a402f81af2122017486f8039285a491404c82f706c242d404b886f1ad5019632e91130c6e1a6c037863d019d014e000802b000a197488986370d0e08cc5f28067286250b4004801900ca458c7c8924300a602fc3af4065800a0004015800317ca50c402984991add014e029865d0142444a029d4310032197488986370d0e161c119869b210e4fc48c58064805700ac002827f04fa000c000808500a60e2c03cc0790139014e1fc800504fe09f400086370cba000c1198681134a0c74029809c810b00ac002827f04fa000431b865d000608cc34d806f0c7a1f4c18e810901ee06bc2ec95de8057001413e83df05d60b741dd83b9000a09f413c90e707ce09fc000800300560bfc03cc1af00bf126406f4053835e013e24c850880570fe400280010c6e19740018233022a1ae406d4003809e000c09d8137000200ac69b8313104e060c000804f00060c4c00282d505a249e409f813b0056014c7958f312bf239ca001c0010056013c69b80030037179c00285a10e863b3400d909d2af64c4c93086b50cd6152c06e805d29f1006e3a185a1000a000434d82eb00de45743ba8a6b0d6a1c84a1d80dc80070014015804f0112017c0008d370006013c00090df000a00ac027808900be281402684fd000234dc03c801b01b901e65e98baf16962e943a08ef915c9017e0008d370466197431b8687021a161c1ca805f07f2188483e86a1053e356c17b808f010a1c641b083bf0ac2149c03c82b308924c2a047ca05010b2254a18405f8c6e197434d805f0db5000e37d80dd000604d40538f2c80bf198c11994a1011e45a2027c05f000a013c04282d124f1028e6628007168d0216027802b000a000404280a30fa5033e119865d0d0e161c08440a3860e0b24044824507010216189804f8002001402f808524f20b7487386432af600ac082804e810b021401586fb0fa6017c1fc80050466000418380a10e6a02a43a9874d0ef2439c6ba86a123161cec2a2941281430c1c1fc82330cba1a1c2c381090d424a64873408587be017c0158105000a000416e83b321ce190c027d0e7048e002401e94310152013a02fc05f05aa001202fc0050056000404282e121ce190c331869b04660bac037805f0fa6023c8b480938c7a010a047c4f52546161c02885a704c50216140800480570c44015407b8262363a027cfe5205a393c95d8fbc805b0c1c4d2402b80f60004002802b009e4984332823307f21c6c83e80890ab6152c3a18ecd24f24c4c84e85e705ba137c04286bd08e600b487380790116156c2a582930d064c040e2813d008247a47c8845a80f308841b8402d84be001413c827724c6117c7f280790a0237448268e8920a600b482b40858c861a9203dc5a1005501be33182330db21752027c02b000a198c00086d905c20bac02f80458d4a0222015c001008a1a7c3508605000a01ec3e98253005601bc9dc823307f20e5483e80890a4e105c02784d105420d6c03c404f80f60114002802b01120004129806f27721a840274045800a094c015807b0fa60e541fc8233008901be3e9808521ce0c1c037408584660fe41ca907d0c8609e413b8621029a1a7c931808e80f70214044800100f61a8405186a480f70014129802b010a01ec1fc808900020f7c16e93b91ab60a7c000800504664ee41f380e7042a50ac31b86830c421af433c8413092243cc04184310dd6072c2e2913a80f70fe40448005046600041ca807b060e0f9c83e86a10d3e149c09e8135082e1344839807927720a82042c02b0112001400080850d421ae434f928724c609e413b814d011e21f4a1580cb1c9d023e2a791fb291d) (ReplayFast.packedGroup 6 0x55da03cccdb199a32542ef846703a61d04aa985a280eb074c50485f31945019e001801b00de018448180e3043601941c289e9235623fc03a406180de018403c8067146d01e6001806500c228c4037801b070a174c4f4802f25a6288c04489d300f228aa037c0ab00cb006c00183850ba601944f4802f2502022494692d309ae04b404180e302f247c442b884100de01ec065818d0b3e074ca93848280f7020c0b786ef23e2216c40083431782326418a81d31d7e277c15a846280df006c03289e9005e4a340bc8083011204b4030800301b601ec065818d00de074c4e7407b8006018451740658ba6006c003800300f6579c032806d251a084465d85cd000e0e145518b7f0aee30fc042c1671809019603d801b000e000c4248cc50b96142c2e984ff2bce001c0018aa30496015c4288c3f244e2dfc2f9806480f70184398407983a60fd40b480572146165a00dc01b168901de2e4816b07ea443c366401b8036018400183850ba627a401791ab25022c1c04492d3251a158c26b808313ca368c3778b2f16522cd452983f508ce4cec0b5848105863f6200dc01b164901861cd806700c101d66758aaf1712326c87c8c4680c30e6c4f4839b00c201d40418003020a05e401780db011204b43b8816f1bbd01d64f48003166204142e9802f25022c1c06d8af5010629540bc92d30ee205ac595807307ea361c2268dec80c30e6c4f4839b020a000c1c280610ba600bc940817901b6022404192d309ae04b406485c900de294c8f8846310ae167c0e988410d92120a037c12d02d6379a030c39b00060e1466f80610006337c1cd81050ba62c1c017808902f24b4c3778a4f16662c9c0b585df0e1601cc2168189030a2c3456883b522aa06642de805515c252b404d823b1b35019664685511979000e001893b073500ae20d85730bc2063c386859b1095000e001938904360e6a001c5d10006160c2fa802f0055016e977876d2b2100ae001802b0ba2160c2fa9289043900ae015804f8fee2a8a015c02b000e422c398805b197100ae5928003070a422c5a3804f00562bca027d08b0b0624a42e885f5043a178c0cf8b1f07460efc38c8b07009e2ce42888701182e07ca027c51902d62512015c731164a2ca45a38423009a0c0c2ba81c080071744015800309de00bc2fb400380062b0c00189d10056019c02780650055019e017928c80cb020c1c28061811236cc0964003809e00ac2e8908b00c200bc04485f7251a04b40bc8167147e03146ef849906e60e7c6cc8625000627e418783c280c3013c01583850aee00bc04491ab251a04b404181670dde172c9bf83191b66489c4f78a21068a01341dc94cc809f294c0278b4480bf0ed40cc8054809f00ac2e8908b160e00bc04491ab251a15340418b290b422cd44f2893d00e617740b586ef168e2b54385842d077206240cc8201009a01542de94ad15ca026c34494af1b6100ae2e8802b09de24a42fb833b0a920404859402b8056001c5518731211600ac027805b80e6001c1c28bfb187e031443d404f800e32e2015cb2514a600ac84589e5165218d459a402b809e02ac2bc802b0e864304035890b0981013e52989e5009e02ac039802b247a2cd459c804d0bba106c285851f0f5e4a72027d08b165101162b581690351010e1d78dfe807336a45068dfa806f066420c402d8d56463a015c00700371df45a3400580da1702001c00300e201d45534003945601dc4e94001800a000c1698005003600040158d3700060b7c022402b800a000c16f90e700024fac00dc003000a08cc00082df05da0ba4129802b003609fc13b90e707be503401c9011034a531439a863d0df21d343a9907d255d006e001800505da0ba401681a5000a000c17482ed298a00b401582df0002006c14990e70d02013c18e82bb006e0f2cac58dd104da3fe201bc003000a0b7c8738001060e00ac12982e9006e1854081403784a608cc07b9131231604542d591e32426476200dc00504f21cd400182ed05d25314016802b04a608cc000863d0e024ee437c907d003602b2016c00504ea000a015c00500060b7c01680f900d60ba4119800100563e6432194de8057001400182df005a00ac13a87d2805b049413b90e68057001400182e905da531413a80f900d603d41298233000200ac149804327721ae493187e507a6153c28080ba805703d407c824f05d20b7c030868121ce04ac09383cb009a33046628b7f2ad20ec4823402983024af200dc41125d9000e00d8005005209ec0158003062d00a6000801b005200ac00282d507f20b440019279062e1f4c12980e8805300ac002801b05aa0b440148003000249e43e9831d021e0c5c16a83f90466094c02186b901bd00ae002801b05aa0fe4168802900060c3c015802d000a1fc49b68589000208cc06d849d09321164333806720fa47443718412805b001400d802b000215a404482c9070100ae00d830f005200040158d37005a1e3c384402d8002006c187802b1a6e00a43c7802b00360c3c00282d507f200a400182330002098406d86bb0d72127424c918b08ba37441a9914c8057168400d8089061e001416a82c905a2000c00093eb00f60cac11c876d01fa290200dc0290002019401b8d37005a00ac35a801b01b900de001802d00560e2c04e8065003700043e988f1003500ae1e48065005a)) (q (ReplayFast.packedGroup 6 0x4f542ec86ff0b1608cc701813d2c0a44c202cc3b70bd6567c0958131285500561db85eb00b200040178085002a257ca154085811217ac02c8001025a0edc092942b01be02642e385710109049604485eb00b20004096802f2b3e28740fe8031010627945728a5300e205ac0924059876e02242f580592b3e00c40c0cb1f071a2c1a0bdc3e504f6054a0b9c3b305f105b6252928482b315fc0ac4163859e0b341fc415dac620da20acc1732a3d0556455829882a7065c0ae836281f703ec58b83ab15b1053e00a8a4915f24d1c56d414d917e2314acd8a36828f00c44d640f981f227740b28339038a51245ed8f6a828b174c94092d30a0505060188452827f1d048af906c80b350ac8a78059071e32b209ec5b50b5e49ac921413b8b9647c40b790a482732b0400a8a56826b06240d64133865a45dc19e412f8cee565a08ac587022904966d48e9b1f0647f208bcb1116862c7408b8ad28243000c1f3411d81322e4a08dca15195904663bd938318bd045e3a087110a6d042e1de942a81f70ebc1d68acc81f313a459740df84ca2af2066c071023900c60668031010601a42d0812b0132073402c83651372342c2f5812b13fe21f40b78069013215942e38059142a143c0f7867b0a661ef4132804d19e621cc06f882119ad037e2768905032e162407c409981322e6a066c031010604cc2d080cd039a037c07d808901e21eec861804d25e641b465a40fb8106159485a86eb0dce225a066c5a1010604cc03480cd0dd6037c85a8b9b02322de206fc083006204cc0b7810500d217ac10f81791d3503362b28069129e2de2052c491252502663bd8b98806316840418069006228545108c3102de32d45bc8099042a132402680890342063c1cc8c22813301a45bc8a9b010658841ce85650b8e17ac04c800107c20e647c7409982de0e1460240318106171c06f803118be29040b7946d0f76430c97980cc8063037c0e9850b0b8e176c3a083af0ef600c462e805902de51b404c8c230f761ef4070854111622054439876f08ca4d9c35f84af09ae134467940318aca00c4052894f1ce221b2018c0df0b8e00c448e8121143a2742018c5eb01c600c454240df83a6159428580690b8e17ac2ed8b651242248c5cd89ef02de0e3c3a0877b00022e64017808901f6132490e804d021648bc407881110aa1f0c42f9229249a0794abb846507e61bac05e8b87242619fc06f40fb80d2297c3f980cd943a0132052c5eb025d00c61d7874103a6159428585c70bb605a496e818512021f243e591470f7a42a43d6918d03ae015c05281a9006210d4066879921aa109431883fc81f3176407d406980d200540038c8c81e305bc09340698bd600541cd95710001015601183ed11a900561de8014806f0ee401b40158772005418795cb00a9016609a812a802b0ee400a80f100aa082c0c985e9142e0664102823f0b6e01a402c80f907ca0b4cae98efb007a54f207cc0f90d1101a602a820b032608140cc80150bd6071c0df90ab0afe1a240be804707ca0b4c77d95d6802b0ee402a8be100d244e40b280150416064c2e38a17040a072c07083e107ca0e1417e81e10f821ea44f0811a802b17ac08b801505fd03e65f493e30a69005673780548013002400a80f8822f055402a41158e2e492a078c0550416064c1da894280ab049402a80f1022e04e2078c0f10bd6045402a822881e317ac02a87d3024a04e40b385eb022a015409d831d01e2049c044413b827204942f5811500aa171c003831d191a074c523838f2b16381c25f86fa827301540274125800e30fc02ac3bd024a04cc02a8571022a171c09c80f123a601340c48a73231a14c443a92572bca138c64c8c9322863282078c5710f7e4634078413986ce2882099c5eb186204be071808880ab04bc09281150bd604cc17f8055000204d61c78a1480ab0ed42e385eb070a00bc8aa81990396381c02a95d6826704bc2f5895f005e04c6373800081c704b4071412f8256257c01783b5033e1c641b59611140a0b4c1ca9081065104ae2f5914e824f0e644e64125877a04944418264824b2a6c13285eb150a0e3c0008083005e257c090cac5023339c40264117800e0d9c64641158a86001c61f85eb191a0e3c1cd800081e329cc02640af815e03c2089d4d30899023e003808e8223000c1aa410f8e26194a086c49d08d1042e3a2864a81ff000c8b640fd800614ea07dc4ed06ad03e60ca817481ef1c5c90840f584be03fa074d287091229e2073c68108c1038e1c8800081bf1c5c06140bb8ace02ea06ec19303c6494a067c907000e263205dc18f0e22142c2ef80bb0a4502fe21f8489035502ee0c7850b03aa159c20d879310c21f2c25a94bc815b0b4ca2040a9800e2b52053cec5200e146c80540a187ae0f541a6409d83121c345b8409b8d122ea203fc07f009902660e69209224a2602001c003012f16841cd409389ba2cd2047c30313c901ee0c28575039a17342ef8467083621842d1876b0fa24e2a001c39b03e2000a03cc007187e2a8c1a58c8c80ef31dc58f407587ea05ac6f6406f8fbe4fca033c0e52b221e8c064958c80cb4ccc459873480c32114242401b8aea01da001c003070a006c032806f00c2266410d89030106038c28580670ba64a046d1808909ae04b4065816f00f20fd442c885710b621043e2909b00ea) (q (ReplayFast.packedGroup 6 0xc448a81db0a2202848f783d512e60ebc78e40a1846a08c400e80bf1a6a0d34052856e80fb01540178089025a08d4118823700fa0f94050831b11b63d2c7db856f0eaa127441d81ed02524ac2050c39d005e0e1404482350462007447c80690062245c2eb818f1846028405f8165036501f64be8089025a0f5403091ef00fa0eb4187893080fb0f540178f1c80c308c4119823704763da46058f3880ab018400b8231046e01541ec832d00fa1874305913d251a1c1a02ac089046a08c494382af29b6015403ec131121501864be8017011208d41188237071a018403e8e491ebe0aac1b794db00020156007801d00a901f6030801701120e341ba902280c3005c044838d046a3ef200bc07d00c22a1400b8b65012a315c001808904264a346188b0702f241d41c88e9c80c3005c5b2809523ee315a00bc07d002e317c04a8c57160e07340648a85030a033450780cf0b9e018462195052116312c25e8c4480c3033c04a8c5701aa0594880837d0c8a0fcc583926709ae15e42e780b5011207340648a85019a283c0628185000610ac2ba807301b2312c4948c4501b6044c07e82171b160bf4160806102450366072844106b9035604a8c57019e15e458381cd01922a140668a0f01aa473c622908b1252310c49e8c4a81ab061404a8c570f761efc861918d03d64d2c4a080e11896425462140cf960e02240e680c9150a033450780c50af63142066cb070112025462b89030436266462890752712310c2b58c4507ea032c44340c9812a27a462b4017802e168461f409580fa30c404485eb01c62c1a03ecc3f002f001c5834009802e01f400481be80270854044812d17f1002600880130011024e1488bbd051101ae008875d060e174c2c196068097422c49e8b28804702240648ad5030a07540018b3501263a8c072934b0a7a1f2c3e688070f52033457285a12afe03ec02680ef160d006600c8b450022242c02540198bd61c9c0854011804626f404a80cf002215e42e7806b0bca239c8db8bf500322652067c99f00210256008802311be26b43bd85d711ee271202ac47501a9007e2e995048033008c46e401180322674008801f121a001c4ca8031135a3b8c06a8124803311dc02a806b07da004400f8019135a269c2e99505132e0fd44868007132a02246d189e901b2032c46780951802239202ac0230bd6237c018890c804703e4067802300d613dca4f405182d6069a011c0f90022007c011801928ae004430482490c2e182402a8137021a5834008806b0d7a450c0a3802f1192008c1f691a902ee020c1f8810100a2135c1f784d50772007c06a80890c361844074830f05aa1a1c39a832902862fac3759237029e05320a3c1370c2e1824086801100d61af48a181010772007c06a8611040a15342af814b061e18ca086c011003e03540448609021904de008801f01aa0224304814702b20436086830f026d05660a38011003e0354044805507da185c01186090d7a46a409285d9010605dc10f814b061e091c03585e507da0fc42898023003e076c77392930e9a0afc1e6414b811200443048249087d051e008801f00460064a2b4137848e04dc095c3db231d043604480110c120924019405580aa44f407c80cf87da46a40a3890c80ab0154608820d0416033c03486f280ab04ac10c8089021a01ac2f2947307da004430d80230c1246a40178083064e092402a8143006248dc47941439196241c4ab80c52b4d04ae0958222826f0224492816314f104ae086812500d6527c27983ed23522434003812b039a2462095c007118e254c4c4898b0296261a092c06b07da0fc42b6410d8022007c06a40f9921a001c4ca408d87da3d54293408593220166003890a805b01640cb802d010a05c41d98c0c810b065c8e483d9038500b6288857f032e00b4a9085e70bc60e943e9402d805a0234042831700b1026e5928b07070e2c7a016c08d010a0164391860f005a065c2bf80f907b2026c996815d266103e60cb81c281370f64a6e9330811b0164391860f032e095c0dc8369011a0f64a6e91c8811b1c8c0cb825706d206e404280590c1e00b42bf85d70a220d3c80482d929ba0ca4295852908764a140b08287259a15540468003011238f43a5874d091d02363078723032e095c1b494dd242a54dc3e9408580b20c4c2eb857f0a220e94af387d30e4651c4330926080bb0e641c683931631016612c8059000615fc0cb87230c1e00b41b5836929ba14ac0e291c90eaa0f5c02e85e90b5a50cc111857f0bae02340a1816c80bb0164391819706d6183c1b494dd23920f5c2bf9215000614442b086610d190166391860f0c1a00b40cb857f0a220d3c12c836900b25484935856110d6109c56586130c2215fc2eb8511250e0abc08681290a521d340b891a480b3022468c8d3921be356a016c1970bae056200ac5eb01120edc00a8059005e04b4264942b142a00c41a7857f265a0214016805d122609ecaeb82c9062608ec3c28df280bb4cb40cb80db211a575c09b90ff013500b6017857f265a01748e481710bae065c0ac834f01f21d544478525005a11ac01380a107063cd41ba8f18805b00b425340f98afe4cb48e4917d122609ec1899630810b00bc1d9815280b300540cb83b70bd6000402c8031010650ac38c84c90b1648c485a8215160e243437589e501f2) (ReplayFast.packedGroup 6 0x2e2019c34f0e02448c099873500661c5c0aa40b9802202241cc8511000200ccaeb8701021e22ac8d4803d23c61cd420a80c2816f02c457240b58a8a154c0e340b1862608541f3825f03ce022409682150112029611d8eec81033a6c793833f1dd9014e74d8bff1dd9011e891921302f100f62a3891a80733f2419a8fb4806b022494383d7087d009e3778fdb1b96334a005c0b1011200bc029800b014a011ca598026801700f405886e900a600d40448081010602d404480b1005e014c0058377004d002e040808300161ba40018089007200c40b78de70196047c4778aaa8073014c044803524c602c401c803d0102020c02a85a1033a0b8c0178003016e0a6ca1540b786fe05240df89c6816b05ac92783770169020601c805324c60fea02ac0810666015428d834681030a941588e3e801700bc02982430016091430280b101120a74013403d80a601f405b403980a61e241878011005e014c93d88a900161e2400e800d010200e43a78757007a405400180b70d560a7435383e507720b8c0ed814907fe276469d40b7805e022401380b0807300bc02980b10dd21e2480a927b061e022401c80b59d7e0af46f34039915200f493d9015000602240b5802707ca00e417183bb029228dc90a82fe816300bc01a8f24814b3d641a7913281433b4480983372081027e7f18e4d05463eea043c2031d79014e374803380a6021c01940538066017c8858615095a0ca2019c05f006649b41d98053002a06740018089061e3c7a029c0330d56000c044819d059a0b3c0294033806a00cc044405f806a022402f809f006704ac019409f80be021e01a80891e7e056a02fc089006a017c04382cf013d017e35580030112017c16682cf1e7e014e189944d07fe014c0308e1680bf067402f86ab006a02241ea83d70eae1d3c04380a1014a12b405883b903b634cc1bc40a583f20222050c6ab1a8635147b985bf01720ee4aec4087810e3b3c7dc8e0a810f062c7b9405f8d5600d4001802f0142175c3ad86a9016e017c1678086814320ec7678035011202848eb845106a2396419a8e10814320ec7ac829d0d4e027e01786ab00060b34043c313289a0ffc0298f2080bf11bc044403581121d443ac8755025a00d435086cf2a961aac24486bd201a2b3c860809e806b021c050802f011204b43aa93850d5e000c1c2805f019a00d485a80c9014a0bf41ea80b5107650ac65681650196074c187957724661f0411d82c6816b02941ea802f00be00d40648755011242d49c280cd014204b4001832929ba12b429581bf010650ac0bd816f019648cc11d8de0814b00bc4898035a70a0c9402f80cd010e02840178089025a1d543ac87510006032441d80bf07aa00d406780a50169033e00887510eb21d5402f9385064a00bc06480bf07aa0224096883b019a467c00e8003244a03742bf858903760c3c25086832bae097460940b580060e1438e8e510196045a01ac5470bd2156405a871d038e032c01a8d22817f0224096883b005e252c05f80db056615648e28ea0819b00bc044812d0eaa1d643a885e7076e47bc19280bf019353843f59104817f022441d894b014b40748f4405f811204b43aa9385014a4fac02f83b723de0c94066405f802200bc0449385233e017c1f2831302061e146fd405f814a467c044875500be02fc88993eb025a000c1ea80cd06b203d4aeb40bf8e6a0c1c8c091a280bf02949f5805f010e0284044812d0eaa4e1400183250e3a20ec06680bf02f2460c1ea80cb1106258491940a5805e4e1405281fd0649029601781fd00be021c0508089025a1d543ac80bf0196029406740bf800602245698b1d16220c6c1d5900f1f6a0f545258fde80bf021c0178089025a1d549c2919f000602fc02f8b1d0216257c39a832516221a04064831b22e249fc7ef405f817e00bc02f80a10112032c09687550eb20354052d3b929c20294041816f1bcd03569c28325011202fc0968755019f0c3c066c0891076460c4a540c9913e20ea05fd385010e028405f85cd019a0c9406440cd877a00bc044812d00060e141da915512be48cc0e580df1c0e108417f40c9810e000c65680a10112021c9f580bf01960ef42f4812d0eb21d44001804d0636032409c8bcf02ce08ec7558d4723d2383a064c0030fe62af205fc003167d02d62f385570e6e50aa043c087270a0054192802f011204b400a8b1f0dee0132043c015009a1d643aa8031014a02849c28015064a01a40178089025a0e14043839d1076059405a8dc916f102d6034808903a655dc3dd90c310164bcc91785a11735021e03480310112021c05f831b280e02d445181650a56297a05fc069196a06841e340b580d2074c18d957711461eec0ff8b9a814b5384ab540a1800602846718015009902865978089025a1d54001838519c632640188069280e2e1c556818f075638a4295406180c21e7a03ec30f0d610186062844680a7018402984dd09c6338a030ccef0b0213a466e4059800645aa02acfad1c5d008600881152261007602c8991001f01f402a802f011204b40018021003a08cc00783e500c2259c1da8e2d03b60282030c055011204b40018977001e08d4118823706362342007c0110006022430e86190042003c00e860b07aa096c4b38061061e24aa03ec055005e0224010801d002a01f44b188f500d2)))) (q (q (ReplayFast.packedGroup 6 0x2743d787b50b3214344018847106a12e48f692170eda1b0c360866d2b72218c03740258066173c001869524ce135c2bc8511164a021401b8cb909e632f423391b70bc6005c0128079033e5482012c0030bc60094045876101121abc34e8399039617ba01bcb25018e173c8db804f00e6005c373887a8067000c7aa87052919006e002802f00361cc40518033006e2dfc0758022806f142c2ef8033164a2dfc10885f324e24e2465e8cb90496106c46080ab23ee013c02b85ff10a2147c0264033800e1df456a88c10155006e0518731006e160c3f780330046142c0f4913f0ba6527c027882d09ee005c00d80072c4232e465d8cbd0ed201ea00dcb2f00362ca201bc033004602ac2e9877d2bce2c945519227002d00ce088808880472ce40038cbe801f47dc56a4005805e003c04480030046018406d8e4f000a00e40444023800a003c001893b2116008c0198ac513a22a945618573006e15e49338929103a135c5598a5f039a14e402d804d105e55fc8f68a66806f001449d8033004601b4561800f000600ec01b8a5e8077274404480c5039a04ec00b40398732005a019c0232116001404480330072005c0c280c502ce0e640938a030f7e103c66b40398112001401980c50046422c49d801702ce0e6409387bf10aa00e42bc881d22422e0201cc089002e0e64001806d02f247c474e8213173100ce0118005001e02245208a3f006627bc109928d144201b40e9839106ca005a019ca3f0e16422c51485730112061400b81670732489c9e48c0501061ebc2c88579236624a451a4023800a003c0198a4125ca084c4f781cd211628a47d88a35083624ec4e885750046022400b8399007222440f080830b22567c272804c8073274451485752a9900ce2e8929709ae4b941098fb11276001404480030066238c5628a5f1566016c00b87bb01e202dc0414033800a422c7d892e50426174494b84d701120314011803300e6005c1cc887a8067022466c8b811996016c00b87bb024d008e0b38016800b003c00289e513d258345298033165e008c06d808900c22cbc00b8a531652220c032808302f201d2019d60d15aa27a45298fb100962cd2002c00f168e000c5a28005006600de1098a448067422c59489e914a61c2c4f28ad5030a24f459a892909de11b42a488b9163d00164f48a53001e27945978033000a008e00f8023163d0016044806101b62cbc4f4800308462ca400286911b19001606d808900c20f2400294eb07ea394a019c00f042626d40a2402f907200bc2d08d06805f20e4656802f073a2cfc00b8037009a04fc0194037876620e2019c3b9172500be41c8089002e2cfc1cc8001001a0674187883880271224395400d805e00340198013001a00bc044812d1e1200dc02981651dda47d415b87551e4900de8bb95990101004e0068012806702249f590ef0d6219ba009c02f1225003600e802f07aa004c01b8039001a0d8c1648259001646443a8875529fe009a006c037005e022409680a500060224096802f07aa47bc01b803b001a3c7438e803300622b9201dc089014a48ca01cc037005e022409680390dc600ec8bb8080807700e4371860f006e0c4c00991ef07aa003401780890006005401d815309360b248c891130f0e32bc5a08b95147634240628042807700e419086e50dc600dc18991ef07aa00bc044812d000602040238175007648cc06f820905fd00e601b8013005e0224096832929ba0c940af80810eaa1d3c3ab918f0d562cdc2ab9008806f004c8f782450486559c02a4013862643bc0178089025a38f400980410102434c0294033811204b401988828027007471e80d7002602cc00680af00161764877802f011204b401b87510eaa1274806919902fa020201bce3d01ae11ac01786cb01110036006802f011204b41dc819d003a00dc02083b921de02b4029400d805e003401f83bd001a00bc1ea80ad00aa022409680870eaa01f401c8f4080fb003401783d5015a02241de805500fa391c1548f5c80fb003401783d5015a02241de8055025a021c3aa807d08860dd43aa801d0006002c08d86b90d7602c40234087801a00bc1ea80ad01120ef402a918e80fb20ec3aa82b880ab00bc044812d000643443c4807d27d64374a76834907f61cd418080a101060ac46f3816f02d618ec528400d811204b405d90d127d6091412194ed0f121ac41fd8607001a020c1948055014e027c04388b5066e0a8c19940bb805e02ec04481ab07720e9a05dc02f081902b60cc8323015a2faa008c011027900de00880368173004408440b7802207ea05ac011098102c6008918a81270044061408b8022490a01ac0112261009e008907c804b0044310401380220092007c31304360482004c013001e0c5410a83e7001e08540b9800f11de002c18a819d001215fc7ac85890a8e08541ce85d9011200d44f4808b012602d498082eb24c2562473782dd05d257640ab8151091a126424a85bf0e7e1d3c013929902b5009e04180890162050401340b1810650ac08e811b009a00c42e58d0919aa02ec67840098022003c10a800901160c544778093280242340c882e901a2055a01ac00f01160c544778093042a4c042c5908511da1cec909819125321c049f482dd0069003e05889e9179a003c01880b6801f27a40588013001e02dc2d0834f1272) (ReplayFast.packedGroup 5 0x414003877d075202ac89e8025043a008c0098b2f0022005a009d49f09ae160c2e980070006422c2778b29166a0394ac887a326d22b94097806b006a1d1cb024011a93e135c2c185d3000e000c0098b2907ea007c0268197246242d431c86eb00220cc43b088570d5e21044748484803f001c03b4013a93e135c1d4800709e62cd40338088801f028c04280030bc6004c003877d0156174c007949f0b06009402784d7004600ec01b908b003e2cbc59a85c908ce005c0b5803f107e121c35787610eba16d43a386eb0052008201fc56b000e463401f8dd915ca12fc02640378076028c009877d015600940118007001e013c56a8b29006e2cbc1b68016806f001c594877d0156527c26b8025000613bc59a841b002e008c285804f0ad605ac0bc891f006e0f3c1e88063009900ee05180130efa02ac0128023000e003c027856b293e135c2e98105000600ec3af86eb002e05ac0208b2908460db40288b2f0f5e1ec48c684ef108e42a440d8b350112148420d808f0726164c32a84b88083004c00380a3001e013c3be80ab0006174c01d875f002e1bac0128023293e135c845801f165e2cd42e4840308ce4af4428885b0a7e211c3b184bb020e014201dc1050076422c0308088807702f40428025000600ec3a6806a8077001c08284231652008c027875d002e05e404d836d02d6367459785a90d164b2a009cb2516fe004c01d89e1164a47dc027804302d2172c0ef87bf164a02ac42a91f1002d00ee01d91f7154500ee2c18b250026142c05185df0ad605a401d8cb9211632ec00f8cbd00821a0425f804d0e220624023918d10aa1e4c02292c900ad011e3df91cf0087074c646404189ba2c940b485cb020a20f4038803f0f4e21bc49b403f8ad6463442a813514b6148201dc1690b06172c215803b197a24a465d824b018e287c27381c90b3e20fc241403b80e605a42b5850b09c2106c01b804d0e321cdc375842510ae20d48b39216806f177c388818923122502009c0230026009693385cf0006485438091a900b21d740248747092610249a140138b9e46dc0279267164a028c0558025197613e42778cb9197a01cc0098593191a00dc3df8833231a00fa01bd1d3002d004e2e791b724ce135c02784f9197213bc65e8037083601cc082803b007e20bc42385f9097203843b683bf002500fe20d857724ce135c21e83f32031004e0cf85cf0af22c9400185e3040e32342de81d92ae2022406980f300260caa01dc19f08362c943d787b51016211c41a85f9097247b407086bf0eda1d9c41e83bf049e081c64682fb039655c4a8b4037883601cc2bb8993131e01349c3832f0312)) (q (ReplayFast.packedGroup 4 0x3c00285eb0002003c0028095003a002c0348031002a01342f580110132046c77c81190e82342a008c5110e0215f4455803d23c6043c07b8092801f028c0078b25187e32343a0838f03a600442f585c700d22dfc77c891d0fa6013455190b5074a1bacb248cbe801f028c007877f0035003e051877f001e00ba008c02f0036003e00780a300222c940f4810500062f7426b8013197613bc65e805b0f76214400f875d09263234044948d13fa172c011401f820a07a45ee84ef197a03948458cb909ae174c0428003003e008c94687010d2a00cc10e80ab004a00ac3b0804d005a009a00fc6eb164a172c2b3852102de005a009c105001e07a45ee84d70ba6028c0088b25039a000c06385cd00261bac00f80230a16008435787610e7e0e5c65e84f319724d0400b4021818e135c076851d2a4632f200fc1e9164a0734375801f0ba602140018701006600940108760804b022c016807e804307a459281cd0dd6007c2e98477020a161400185e30e9a074400b86e7018e393a00fc105009e08743e3801e802704140f48bdd164a000c3ae86af191a03b465e84f31972004c027821d128e007e946802280272c9406380130156016464680030eba1d142da85e30b0a005c03f9157071e065c9dc864329e64f6a009c085000601aa008c1e9010a) (q (ReplayFast.packedGroup 3 0xe001840480171684002400980ba00241c8838915f9002657d80071851001600780050bd600540268013168e0044041800b001200644f28ad5031e0ec4a15884f166a007c000800d163e006c0ea817e803f0604044401b81221a04b0b80e70e6a13b439e400b80262c1c0078005002a01340098a530022020c2e18565168e17ac2ed816b0312142c388890901122c7c0c0831b075a1d0407787ff0002201440488070de21bb400587fb101a42a43db878d116e11dc1a0837b245221e43b7823d052e10bc32888648023003c0028095002a004c48585eb2856043c2be921523520304832808d0022017a009c0890072) (ReplayFast.packedGroup 2 0x800700060012003c0050002001c00692e10015001e00292e1000200140068009001e001c58f804d2706005a007c0a9001d002e005807e801f002c5bf4009801602aa001c0ff000618fc00740018112002c0048001012e0012007c01d016900360018743003a160c38a873b0e724c4489b869b0171)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34233 : (runProg 6 (evenMask 217) (s34233,get4 s34233 0) p34233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h28 h56 h64 h78 h86 h87 h90 h92 h93 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,Z7658,(R u1 Z3 1)⟩,⟨Z773,(R (R Z4802 u86 86) u93 93),Z773,Z773⟩,⟨Z1756,(R Z5480 u86 86),Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R Z6925 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z175,Z3773,Z175,Z175⟩,⟨Z1027,(R Z4985 u90 90),Z1027,Z1027⟩,⟨Z1964,(R (R Z5698 u56 56) u120 120),Z1964,Z1964⟩,⟨Z2674,(R (R Z7128 u28 28) u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u87 Z346 87),(R Z4160 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1213,(R (R Z5120 u78 78) u90 90),Z1213,Z1213⟩,⟨(R Z2096 u120 120),(R (R Z5859 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u126 Z2984 126),(R Z7320 u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z512,(R (R (R Z4540 u56 56) u93 93) u120 120),Z512,Z512⟩,⟨Z1490,(R (R Z5281 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u107 Z2273 107),Z6584,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3283 64),Z7459,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7718,(R u65 Z31 65)⟩,⟨(R Z826 u78 78),(R (R (R Z4855 u56 56) u93 93) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1819 107),(R Z5593 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R (R Z6949 u28 28) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1097,Z5015,Z1097,Z1097⟩,⟨Z1990,(R (R (R Z5734 u56 56) u93 93) u120 120),Z1990,Z1990⟩,⟨(R u113 Z2714 113),(R Z7181 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4238 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1296,(R (R Z5145 u78 78) u93 93),Z1296,Z1296⟩,⟨Z2178,Z6068,Z2178,Z2178⟩,⟨(R u107 Z3044 107),(R (R (R Z7356 u16 16) u28 28) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4674,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1575,(R (R Z5341 u90 90) u93 93),Z1575,Z1575⟩,⟨(R u45 Z2311 45),(R Z6764 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3388,Z7535,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R (R Z7764 u28 28) u92 92),(R u65 Z66 65)⟩,⟨Z907,(R (R Z4900 u56 56) u120 120),Z907,Z907⟩,⟨Z1863,(R Z5620 u90 90),Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z6977,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z255,(R Z3980 u78 78),Z255,Z255⟩,⟨Z1113,Z5050,Z1113,Z1113⟩,⟨Z2023,(R (R Z5779 u56 56) u120 120),Z2023,Z2023⟩,⟨Z2801,Z7229,Z2801,Z2801⟩⟩,⟨⟨Z396,(R Z4344 u86 86),Z396,Z396⟩,⟨(R Z1328 u28 28),(R Z5184 u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2224 43),Z6300,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3121 45),(R (R Z7413 u28 28) u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z613,(R (R Z4718 u56 56) u120 120),Z613,Z613⟩,⟨(R u87 Z1616 87),(R (R Z5393 u56 56) u120 120),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2329,(R (R Z6829 u28 28) u92 92),Z2329,Z2329⟩,⟨Z3455,(R (R Z7590 u28 28) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7844,(R u65 Z126 65)⟩,⟨Z990,Z4934,Z990,Z990⟩,⟨Z1888,(R Z5651 u90 90),Z1888,Z1888⟩,⟨(R u113 Z2613 113),Z7004,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z4104,Z300,Z300⟩,⟨(R u87 Z1187 87),(R Z5080 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2056,Z5827,Z2056,Z2056⟩,⟨(R u113 Z2921 113),Z7268,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4468 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,(R Z5241 u90 90),Z1403,Z1403⟩,⟨(R u107 Z2241 107),(R (R Z6412 u28 28) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u126 Z3208 126) u128 128),Z7436,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4757 u78 78) u93 93),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5442 u86 86) u90 90),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6902,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3501,Z7635,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,Z7680,(R u65 Z19 65)⟩,⟨Z808,(R (R Z4827 u90 90) u93 93),Z808,Z808⟩,⟨Z1771,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R Z6930 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z183,Z3810,Z183,Z183⟩,⟨(R Z1036 u92 92),(R Z4990 u90 90),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1969,(R (R Z5704 u56 56) u120 120),Z1969,Z1969⟩,⟨(R Z2679 u120 120),Z7139,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z356,(R (R (R Z4173 u56 56) u78 78) u120 120),Z356,Z356⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z5124 u78 78) u90 90),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R Z2101 u120 120),Z5867,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2999,(R (R (R Z7333 u16 16) u28 28) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z522 43),Z4560,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1521,Z5289,Z1521,Z1521⟩,⟨(R u107 Z2277 107),(R Z6715 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3322,Z7492,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R (R Z7736 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4872 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R (R Z5598 u90 90) u93 93),Z1833,Z1833⟩,⟨(R u49 Z2525 49),(R (R Z6961 u28 28) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3864,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1101,Z5028,Z1101,Z1101⟩,⟨Z1995,(R Z5740 u93 93),Z1995,Z1995⟩,⟨(R u113 Z2725 113),Z7190,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z382,(R Z4272 u93 93),Z382,Z382⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R (R Z5161 u56 56) u78 78) u120 120),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2203,Z6136,Z2203,Z2203⟩,⟨(R u64 Z3063 64),(R Z7363 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4692,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,(R Z5351 u90 90),Z1582,Z1582⟩,⟨(R u109 Z2316 109),(R (R (R Z6769 u16 16) u28 28) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3395,Z7569,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,Z7771,(R u65 Z70 65)⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z4908 u78 78) u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1873,(R Z5631 u90 90),Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z6983,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,Z4020,Z263,Z263⟩,⟨(R u87 Z1175 87),(R Z5057 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2038,Z5793,Z2038,Z2038⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R Z7248 u28 28) u92 92),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z400,(R (R (R Z4356 u56 56) u86 86) u120 120),Z400,Z400⟩,⟨(R Z1333 u28 28),Z5203,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2228 107),Z6308,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3143 109),Z7419,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z617 u92 92),Z4735,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1625,Z5405,Z1625,Z1625⟩,⟨(R u45 Z2334 45),(R (R Z6843 u28 28) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,(R (R Z7595 u28 28) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z141,Z141⟩,⟨Z996,Z4951,Z996,Z996⟩,⟨(R u45 Z1905 45),(R Z5660 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2626,Z7012,Z2626,Z2626⟩⟩,⟨⟨(R Z323 u23 23),(R Z4124 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1191 87),(R Z5087 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2064,(R (R Z5834 u56 56) u120 120),Z2064,Z2064⟩,⟨Z2942,(R Z7295 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z472,Z4496,Z472,Z472⟩,⟨(R Z1410 u92 92),(R Z5246 u90 90),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2245 43),Z6457,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3215 64),(R (R Z7445 u28 28) u92 92),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨Z724,(R Z4771 u90 90),Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5449 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6908,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3519,(R (R Z7645 u28 28) u92 92),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R (R Z7691 u28 28) u92 92),(R u65 Z23 65)⟩,⟨Z812,(R Z4835 u90 90),Z812,Z812⟩,⟨Z1779,(R Z5498 u86 86),Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R (R Z6936 u28 28) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3818,Z187,Z187⟩,⟨(R Z1040 u92 92),Z5001,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1979,(R Z5720 u93 93),Z1979,Z1979⟩,⟨(R u49 Z2688 49),(R Z7173 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z363,(R Z4194 u86 86),Z363,Z363⟩,⟨(R u87 Z1233 87),(R Z5133 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6036,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3018 43),(R Z7339 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4574 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1527,Z5302,Z1527,Z1527⟩,⟨(R u45 Z2298 45),Z6724,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,Z7516,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,(R (R Z7741 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4880,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,(R (R (R (R Z5604 u56 56) u90 90) u93 93) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2530 49),Z6965,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1105,Z5035,Z1105,Z1105⟩,⟨Z2006,(R Z5746 u93 93),Z2006,Z2006⟩,⟨(R (R Z2755 u56 56) u62 62),Z7194,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z388,Z4310,Z388,Z388⟩,⟨Z1314,(R Z5169 u78 78),Z1314,Z1314⟩,⟨(R u43 Z2211 43),Z6202,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3092,(R Z7367 u16 16),Z3092,Z3092⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4700,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1591,Z5374,Z1591,Z1591⟩,⟨(R u109 Z2321 109),Z6788,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,Z7574,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,Z7778,(R u1 Z91 1)⟩,⟨(R u87 Z968 87),(R Z4916 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1879,(R (R (R Z5639 u56 56) u90 90) u120 120),Z1879,Z1879⟩,⟨(R u49 Z2587 49),(R (R Z6993 u28 28) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z277,Z4048,Z277,Z277⟩,⟨(R u87 Z1179 87),(R Z5065 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2046,Z5806,Z2046,Z2046⟩,⟨(R u87 Z2829 87),(R (R Z7253 u28 28) u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z404,(R (R Z4428 u90 90) u93 93),Z404,Z404⟩,⟨(R Z1381 u28 28),(R Z5210 u86 86),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2233 107),Z6316,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3193 126),Z7426,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4747 u56 56) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u64 Z1640 64),(R (R Z5412 u56 56) u120 120),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 Z2357 109),Z6850,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,Z7600,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,Z3758,Z158,Z158⟩,⟨Z1005,(R Z4958 u86 86),Z1005,Z1005⟩,⟨(R u109 Z1925 109),Z5679,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2650 u56 56),(R Z7056 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4132 u78 78) u86 86),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1195 87),(R (R Z5097 u78 78) u86 86),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2079,Z5844,Z2079,Z2079⟩,⟨Z2966,(R Z7299 u16 16),Z2966,Z2966⟩⟩,⟨⟨Z489,(R (R Z4500 u56 56) u120 120),Z489,Z489⟩,⟨Z1468,(R (R Z5254 u56 56) u120 120),Z1468,Z1468⟩,⟨(R u43 Z2249 43),(R (R Z6538 u28 28) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3255,(R (R Z7450 u28 28) u92 92),Z3255,Z3255⟩⟩,⟨⟨(R Z749 u16 16),Z4781,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5455 u86 86) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u128 128),Z6913,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3545,(R (R Z7649 u28 28) u92 92),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z7697,(R u65 Z27 65)⟩,⟨Z822,Z4844,Z822,Z822⟩,⟨Z1784,(R (R (R Z5503 u56 56) u86 86) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2517 113),Z6941,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z191,Z3830,Z191,Z191⟩,⟨(R Z1065 u23 23),(R Z5007 u93 93),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1985,(R (R (R Z5728 u56 56) u93 93) u120 120),Z1985,Z1985⟩,⟨(R u49 Z2700 49),(R Z7177 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z372,Z4216,Z372,Z372⟩,⟨Z1254,(R (R Z5138 u78 78) u93 93),Z1254,Z1254⟩,⟨Z2155,Z6056,Z2155,Z2155⟩,⟨(R u107 Z3035 107),(R Z7349 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4626,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1536,(R (R Z5307 u56 56) u120 120),Z1536,Z1536⟩,⟨(R u45 Z2306 45),(R Z6748 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3375,(R (R Z7529 u28 28) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R (R Z7752 u28 28) u92 92),(R u65 Z62 65)⟩,⟨Z883,(R (R Z4894 u56 56) u120 120),Z883,Z883⟩,⟨Z1856,(R Z5609 u90 90),Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R (R Z6972 u28 28) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1109,Z5044,Z1109,Z1109⟩,⟨Z2017,(R (R Z5757 u56 56) u120 120),Z2017,Z2017⟩,⟨(R u126 Z2768 126),(R (R Z7217 u28 28) u92 92),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z392,(R (R Z4328 u86 86) u93 93),Z392,Z392⟩,⟨Z1324,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1324,Z1324⟩,⟨(R u43 Z2216 43),(R Z6248 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3102 u92 92),(R (R Z7401 u28 28) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z602,(R (R Z4710 u56 56) u120 120),Z602,Z602⟩,⟨(R u87 Z1606 87),(R (R Z5378 u56 56) u120 120),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2325 109),(R (R Z6808 u28 28) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,Z7580,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,Z7787,(R u65 Z115 65)⟩,⟨(R u87 Z980 87),(R Z4924 u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1884,(R Z5644 u90 90),Z1884,Z1884⟩,⟨(R u113 Z2603 113),(R (R Z6999 u28 28) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4076,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1183 87),(R Z5072 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2050,(R (R Z5813 u56 56) u120 120),Z2050,Z2050⟩,⟨(R u87 Z2833 87),Z7258,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4454 u56 56) u90 90) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,(R Z5219 u86 86),Z1397,Z1397⟩,⟨(R u107 Z2237 107),Z6368,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3204 126),Z7431,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4752 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1659,(R (R Z5437 u86 86) u90 90),Z1659,Z1659⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6885 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3495,Z7614,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z162,Z3763,Z162,Z162⟩,⟨Z1019,(R Z4963 u86 86),Z1019,Z1019⟩,⟨Z1955,Z5693,Z1955,Z1955⟩,⟨Z2664,Z7098,Z2664,Z2664⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4146 u78 78) u93 93),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1199 87),(R (R Z5115 u78 78) u90 90),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2086,(R (R Z5853 u56 56) u120 120),Z2086,Z2086⟩,⟨(R u126 Z2973 126),(R Z7308 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4536 u93 93),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1481,(R (R (R Z5264 u56 56) u93 93) u120 120),Z1481,Z1481⟩,⟨(R u107 Z2269 107),(R (R Z6558 u28 28) u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3262 u128 128),Z7455,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z755,Z4796,Z755,Z755⟩,⟨Z1749,(R (R Z5463 u86 86) u93 93),Z1749,Z1749⟩,⟨(R Z2486 u128 128),(R Z6920 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3553,Z7654,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z7663,(R u1 Z4 1)⟩,⟨Z774,(R Z4804 u86 86),Z774,Z774⟩,⟨Z1768,(R Z5482 u86 86),Z1768,Z1768⟩,⟨(R u113 Z2506 113),(R Z6926 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z176,Z3794,Z176,Z176⟩,⟨Z1028,(R Z4986 u90 90),Z1028,Z1028⟩,⟨Z1965,Z5699,Z1965,Z1965⟩,⟨(R Z2675 u120 120),(R (R Z7135 u28 28) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z348,(R Z4166 u78 78),Z348,Z348⟩,⟨Z1215,(R (R Z5121 u78 78) u90 90),Z1215,Z1215⟩,⟨(R Z2098 u120 120),Z5861,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2986,(R (R (R Z7322 u16 16) u28 28) u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u43 Z516 43),(R Z4542 u93 93),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1491,Z5282,Z1491,Z1491⟩,⟨(R u107 Z2274 107),Z6588,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z7464,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R (R Z7733 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R Z827 u78 78),(R Z4856 u93 93),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1827 107),(R (R (R Z5594 u56 56) u90 90) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,Z6950,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z200 1),Z3859,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,(R (R Z5017 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1991,(R Z5735 u93 93),Z1991,Z1991⟩,⟨(R u113 Z2718 113),(R Z7183 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4240 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5151 u78 78),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2179,Z6072,Z2179,Z2179⟩,⟨(R u107 Z3045 107),(R (R (R Z7357 u16 16) u28 28) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z559,Z4676,Z559,Z559⟩,⟨Z1576,(R Z5347 u90 90),Z1576,Z1576⟩,⟨(R u45 Z2312 45),(R Z6765 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3392,Z7536,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R (R Z7766 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R (R Z930 u86 86) u90 90),Z4902,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1866,(R (R (R Z5621 u56 56) u90 90) u120 120),Z1866,Z1866⟩,⟨(R u113 Z2555 113),Z6978,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z258,Z3984,Z258,Z258⟩,⟨Z1114,(R (R Z5051 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2028,(R (R Z5783 u56 56) u120 120),Z2028,Z2028⟩,⟨Z2804,Z7230,Z2804,Z2804⟩⟩,⟨⟨Z397,(R Z4346 u86 86),Z397,Z397⟩,⟨(R Z1329 u28 28),(R Z5186 u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u43 Z2225 43),Z6302,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7414,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4719 u56 56) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1617,(R (R Z5399 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u45 Z2330 45),(R (R Z6839 u28 28) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,(R (R Z7592 u28 28) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z992,Z4936,Z992,Z992⟩,⟨Z1889,(R Z5657 u93 93),Z1889,Z1889⟩,⟨(R u113 Z2614 113),Z7005,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z304,(R (R Z4106 u56 56) u120 120),Z304,Z304⟩,⟨(R u87 Z1188 87),(R Z5083 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2058,(R (R Z5828 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u113 Z2928 113),Z7278,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,(R Z4470 u93 93),Z455,Z455⟩,⟨(R Z1407 u92 92),(R Z5242 u90 90),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨(R (R u126 Z3210 126) u128 128),Z7438,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4758 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1675 u128 128),(R Z5445 u86 86),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6904,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3505,Z7639,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7683,(R u65 Z20 65)⟩,⟨Z809,(R Z4829 u90 90),Z809,Z809⟩,⟨Z1772,(R Z5493 u86 86),Z1772,Z1772⟩,⟨(R u113 Z2510 113),Z6933,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z184,Z3811,Z184,Z184⟩,⟨(R Z1037 u92 92),(R Z4991 u93 93),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1972,Z5706,Z1972,Z1972⟩,⟨(R Z2680 u120 120),Z7140,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z357,(R (R (R Z4174 u56 56) u78 78) u120 120),Z357,Z357⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5126 u78 78) u90 90),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5870 u56 56) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3005 43),(R Z7334 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z525 43),Z4568,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1522,(R (R Z5294 u56 56) u120 120),Z1522,Z1522⟩,⟨(R u107 Z2278 107),Z6716,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3325,(R (R Z7502 u28 28) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z7737 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4873,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R (R Z5599 u90 90) u93 93),Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z6962,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1102,Z5031,Z1102,Z1102⟩,⟨Z1996,(R Z5742 u93 93),Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z7191,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z383,Z4294,Z383,Z383⟩,⟨(R Z1306 u93 93),(R Z5162 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2204,(R Z6170 u16 16),Z2204,Z2204⟩,⟨(R u64 Z3069 64),(R Z7364 u16 16),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4694 u56 56) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1584,(R (R Z5359 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u109 Z2317 109),(R Z6770 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3399,Z7570,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3683,Z7772,(R u65 Z71 65)⟩,⟨Z936,(R (R Z4910 u78 78) u93 93),Z936,Z936⟩,⟨Z1875,(R (R (R Z5634 u56 56) u90 90) u120 120),Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z6984,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,Z4032,Z267,Z267⟩,⟨(R u87 Z1176 87),(R (R Z5060 u78 78) u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2041,(R (R Z5798 u56 56) u120 120),Z2041,Z2041⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R Z7249 u28 28) u92 92),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z401,(R Z4366 u86 86),Z401,Z401⟩,⟨Z1360,(R (R Z5204 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u107 Z2229 107),(R (R Z6310 u28 28) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3145 109),Z7423,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z618,(R Z4736 u86 86),Z618,Z618⟩,⟨Z1627,Z5407,Z1627,Z1627⟩,⟨(R u45 Z2336 45),(R (R Z6846 u28 28) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3463,Z7597,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z146,Z3739,Z146,Z146⟩,⟨Z999,(R (R Z4953 u86 86) u90 90),Z999,Z999⟩,⟨Z1913,(R Z5662 u93 93),Z1913,Z1913⟩,⟨Z2628,Z7014,Z2628,Z2628⟩⟩,⟨⟨Z328,(R Z4126 u78 78),Z328,Z328⟩,⟨(R u87 Z1192 87),(R (R (R Z5089 u78 78) u86 86) u90 90),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2067,Z5836,Z2067,Z2067⟩,⟨Z2946,(R Z7296 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z475,(R (R Z4497 u56 56) u120 120),Z475,Z475⟩,⟨(R Z1411 u92 92),Z5249,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2246 43),Z6458,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3218 64),(R (R Z7447 u28 28) u92 92),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4772,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5450 u56 56) u86 86) u120 120),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2435,Z6909,Z2435,Z2435⟩,⟨Z3521,(R (R Z7646 u28 28) u92 92),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R (R Z7693 u28 28) u92 92),(R u65 Z24 65)⟩,⟨Z813,(R Z4837 u90 90),Z813,Z813⟩,⟨Z1780,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z6937,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z188,Z3821,Z188,Z188⟩,⟨(R Z1041 u92 92),(R Z5003 u93 93),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1981,(R (R (R Z5721 u56 56) u93 93) u120 120),Z1981,Z1981⟩,⟨(R u49 Z2692 49),(R Z7174 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z365,(R Z4196 u86 86),Z365,Z365⟩,⟨(R u87 Z1235 87),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6042,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3028 107),(R Z7341 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4575 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1530,(R (R Z5303 u56 56) u120 120),Z1530,Z1530⟩,⟨(R u45 Z2299 45),Z6727,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3345,(R (R Z7522 u28 28) u92 92),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R (R Z7743 u28 28) u92 92),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4882,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1849,(R (R Z5605 u90 90) u93 93),Z1849,Z1849⟩,⟨(R u49 Z2531 49),Z6967,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1106,(R (R Z5038 u56 56) u120 120),Z1106,Z1106⟩,⟨Z2008,(R (R (R Z5747 u56 56) u93 93) u120 120),Z2008,Z2008⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7205 u28 28) u92 92),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z389,(R (R Z4318 u86 86) u90 90),Z389,Z389⟩,⟨Z1315,(R Z5171 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2212 43),(R Z6234 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3099 u128 128),(R Z7368 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z592,Z4706,Z592,Z592⟩,⟨(R u87 Z1603 87),Z5375,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2322 109),Z6789,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,Z7576,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z7782,(R u1 Z100 1)⟩,⟨(R u87 Z969 87),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1880,(R Z5640 u90 90),Z1880,Z1880⟩,⟨(R u49 Z2588 49),(R (R Z6994 u28 28) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,(R Z4052 u78 78),Z286,Z286⟩,⟨(R u87 Z1180 87),(R Z5068 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2047,(R (R Z5807 u56 56) u120 120),Z2047,Z2047⟩,⟨Z2830,(R (R Z7254 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨Z405,(R Z4432 u90 90),Z405,Z405⟩,⟨(R Z1382 u28 28),(R (R Z5211 u86 86) u93 93),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2234 107),Z6324,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3201 126),Z7428,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4748,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5414 u56 56) u120 120),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6851,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3488,Z7601,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3759,Z159,Z159⟩,⟨Z1008,(R Z4960 u86 86),Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R (R Z5683 u56 56) u120 120),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2651 u56 56),(R Z7059 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z333,(R (R Z4140 u78 78) u90 90),Z333,Z333⟩,⟨(R u87 Z1196 87),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2080,(R (R Z5847 u56 56) u120 120),Z2080,Z2080⟩,⟨(R Z2968 u62 62),(R Z7300 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z500,Z4510,Z500,Z500⟩,⟨Z1471,Z5255,Z1471,Z1471⟩,⟨(R u43 Z2250 43),(R (R Z6540 u28 28) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3258 u128 128),(R (R Z7451 u28 28) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z750,Z4783,Z750,Z750⟩,⟨Z1731,(R (R Z5459 u86 86) u93 93),Z1731,Z1731⟩,⟨Z2483,(R Z6917 u16 16),Z2483,Z2483⟩,⟨Z3546,(R (R Z7650 u28 28) u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,Z7699,(R u65 Z28 65)⟩,⟨Z823,(R (R Z4845 u56 56) u120 120),Z823,Z823⟩,⟨(R u43 Z1789 43),(R (R (R Z5505 u56 56) u86 86) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z6942,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z192,Z3842,Z192,Z192⟩,⟨(R u87 Z1084 87),(R (R (R Z5008 u56 56) u93 93) u120 120),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1986,(R Z5729 u93 93),Z1986,Z1986⟩,⟨(R u113 Z2708 113),(R (R (R Z7178 u16 16) u28 28) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4224,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1255,(R (R Z5142 u78 78) u93 93),Z1255,Z1255⟩,⟨Z2175,(R (R Z6062 u28 28) u92 92),Z2175,Z2175⟩,⟨(R u107 Z3037 107),(R (R (R Z7353 u16 16) u28 28) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4628,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93),(R (R Z5309 u56 56) u120 120),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93)⟩,⟨(R u45 Z2308 45),Z6749,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3380,Z7532,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R (R Z7757 u28 28) u92 92),(R u65 Z63 65)⟩,⟨Z894,Z4895,Z894,Z894⟩,⟨Z1858,(R Z5611 u90 90),Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z6973,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1110,Z5046,Z1110,Z1110⟩,⟨Z2018,(R (R Z5764 u56 56) u120 120),Z2018,Z2018⟩,⟨(R u126 Z2777 126),Z7218,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z393,(R Z4338 u86 86),Z393,Z393⟩,⟨Z1325,(R Z5180 u78 78),Z1325,Z1325⟩,⟨(R u43 Z2218 43),(R Z6270 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7402,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z606,(R (R Z4711 u56 56) u120 120),Z606,Z606⟩,⟨(R u87 Z1607 87),(R (R Z5386 u56 56) u120 120),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2326 109),Z6809,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,Z7584,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,Z7788,(R u65 Z116 65)⟩,⟨Z982,(R Z4926 u93 93),Z982,Z982⟩,⟨Z1885,(R Z5646 u90 90),Z1885,Z1885⟩,⟨(R u113 Z2604 113),Z7001,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4080 u93 93),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1184 87),(R (R Z5075 u78 78) u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2051,Z5815,Z2051,Z2051⟩,⟨(R Z2834 u120 120),Z7260,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4456 u56 56) u90 90) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,(R Z5221 u86 86),Z1398,Z1398⟩,⟨(R u107 Z2238 107),Z6404,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u126 Z3205 126) u128 128),Z7432,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4753 u78 78) u86 86),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1665,(R (R Z5438 u86 86) u90 90),Z1665,Z1665⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6886,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3496,Z7625,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z164,Z3764,Z164,Z164⟩,⟨Z1021,(R Z4965 u86 86),Z1021,Z1021⟩,⟨Z1956,(R (R Z5694 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2668,(R (R Z7108 u28 28) u92 92),Z2668,Z2668⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4148 u78 78) u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1200 87),(R (R (R Z5116 u78 78) u90 90) u93 93),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2088,Z5854,Z2088,Z2088⟩,⟨Z2975,(R (R (R Z7310 u16 16) u28 28) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4537 u56 56) u93 93) u120 120),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1487,(R Z5265 u93 93),Z1487,Z1487⟩,⟨(R u107 Z2270 107),(R (R Z6560 u28 28) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3270 64),Z7456,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z758,Z4798,Z758,Z758⟩,⟨Z1752,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1752,Z1752⟩,⟨(R u49 Z2490 49),(R (R (R Z6922 u16 16) u28 28) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,Z7655,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,Z7665,(R u1 Z8 1)⟩,⟨Z775,(R (R (R Z4809 u56 56) u86 86) u120 120),Z775,Z775⟩,⟨Z1769,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1769,Z1769⟩,⟨(R u113 Z2507 113),(R Z6928 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z178,Z3799,Z178,Z178⟩,⟨Z1031,(R (R (R Z4987 u56 56) u90 90) u120 120),Z1031,Z1031⟩,⟨Z1966,Z5701,Z1966,Z1966⟩,⟨(R Z2676 u120 120),Z7137,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z353,(R Z4168 u78 78),Z353,Z353⟩,⟨Z1218,(R (R Z5122 u78 78) u90 90),Z1218,Z1218⟩,⟨(R Z2099 u120 120),(R (R Z5863 u56 56) u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u126 Z2989 126),(R Z7323 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4544 u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1519,Z5286,Z1519,Z1519⟩,⟨(R u107 Z2275 107),Z6592,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3317,Z7484,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R (R Z7734 u28 28) u92 92),(R u65 Z34 65)⟩,⟨Z828,(R Z4858 u93 93),Z828,Z828⟩,⟨(R u107 Z1828 107),(R Z5595 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),Z6959,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1099,(R (R Z5025 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1993,(R Z5738 u93 93),Z1993,Z1993⟩,⟨(R u113 Z2719 113),(R Z7184 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z380,Z4252,Z380,Z380⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R (R Z5153 u56 56) u78 78) u120 120),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2201,Z6088,Z2201,Z2201⟩,⟨Z3047,(R (R (R Z7358 u16 16) u28 28) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z565,(R (R Z4678 u56 56) u120 120),Z565,Z565⟩,⟨Z1578,(R (R (R Z5348 u56 56) u90 90) u120 120),Z1578,Z1578⟩,⟨(R u109 Z2314 109),(R Z6767 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,Z7567,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,Z7769,(R u65 Z68 65)⟩,⟨(R (R Z931 u86 86) u90 90),(R Z4904 u78 78),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1869,(R (R (R Z5628 u56 56) u90 90) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2556 113),Z6980,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,(R Z4000 u90 90),Z261,Z261⟩,⟨Z1115,(R (R Z5053 u56 56) u120 120),Z1115,Z1115⟩,⟨Z2029,(R (R Z5785 u56 56) u120 120),Z2029,Z2029⟩,⟨(R (R Z2809 u23 23) u56 56),Z7234,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z398,(R Z4348 u86 86),Z398,Z398⟩,⟨(R Z1330 u28 28),(R (R (R Z5187 u56 56) u78 78) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2226 107),Z6304,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7415,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4720 u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u87 Z1618 87),Z5403,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2331 45),(R (R Z6840 u28 28) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,(R (R Z7593 u28 28) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z993,Z4946,Z993,Z993⟩,⟨Z1890,(R Z5658 u93 93),Z1890,Z1890⟩,⟨(R u113 Z2616 113),Z7006,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,(R (R Z4108 u56 56) u120 120),Z309,Z309⟩,⟨(R u87 Z1189 87),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2060,Z5831,Z2060,Z2060⟩,⟨(R u113 Z2934 113),(R Z7293 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,Z4476,Z459,Z459⟩,⟨(R Z1408 u92 92),(R (R (R Z5243 u56 56) u90 90) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2243 43),(R (R Z6454 u28 28) u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3211,Z7440,Z3211,Z3211⟩⟩,⟨⟨Z696,(R (R (R Z4764 u56 56) u78 78) u120 120),Z696,Z696⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5446 u86 86),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6905,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3506,(R (R Z7643 u28 28) u92 92),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R Z7688 u28 28) u92 92),(R u65 Z21 65)⟩,⟨Z810,(R Z4833 u90 90),Z810,Z810⟩,⟨Z1774,(R Z5494 u86 86),Z1774,Z1774⟩,⟨(R u113 Z2511 113),Z6934,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z3813,Z185,Z185⟩,⟨Z1038,Z4996,Z1038,Z1038⟩,⟨Z1973,(R (R (R Z5713 u56 56) u93 93) u120 120),Z1973,Z1973⟩,⟨Z2681,Z7141,Z2681,Z2681⟩⟩,⟨⟨Z359,(R (R (R Z4176 u56 56) u78 78) u120 120),Z359,Z359⟩,⟨(R Z1227 u56 56),(R Z5130 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5972,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3009 43),(R Z7335 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z530 43),Z4572,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1524,Z5298,Z1524,Z1524⟩,⟨Z2294,(R (R Z6721 u28 28) u92 92),Z2294,Z2294⟩,⟨Z3327,Z7503,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z7738 u28 28) u92 92),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4878,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1840,(R (R Z5602 u90 90) u93 93),Z1840,Z1840⟩,⟨(R u49 Z2528 49),Z6963,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1103,(R (R Z5032 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1997,(R (R (R Z5743 u56 56) u93 93) u120 120),Z1997,Z1997⟩,⟨Z2731,(R (R Z7192 u28 28) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z384,(R (R Z4298 u56 56) u120 120),Z384,Z384⟩,⟨Z1312,(R Z5166 u78 78),Z1312,Z1312⟩,⟨Z2205,(R Z6171 u16 16),Z2205,Z2205⟩,⟨(R Z3076 u28 28),(R Z7365 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4696 u56 56) u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1585,Z5362,Z1585,Z1585⟩,⟨(R u109 Z2319 109),(R (R Z6783 u28 28) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3403,Z7571,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z87,Z3684,Z7776,Z87⟩,⟨(R Z959 u23 23),(R Z4911 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1876,(R Z5635 u90 90),Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z6988,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,(R (R Z4034 u56 56) u120 120),Z270,Z270⟩,⟨(R u87 Z1177 87),(R Z5061 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2043,Z5799,Z2043,Z2043⟩,⟨Z2827,(R (R Z7251 u28 28) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z402,(R Z4368 u86 86),Z402,Z402⟩,⟨Z1371,Z5207,Z1371,Z1371⟩,⟨(R u107 Z2230 107),(R (R Z6312 u28 28) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3189 126),(R (R Z7424 u28 28) u92 92),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4738 u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u64 Z1629 64),(R (R Z5408 u56 56) u120 120),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u45 Z2338 45),Z6848,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3464,Z7598,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z148,Z3741,Z148,Z148⟩,⟨Z1001,(R (R Z4955 u86 86) u93 93),Z1001,Z1001⟩,⟨(R u109 Z1918 109),(R (R Z5668 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2642,Z7032,Z2642,Z2642⟩⟩,⟨⟨(R u87 Z329 87),(R Z4128 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1193 87),(R (R Z5090 u78 78) u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2076,(R (R Z5839 u56 56) u120 120),Z2076,Z2076⟩,⟨Z2956,(R (R (R Z7297 u16 16) u28 28) u92 92),Z2956,Z2956⟩⟩,⟨⟨Z476,(R (R Z4498 u56 56) u120 120),Z476,Z476⟩,⟨Z1412,Z5252,Z1412,Z1412⟩,⟨(R u43 Z2247 43),Z6460,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3220 64),(R (R Z7448 u28 28) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4773 u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5451 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z6910,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3525,(R (R Z7647 u28 28) u92 92),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7694 u28 28) u92 92),(R u65 Z25 65)⟩,⟨Z820,(R Z4838 u93 93),Z820,Z820⟩,⟨Z1781,(R Z5500 u86 86),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z6938,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z189,Z3823,Z189,Z189⟩,⟨Z1042,(R Z5004 u93 93),Z1042,Z1042⟩,⟨Z1982,(R Z5722 u93 93),Z1982,Z1982⟩,⟨(R u49 Z2693 49),(R Z7175 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z366,Z4206,Z366,Z366⟩,⟨Z1244,(R Z5135 u78 78),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6044,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3031 107),(R (R (R Z7343 u16 16) u28 28) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4576 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1531,Z5304,Z1531,Z1531⟩,⟨(R u45 Z2300 45),(R Z6732 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3351,(R (R Z7526 u28 28) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R (R Z7744 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4885 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,(R (R Z5607 u90 90) u93 93),Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6969,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3882,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1107,Z5042,Z1107,Z1107⟩,⟨Z2012,(R (R (R Z5749 u56 56) u93 93) u120 120),Z2012,Z2012⟩,⟨(R Z2757 u56 56),Z7207,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z390,(R (R Z4320 u86 86) u90 90),Z390,Z390⟩,⟨Z1316,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1316,Z1316⟩,⟨(R u43 Z2213 43),(R Z6236 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7373 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z593,Z4708,Z593,Z593⟩,⟨Z1604,Z5376,Z1604,Z1604⟩,⟨(R u109 Z2323 109),(R (R Z6796 u28 28) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3436,(R (R Z7578 u28 28) u92 92),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,Z7783,(R u1 Z104 1)⟩,⟨Z970,(R Z4918 u78 78),Z970,Z970⟩,⟨Z1882,(R Z5642 u90 90),Z1882,Z1882⟩,⟨(R u49 Z2591 49),(R (R Z6995 u28 28) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4056,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1181 87),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2048,Z5808,Z2048,Z2048⟩,⟨(R u87 Z2831 87),(R (R Z7255 u28 28) u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4448 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1383 u28 28),(R Z5214 u86 86),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2235 107),Z6334,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3202 126),Z7429,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4750,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1653,Z5416,Z1653,Z1653⟩,⟨(R u109 Z2360 109),Z6852,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,Z7602,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z160,Z3760,Z160,Z160⟩,⟨Z1016,(R Z4961 u86 86),Z1016,Z1016⟩,⟨(R u109 Z1931 109),Z5686,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,Z7073,Z2662,Z2662⟩⟩,⟨⟨(R u87 Z334 87),(R Z4142 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1197 87),(R (R Z5099 u78 78) u86 86),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2082,(R (R Z5849 u56 56) u120 120),Z2082,Z2082⟩,⟨(R Z2971 u62 62),(R Z7303 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4512,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1477,(R Z5262 u93 93),Z1477,Z1477⟩,⟨(R u43 Z2251 43),(R (R Z6552 u28 28) u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3260 u128 128),Z7453,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z752,Z4793,Z752,Z752⟩,⟨Z1742,(R (R (R (R Z5460 u56 56) u86 86) u93 93) u120 120),Z1742,Z1742⟩,⟨(R Z2484 u128 128),(R Z6918 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3547,Z7652,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,Z7701,(R u65 Z29 65)⟩,⟨(R Z824 u78 78),Z4848,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1815 107),(R (R Z5587 u90 90) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),Z6943,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z193,Z3847,Z193,Z193⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z5009 u93 93),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1988,(R Z5732 u93 93),Z1988,Z1988⟩,⟨(R u113 Z2712 113),(R Z7179 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4232,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1257,(R (R Z5143 u78 78) u93 93),Z1257,Z1257⟩,⟨Z2176,(R (R Z6064 u28 28) u92 92),Z2176,Z2176⟩,⟨(R u107 Z3041 107),(R (R (R Z7354 u16 16) u28 28) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4636 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,Z5311,Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z6755,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3382,Z7533,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R (R Z7760 u28 28) u92 92),(R u65 Z64 65)⟩,⟨Z900,Z4897,Z900,Z900⟩,⟨Z1859,(R Z5612 u90 90),Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z6974,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3887,Z247,Z247⟩,⟨Z1111,(R (R Z5047 u56 56) u120 120),Z1111,Z1111⟩,⟨Z2020,(R (R Z5770 u56 56) u120 120),Z2020,Z2020⟩,⟨(R (R Z2783 u86 86) u120 120),Z7223,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z394,(R Z4340 u86 86),Z394,Z394⟩,⟨Z1326,(R Z5182 u78 78),Z1326,Z1326⟩,⟨(R u43 Z2222 43),(R Z6272 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7411,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z609,(R (R Z4712 u56 56) u120 120),Z609,Z609⟩,⟨Z1608,Z5387,Z1608,Z1608⟩,⟨(R u109 Z2327 109),(R (R Z6819 u28 28) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3452,(R (R Z7588 u28 28) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z7791,(R u65 Z117 65)⟩,⟨Z986,Z4931,Z986,Z986⟩,⟨Z1886,(R (R (R Z5647 u56 56) u90 90) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2605 113),Z7002,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4092,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1185 87),(R (R Z5077 u78 78) u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2053,(R (R Z5819 u56 56) u120 120),Z2053,Z2053⟩,⟨(R u49 Z2898 49),Z7261,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4458 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,(R Z5235 u90 90),Z1399,Z1399⟩,⟨(R u107 Z2239 107),Z6408,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u126 Z3206 126) u128 128),(R (R Z7434 u28 28) u92 92),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4755 u78 78) u90 90),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1672 u92 92),(R (R (R (R Z5439 u56 56) u86 86) u90 90) u120 120),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6892,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3498,Z7628,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z172,Z3765,Z172,Z172⟩,⟨Z1022,(R (R Z4980 u90 90) u93 93),Z1022,Z1022⟩,⟨Z1959,Z5695,Z1959,Z1959⟩,⟨Z2669,Z7109,Z2669,Z2669⟩⟩,⟨⟨(R u87 Z342 87),(R Z4152 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1201,(R (R Z5117 u78 78) u90 90),Z1201,Z1201⟩,⟨Z2090,Z5856,Z2090,Z2090⟩,⟨(R u126 Z2978 126),(R Z7311 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z4538 u56 56) u93 93) u120 120),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1488,(R Z5267 u93 93),Z1488,Z1488⟩,⟨(R u107 Z2271 107),Z6580,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3271 64),Z7457,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z767,(R (R Z4800 u86 86) u90 90),Z767,Z767⟩,⟨Z1754,(R Z5476 u86 86),Z1754,Z1754⟩,⟨(R u49 Z2495 49),(R Z6923 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3566,Z7656,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7669,(R u1 Z18 1)⟩,⟨Z776,(R Z4812 u86 86),Z776,Z776⟩,⟨Z1770,(R Z5487 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R Z6929 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z181,Z3800,Z181,Z181⟩,⟨Z1034,(R Z4988 u90 90),Z1034,Z1034⟩,⟨Z1967,(R (R Z5702 u56 56) u120 120),Z1967,Z1967⟩,⟨(R Z2677 u120 120),Z7138,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z354,(R Z4172 u78 78),Z354,Z354⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R (R (R Z5123 u56 56) u78 78) u90 90) u120 120),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R Z2100 u120 120),(R (R Z5865 u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2996 u90 90),(R Z7328 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u43 Z521 43),Z4556,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1520,(R (R Z5288 u56 56) u120 120),Z1520,Z1520⟩,⟨(R u107 Z2276 107),Z6714,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3321,(R (R Z7491 u28 28) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R (R Z7735 u28 28) u92 92),Z35⟩,⟨(R Z829 u78 78),(R (R Z4864 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1830 107),(R Z5597 u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),Z6960,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3861,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1100,Z5026,Z1100,Z1100⟩,⟨Z1994,(R (R (R Z5739 u56 56) u93 93) u120 120),Z1994,Z1994⟩,⟨(R u113 Z2720 113),(R Z7185 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z381,(R Z4270 u93 93),Z381,Z381⟩,⟨(R Z1304 u90 90),(R Z5157 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2202,(R Z6108 u16 16),Z2202,Z2202⟩,⟨Z3052,(R (R (R Z7360 u16 16) u28 28) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4680 u56 56) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1579,(R Z5349 u90 90),Z1579,Z1579⟩,⟨(R u109 Z2315 109),(R Z6768 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3394,(R (R Z7568 u28 28) u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,Z7770,(R u65 Z69 65)⟩,⟨(R Z932 u86 86),(R (R Z4906 u78 78) u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1870,(R Z5629 u90 90),Z1870,Z1870⟩,⟨(R u113 Z2557 113),(R (R Z6982 u28 28) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,Z4012,Z262,Z262⟩,⟨Z1121,Z5055,Z1121,Z1121⟩,⟨Z2032,(R (R Z5792 u56 56) u120 120),Z2032,Z2032⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7238 u28 28) u92 92),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z399,(R (R (R Z4354 u56 56) u86 86) u120 120),Z399,Z399⟩,⟨Z1332,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1332,Z1332⟩,⟨(R u107 Z2227 107),Z6306,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7417,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4733 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1621 u93 93),(R (R Z5404 u56 56) u120 120),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2333 45),(R (R Z6842 u28 28) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3460,(R (R Z7594 u28 28) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,(R (R Z4948 u56 56) u120 120),Z995,Z995⟩,⟨(R u45 Z1892 45),(R (R (R Z5659 u56 56) u93 93) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z7007,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4120,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1190 87),(R Z5085 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2062,(R (R Z5832 u56 56) u120 120),Z2062,Z2062⟩,⟨(R u113 Z2937 113),(R Z7294 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z471,Z4494,Z471,Z471⟩,⟨(R Z1409 u92 92),(R Z5244 u90 90),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2244 43),(R (R Z6456 u28 28) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3213 64),(R (R Z7444 u28 28) u92 92),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4765 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5447 u86 86),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6907 u28 28) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3517,(R (R Z7644 u28 28) u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R (R Z7689 u28 28) u92 92),(R u65 Z22 65)⟩,⟨Z811,(R (R (R Z4834 u56 56) u90 90) u120 120),Z811,Z811⟩,⟨Z1778,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z6935,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z186,Z3817,Z186,Z186⟩,⟨(R Z1039 u92 92),(R (R Z4998 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1975,(R Z5719 u93 93),Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z7142,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,(R Z4188 u78 78),Z360,Z360⟩,⟨(R u87 Z1232 87),(R Z5132 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5992 u28 28) u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3016 43),(R Z7336 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4573 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1525,(R (R Z5299 u56 56) u120 120),Z1525,Z1525⟩,⟨(R u45 Z2297 45),Z6722,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R (R Z7512 u28 28) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,(R (R Z7739 u28 28) u92 92),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4879 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1841,(R (R Z5603 u90 90) u93 93),Z1841,Z1841⟩,⟨(R u49 Z2529 49),Z6964,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1104,Z5033,Z1104,Z1104⟩,⟨Z1999,(R Z5744 u93 93),Z1999,Z1999⟩,⟨Z2734,Z7193,Z2734,Z2734⟩⟩,⟨⟨Z385,(R (R Z4300 u56 56) u120 120),Z385,Z385⟩,⟨Z1313,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1313,Z1313⟩,⟨Z2206,(R Z6172 u16 16),Z2206,Z2206⟩,⟨Z3080,(R Z7366 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4698,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1588,(R (R (R Z5369 u56 56) u93 93) u120 120),Z1588,Z1588⟩,⟨(R u109 Z2320 109),Z6784,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3432,Z7572,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,Z7777,(R u1 Z89 1)⟩,⟨(R u87 Z967 87),(R Z4913 u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1877,(R Z5638 u90 90),Z1877,Z1877⟩,⟨(R u49 Z2586 49),(R (R Z6992 u28 28) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z273,(R (R Z4036 u56 56) u120 120),Z273,Z273⟩,⟨(R u87 Z1178 87),(R (R Z5062 u78 78) u93 93),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2044,(R (R Z5803 u56 56) u120 120),Z2044,Z2044⟩,⟨(R u87 Z2828 87),(R (R Z7252 u28 28) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z403,(R (R Z4426 u90 90) u93 93),Z403,Z403⟩,⟨Z1372,(R (R Z5209 u86 86) u90 90),Z1372,Z1372⟩,⟨(R u107 Z2232 107),Z6314,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3191 126),Z7425,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4740 u93 93),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u64 Z1634 64),Z5411,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u109 Z2356 109),Z6849,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,Z7599,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3756,Z152,Z152⟩,⟨Z1002,(R Z4957 u86 86),Z1002,Z1002⟩,⟨(R u109 Z1924 109),(R (R Z5676 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2648,(R Z7053 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z331,(R (R Z4130 u78 78) u86 86),Z331,Z331⟩,⟨(R u87 Z1194 87),(R (R (R Z5091 u78 78) u86 86) u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2077,(R (R Z5843 u56 56) u120 120),Z2077,Z2077⟩,⟨Z2962,(R Z7298 u16 16),Z2962,Z2962⟩⟩,⟨⟨Z478,(R (R Z4499 u56 56) u120 120),Z478,Z478⟩,⟨Z1467,Z5253,Z1467,Z1467⟩,⟨(R u43 Z2248 43),Z6480,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3237,(R (R Z7449 u28 28) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4780 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5453 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2476,Z6911,Z2476,Z2476⟩,⟨Z3531,(R (R Z7648 u28 28) u92 92),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R (R Z7695 u28 28) u92 92),(R u65 Z26 65)⟩,⟨Z821,Z4841,Z821,Z821⟩,⟨Z1782,(R Z5502 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2516 113),Z6940,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z190,Z3825,Z190,Z190⟩,⟨Z1051,(R Z5006 u93 93),Z1051,Z1051⟩,⟨Z1984,(R Z5724 u93 93),Z1984,Z1984⟩,⟨(R u49 Z2694 49),(R Z7176 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z369,(R Z4210 u93 93),Z369,Z369⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z5137 u78 78),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6052,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3033 107),(R Z7345 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4608 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1533,Z5306,Z1533,Z1533⟩,⟨(R u45 Z2301 45),Z6739,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3357,(R (R Z7527 u28 28) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3660,(R (R Z7746 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4890 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,(R Z5608 u90 90),Z1853,Z1853⟩,⟨(R u113 Z2549 113),Z6971,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,(R (R Z5043 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2015,(R Z5751 u93 93),Z2015,Z2015⟩,⟨(R Z2759 u62 62),Z7215,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z391,(R (R Z4326 u86 86) u93 93),Z391,Z391⟩,⟨Z1317,(R Z5178 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2214 43),(R Z6244 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7375 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z596,(R (R Z4709 u56 56) u120 120),Z596,Z596⟩,⟨Z1605,Z5377,Z1605,Z1605⟩,⟨(R u109 Z2324 109),Z6797,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3437,Z7579,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z113,Z3712,Z7784,Z113⟩,⟨Z971,(R Z4920 u78 78),Z971,Z971⟩,⟨Z1883,(R (R (R Z5643 u56 56) u90 90) u120 120),Z1883,Z1883⟩,⟨(R u113 Z2602 113),(R (R Z6997 u28 28) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4072 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1182 87),(R Z5070 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2049,(R (R Z5811 u56 56) u120 120),Z2049,Z2049⟩,⟨(R u87 Z2832 87),Z7257,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z429,(R Z4452 u90 90),Z429,Z429⟩,⟨(R Z1385 u28 28),(R (R (R Z5218 u56 56) u86 86) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2236 107),Z6336,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3203 126),Z7430,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4751 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1654,(R (R Z5435 u86 86) u90 90),Z1654,Z1654⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6853,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3493,Z7608,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z161,Z3762,Z161,Z161⟩,⟨Z1018,(R (R (R Z4962 u56 56) u86 86) u120 120),Z1018,Z1018⟩,⟨Z1943,(R (R Z5689 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2663,Z7086,Z2663,Z2663⟩⟩,⟨⟨Z335,(R Z4144 u78 78),Z335,Z335⟩,⟨(R u87 Z1198 87),(R (R Z5101 u78 78) u86 86),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2084,Z5851,Z2084,Z2084⟩,⟨(R Z2972 u62 62),(R Z7305 u16 16),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4534 u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1478,(R Z5263 u93 93),Z1478,Z1478⟩,⟨(R u43 Z2252 43),(R (R Z6556 u28 28) u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3261 u128 128),Z7454,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z753,(R (R Z4795 u56 56) u120 120),Z753,Z753⟩,⟨Z1746,(R (R Z5461 u86 86) u93 93),Z1746,Z1746⟩,⟨(R Z2485 u128 128),(R Z6919 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3551,Z7653,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,Z7708,(R u65 Z30 65)⟩,⟨(R Z825 u78 78),(R Z4854 u93 93),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1818 107),(R Z5592 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),Z6944,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1096,(R Z5011 u93 93),Z1096,Z1096⟩,⟨Z1989,(R Z5733 u93 93),Z1989,Z1989⟩,⟨(R u113 Z2713 113),(R Z7180 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4236,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1278,(R (R (R (R Z5144 u56 56) u78 78) u93 93) u120 120),Z1278,Z1278⟩,⟨Z2177,Z6066,Z2177,Z2177⟩,⟨(R u107 Z3042 107),(R (R (R Z7355 u16 16) u28 28) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4660 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1573,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1573,Z1573⟩,⟨(R u45 Z2310 45),Z6756,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3385,Z7534,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R (R Z7763 u28 28) u92 92),(R u65 Z65 65)⟩,⟨Z906,(R (R Z4898 u56 56) u120 120),Z906,Z906⟩,⟨Z1862,(R (R (R Z5613 u56 56) u90 90) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z6975,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z249,Z3976,Z249,Z249⟩,⟨Z1112,Z5048,Z1112,Z1112⟩,⟨Z2021,(R (R Z5775 u56 56) u120 120),Z2021,Z2021⟩,⟨Z2787,(R (R Z7228 u28 28) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z395,(R Z4342 u86 86),Z395,Z395⟩,⟨Z1327,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1327,Z1327⟩,⟨(R u43 Z2223 43),(R Z6280 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,Z7412,Z3105,Z3105⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4717 u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u87 Z1615 87),Z5389,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2328 109),Z6820,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,(R (R Z7589 u28 28) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z7813,(R u65 Z118 65)⟩,⟨Z989,(R (R Z4933 u56 56) u120 120),Z989,Z989⟩,⟨Z1887,(R (R (R Z5649 u56 56) u90 90) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2612 113),Z7003,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4100,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1186 87),(R Z5078 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2054,(R (R Z5824 u56 56) u120 120),Z2054,Z2054⟩,⟨(R u49 Z2902 49),Z7262,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4460 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R (R Z5236 u90 90) u93 93),Z1401,Z1401⟩,⟨(R u107 Z2240 107),(R (R Z6410 u28 28) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u126 Z3207 126) u128 128),Z7435,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4756 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5440 u86 86) u90 90),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6901 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3500,(R (R Z7633 u28 28) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z174,Z3767,Z174,Z174⟩,⟨Z1025,(R Z4981 u90 90),Z1025,Z1025⟩,⟨Z1962,Z5697,Z1962,Z1962⟩,⟨Z2670,(R (R Z7118 u28 28) u92 92),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z343 87),(R Z4156 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1212,(R (R Z5119 u78 78) u90 90),Z1212,Z1212⟩,⟨Z2093,(R (R Z5857 u56 56) u120 120),Z2093,Z2093⟩,⟨(R u126 Z2983 126),(R Z7316 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (R Z4539 u56 56) u93 93) u120 120),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1489,(R (R Z5273 u56 56) u120 120),Z1489,Z1489⟩,⟨(R u107 Z2272 107),Z6582,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3274 64),Z7458,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z772,(R Z4801 u86 86),Z772,Z772⟩,⟨Z1755,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2503 49),(R Z6924 u16 16),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3569,Z7657,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34233 ok34233)
