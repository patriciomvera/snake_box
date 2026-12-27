import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s32356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523833403) (lf 882809985133166652) (lf 57349)) (node (lf 855771350710796430) (lf 1597468) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558541550665770) (lf 113260301500446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003002018649834406036) (lf 1153051255569743955) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 9740205143287027277828) (lf 3187075) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1400875) (lf 6420241635954756255760) (lf 1400875) (lf 1400875)) (node (lf 96111964126363120197550110) (lf 7600923345159537033262) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16980353237) (lf 8560054939110678544396) (lf 16980353237) (lf 16980353237))) (node (node (lf 87420906365067) (lf 3309875) (lf 87420906365067) (lf 87420906365067)) (node (lf 25841409253391) (lf 7084333434206809341976) (lf 25841409253391) (lf 25841409253391)) (node (lf 8412670172895966150788) (lf 112163608428616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 801722101559345172) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816485367955) (lf 1135006070465789980) (lf 102816485367955) (lf 102816485367955)) (node (lf 121509793800333) (lf 1153037514090479652) (lf 121509793800333) (lf 121509793800333)) (node (lf 1076488969238724782) (lf 801731997163995174) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1204359) (lf 68727329366077) (lf 1071984262045827132) (lf 1204359)) (node (lf 1368227) (lf 918841538447507508) (lf 1368227) (lf 1368227)) (node (lf 1126002723126591642) (lf 6863008545114027376684) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728711) (lf 7674593206973476683784) (lf 1728711) (lf 1728711))) (node (node (lf 1006739467) (lf 3293453) (lf 1006739467) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 7084360451406527102992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 140200551866543) (lf 139649654702126) (lf 140200551866543) (lf 140200551866543)) (node (lf 942183) (lf 1062926485121630220) (lf 942183) (lf 942183))) (node (node (lf 7600842263877932630150) (lf 3178813) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458762415) (lf 9298023787849274884120) (lf 131404458762415) (lf 131404458762415)) (node (lf 99135754527527676485877828) (lf 950357387037261832) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742795) (lf 9445615752638705991700) (lf 7315742795) (lf 7315742795))) (node (node (lf 954862087049461892) (lf 3482023) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987412501) (lf 12885426204) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858300559) (lf 1071972721200316458) (lf 114912858300559) (lf 114912858300559)) (node (lf 8657903665) (lf 1071950177185005610) (lf 8657903665) (lf 8657903665)))) (node (node (node (lf 4630814725) (lf 1153060609606910172) (lf 8781695128555888640080) (lf 4630814725)) (node (lf 56628540203047) (lf 1135017070347386952) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723839311917) (lf 9298077842039919706156) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564270233) (lf 7674728314962298044424) (lf 14564270233) (lf 14564270233))) (node (node (lf 1155085) (lf 3522845) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 7527136352371890192400) (lf 33538393350157) (lf 33538393350157)) (node (lf 4362592305) (lf 139650057355316) (lf 4362592305) (lf 4362592305)) (node (lf 1990851) (lf 6494019603950962294798) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398541) (lf 3293509) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781505959233624260750) (lf 900806791724777500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663051) (lf 950363984509779982) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 8707628904894762926116) (lf 8389501029) (lf 8389501029))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 94568603549726) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465169) (lf 1153037515030003762) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 1044931877553012784) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 9597689991) (lf 140204578824383) (lf 9597689991) (lf 9597689991)) (node (lf 1450151) (lf 711647907975233552) (lf 1450151) (lf 1450151)) (node (lf 35738356211759) (lf 6863008546213539004462) (lf 35738356211759) (lf 35738356211759)) (node (lf 1728667) (lf 6493992581253686394892) (lf 1728667) (lf 1728667))) (node (node (lf 112711552835717) (lf 3162411) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 783709901133414424) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1613893) (lf 7822320309438543102010) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 738671706776043540) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674638247921714299016) (lf 3375445) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751783057) (lf 1135001672419213340) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344237589254090412032012) (lf 1071938082557288468) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 1044925280483246116) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 837756402512576650) (lf 107212584484888) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1499317) (lf 100066161770526) (lf 1499317) (lf 1499317)) (node (lf 696403) (lf 140751649374268) (lf 696403) (lf 696403)) (node (lf 9298262528114529304756) (lf 9002947953457562779696) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 155655) (lf 16980599019) (lf 1098982770468175932) (lf 155655)) (node (lf 2080579601) (lf 10940039198) (lf 2080579601) (lf 2080579601)) (node (lf 94905178124557991190806554) (lf 6641611587432091074604) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 729159) (lf 1153055653616320595) (lf 729159) (lf 729159))) (node (node (lf 10268778631) (lf 3285391) (lf 10268778631) (lf 10268778631)) (node (lf 90068884478223274941366282) (lf 7527046280379342618640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115691405487) (lf 9298059828740921819182) (lf 106115691405487) (lf 106115691405487)) (node (lf 778271) (lf 792710504258076684) (lf 778271) (lf 778271))) (node (node (lf 96216999387271) (lf 3506485) (lf 96216999387271) (lf 96216999387271)) (node (lf 34637770711055) (lf 98966247473176) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893181639) (lf 113263388508236) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 882786895388966932) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840616371454885892) (lf 3260771) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 133603213598867) (lf 12214255644) (lf 133603213598867) (lf 133603213598867)) (node (lf 8117504253868195217548) (lf 950363986120392742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 792726996932493354) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1597579) (lf 114852675792889672121417788) (lf 1153052355081388092) (lf 1597579)) (node (lf 10773132750418740527108) (lf 13087719478) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738222026781) (lf 9371765739143089799212) (lf 35738222026781) (lf 35738222026781)) (node (lf 1630359) (lf 8707628889501600137224) (lf 1630359) (lf 1630359))) (node (node (lf 5033287691) (lf 3227925) (lf 5033287691) (lf 5033287691)) (node (lf 33538393350187) (lf 9297969740255699828752) (lf 33538393350187) (lf 33538393350187)) (node (lf 140200551833759) (lf 7084387492795500675124) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 8781505939988143390732) (lf 1892581) (lf 1892581))) (node (node (lf 9346855575561) (lf 3162431) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971431) (lf 112160387203096) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455614601) (lf 1071972718918615048) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 9003056024455457079316) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691175955) (lf 3309941) (lf 3691175955) (lf 3691175955)) (node (lf 64324987297813) (lf 13422362652) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532717199) (lf 116010288382000) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380159482652917808) (lf 9445588743135569625130) (lf 13577380159482652917808) (lf 13577380159482652917808)))) (node (node (node (lf 13221568645) (lf 70927023726655) (lf 9445804952201567518828) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 14228676692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 68723570810909) (lf 116559775957036) (lf 68723570810909) (lf 68723570810909)) (node (lf 680011) (lf 8781587002582412951560) (lf 680011) (lf 680011))) (node (node (lf 24740957888517) (lf 3178789) (lf 24740957888517) (lf 24740957888517)) (node (lf 59927477723173) (lf 9371810759746200797200) (lf 59927477723173) (lf 59927477723173)) (node (lf 8657575985) (lf 105565330604086) (lf 8657575985) (lf 8657575985)) (node (lf 1876069) (lf 9445525677347623534606) (lf 1876069) (lf 1876069))) (node (node (lf 5436219409) (lf 3293515) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622097) (lf 10603446300) (lf 35737416622097) (lf 35737416622097)) (node (lf 15772262603) (lf 1071972719321268238) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 7010555471708161441828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268876937) (lf 3473791) (lf 10268876937) (lf 10268876937)) (node (lf 11437260579116744491030) (lf 6715398556030482104350) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5436416017) (lf 114354779979836) (lf 5436416017) (lf 5436416017)) (node (lf 13724904574675183108148) (lf 1153018270220517424) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10134610055) (lf 1153061708850118846) (lf 10134610055) (lf 10134610055)) (node (lf 15637733513) (lf 837748699420655632) (lf 15637733513) (lf 15637733513)) (node (lf 69823350956079) (lf 7822239238048180518958) (lf 69823350956079) (lf 69823350956079)) (node (lf 1126020867216195738) (lf 7674584201973245181964) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 918828891648401546) (lf 3309867) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062946280693858444) (lf 954846689523630104) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 97926681115941660810297348) (lf 116560715481146) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 9002749779680795328532) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422724115) (lf 3490133) (lf 3422724115) (lf 3422724115)) (node (lf 12953460881) (lf 837765192095219740) (lf 12953460881) (lf 12953460881)) (node (lf 100344827939109294114897932) (lf 950350791846445092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735119) (lf 1153011673150750756) (lf 8523735119) (lf 8523735119))) (node (node (lf 4093878293) (lf 10201096216) (lf 4093878293) (lf 4093878293)) (node (lf 1499289) (lf 9297996769550045495326) (lf 1499289) (lf 1499289)) (node (lf 1728659) (lf 950373883738456132) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 8781713125362212110384) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 548883) (lf 17114816699) (lf 1062957271447273532) (lf 548883)) (node (lf 4362313753) (lf 918828892922937388) (lf 4362313753) (lf 4362313753)) (node (lf 105015911211163) (lf 95669054717996) (lf 105015911211163) (lf 105015911211163)) (node (lf 974931) (lf 7674485120582419595272) (lf 974931) (lf 974931))) (node (node (lf 10268778629) (lf 3514795) (lf 10268778629) (lf 10268778629)) (node (lf 96218878664843) (lf 9371720687753653223440) (lf 96218878664843) (lf 96218878664843)) (node (lf 106115691372703) (lf 9371864819434403758126) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752254075088) (lf 8781442889593360089100) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 113811198713999) (lf 3506487) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510375) (lf 9297978751853001097240) (lf 97318524510375) (lf 97318524510375)) (node (lf 8486430125394151096454) (lf 116562057658446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274569) (lf 1071938082557100052) (lf 7047274569) (lf 7047274569))) (node (node (lf 99516071190661) (lf 3342697) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929061900174174208146) (lf 954865381221548060) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8707854109071898083468) (lf 950356289807319082) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944113) (lf 8707655929791062081578) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 1089541) (lf 141304224768237) (lf 8781695118660283990078) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 13087752250) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570860085) (lf 102266124582956) (lf 68723570860085) (lf 68723570860085)) (node (lf 5973385289) (lf 7674647250169005228040) (lf 5973385289) (lf 5973385289))) (node (node (lf 11476770955) (lf 3408153) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 9297978747454954586128) (lf 24741897609229) (lf 24741897609229)) (node (lf 9371810785588751548574) (lf 7822284277342989189172) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1876131) (lf 8707908114877520871436) (lf 1876131) (lf 1876131))) (node (node (lf 26939175854089) (lf 3375425) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015105872015) (lf 116558433779736) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595131529) (lf 950356287794053132) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 9445831925420820168724) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3219847) (lf 10671562903) (lf 10671562903)) (node (lf 12148170917) (lf 1144027563506122780) (lf 12148170917) (lf 12148170917)) (node (lf 1071971074416656526) (lf 97862910705714) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577896691) (lf 8781713122063677227050) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074183301) (lf 115457138711701987074490430) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 17046986878) (lf 15503581351) (lf 15503581351)) (node (lf 95509714830349899919622172) (lf 9372080991117006307372) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1007643) (lf 6272532573176966791180) (lf 1007643) (lf 1007643))) (node (node (lf 81000834017453136196747268) (lf 3309861) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577771) (lf 113259361976336) (lf 130304007577771) (lf 130304007577771)) (node (lf 141300197744817) (lf 113261912113206) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258149) (lf 1098956382189092878) (lf 7047258149) (lf 7047258149))) (node (node (lf 97316511015049) (lf 3457357) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288702993) (lf 819749693805658140) (lf 3288702993) (lf 3288702993)) (node (lf 1679437) (lf 950350790772703252) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 9002803831672416895012) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080612379) (lf 107212047613968) (lf 2080612379) (lf 2080612379)) (node (lf 12819292339) (lf 6715425577628246376478) (lf 12819292339) (lf 12819292339)) (node (lf 14027448521) (lf 129749620514876) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461525) (lf 8781505959779352690736) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13356032135) (lf 70927023841345) (lf 13356032135) (lf 13356032135)) (node (lf 1351817) (lf 9663905808) (lf 1351817) (lf 1351817)) (node (lf 69823216705591) (lf 7379535394676855488558) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820701) (lf 9002749775282748817420) (lf 6241820701) (lf 6241820701))) (node (node (lf 25840603766799) (lf 3178801) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349391) (lf 86871619387416) (lf 26941189349391) (lf 26941189349391)) (node (lf 125908377215173) (lf 7600959383852160712768) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 9445480644649884631060) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 3424599) (lf 12013723795) (lf 12013723795)) (node (lf 63225610018867) (lf 954858784151683100) (lf 63225610018867) (lf 63225610018867)) (node (lf 112713566560397) (lf 116009483075620) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438094895) (lf 8707800041680603316260) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1302559) (lf 94568939094044) (lf 1302559) (lf 1302559)) (node (lf 1581209) (lf 7600923336363444011038) (lf 1581209) (lf 1581209)) (node (lf 102762089264516544363790356) (lf 1062965524495695952) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 855781789896507442) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1071971067906097212) (lf 1204357)) (node (lf 319523) (lf 810743594935025710) (lf 319523) (lf 319523)) (node (lf 855786745484361882) (lf 7084360466799689891884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777875) (lf 6493992579054663139336) (lf 1777875) (lf 1777875))) (node (node (lf 13490069641) (lf 3326217) (lf 13490069641) (lf 13490069641)) (node (lf 129205167055019) (lf 7084333429808762830864) (lf 129205167055019) (lf 129205167055019)) (node (lf 105015911309487) (lf 116559910174766) (lf 105015911309487) (lf 105015911309487)) (node (lf 17181638864) (lf 855760899175579660) (lf 17181638864) (lf 17181638864))) (node (node (lf 113810124955783) (lf 3440955) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015240155303) (lf 7527136356769936703512) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874309) (lf 138552693194836) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 9445588731040941719572) (lf 15638241481) (lf 15638241481))) (node (node (lf 810731505810817156) (lf 3285391) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661834773) (lf 900825483422728220) (lf 33538661834773) (lf 33538661834773)) (node (lf 100948774286038799349235726) (lf 950367284923760682) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315726417) (lf 855777391849996330) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 1409392645) (lf 139104664527069) (lf 8707908145663846449220) (lf 1409392645)) (node (lf 12148056197) (lf 13087801408) (lf 12148056197) (lf 12148056197)) (node (lf 35738221977645) (lf 105564659515436) (lf 35738221977645) (lf 35738221977645)) (node (lf 14564368585) (lf 1062924286098374664) (lf 14564368585) (lf 14564368585))) (node (node (lf 13624270987) (lf 3375389) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 102264245534736) (lf 59926403964941) (lf 59926403964941)) (node (lf 1581121) (lf 112162266251316) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 8781316789903305113614) (lf 1892515) (lf 1892515))) (node (node (lf 26939175837705) (lf 3547567) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010555477762724118670) (lf 9372080980121890029592) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560226109437932765320) (lf 950350790370050062) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 765702100633337892) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159251) (lf 3441021) (lf 12282159251) (lf 12282159251)) (node (lf 134702322573477) (lf 6420241643651337650206) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523156041) (lf 1044951123972915250) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315699) (lf 801737494722134064) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1105927) (lf 141304358985919) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 7084234350616960499728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356244535) (lf 7600869301964008489006) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056413) (lf 7010429357724455305228) (lf 2056413) (lf 2056413))) (node (node (lf 112711552835723) (lf 3227943) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390243469) (lf 139647641436176) (lf 97318390243469) (lf 97318390243469)) (node (lf 614467) (lf 7822284280641524072506) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 9445795893325266255886) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697043081) (lf 3440975) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751783085) (lf 918828887084204060) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 950363984912433172) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 9002812838871671652388) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671579275) (lf 10939924496) (lf 10671579275) (lf 10671579275)) (node (lf 16577454263) (lf 7600869293167915466782) (lf 16577454263) (lf 16577454263)) (node (lf 114912724066449) (lf 134148203896892) (lf 114912724066449) (lf 114912724066449)) (node (lf 1135041812513980628) (lf 9445615768031868780592) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 9739988966106397196292) (lf 141304359002305) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1908913) (lf 7084261372214724771856) (lf 1908913) (lf 1908913)) (node (lf 34638307647519) (lf 102266258800686) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810645) (lf 6567806579146423091212) (lf 1810645) (lf 1810645))) (node (node (lf 81604190059559036492267526) (lf 3162419) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026184060967) (lf 94568200896536) (lf 61026184060967) (lf 61026184060967)) (node (lf 8412670172896167502018) (lf 113262583201856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 9445498659048394145812) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801122323) (lf 3359067) (lf 46732801122323) (lf 46732801122323)) (node (lf 92487031301390908245950482) (lf 837768490630152220) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306960662733) (lf 1044951123033391140) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203773452463) (lf 9003074047650059616292) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87421510402190) (lf 109964249595932) (lf 87421510402190) (lf 87421510402190)) (node (lf 34638710399019) (lf 9371810767442782191646) (lf 34638710399019) (lf 34638710399019)) (node (lf 121510330671253) (lf 1071984268823871592) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523849851) (lf 1098976173398392882) (lf 8523849851) (lf 8523849851)))))) (node (node (node (node (node (lf 90117) (lf 8255266875) (lf 936853181466918972) (lf 90117)) (node (lf 2080612377) (lf 138551552344092) (lf 2080612377) (lf 2080612377)) (node (lf 94905178124558541550665754) (lf 116558836432926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9002984002601856041108) (lf 1153051261139943532) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 84122371432583) (lf 3195139) (lf 84122371432583) (lf 84122371432583)) (node (lf 32438747504683) (lf 6641602564839673528336) (lf 32438747504683) (lf 32438747504683)) (node (lf 96114251527134608856891438) (lf 105564793733166) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 16980353229) (lf 8707628891700623392780) (lf 16980353229) (lf 16980353229))) (node (node (lf 96216999387275) (lf 3375413) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810471) (lf 95667712540696) (lf 61026049810471) (lf 61026049810471)) (node (lf 1630279) (lf 116561655005256) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 7674647256766074994708) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801122309) (lf 3162467) (lf 46732801122309) (lf 46732801122309)) (node (lf 133603213615283) (lf 1144013269854748700) (lf 133603213615283) (lf 133603213615283)) (node (lf 130305886822541) (lf 950352991003951142) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696787118) (lf 1062940778772791334) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 1597575) (lf 114852675792889672658419804) (lf 1071986461069115452) (lf 1597575)) (node (lf 1400995) (lf 12080930868) (lf 1400995) (lf 1400995)) (node (lf 9224227823600260169882) (lf 7527091331768779194412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023635) (lf 6494019600652427411464) (lf 2023635) (lf 2023635))) (node (node (lf 2885787659) (lf 3162383) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 7527082309176361648144) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140200551866527) (lf 9372080992216517935150) (lf 140200551866527) (lf 140200551866527)) (node (lf 942187) (lf 1071933684510588940) (lf 942187) (lf 942187))) (node (node (lf 7600842271574581174410) (lf 3244349) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403519221903) (lf 9371810764144247308312) (lf 131403519221903) (lf 131403519221903)) (node (lf 99135164195684672269221896) (lf 116007604027400) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742763) (lf 8560226080294565445652) (lf 7315742763) (lf 7315742763))) (node (node (lf 954862087250813060) (lf 3506545) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33538661720085) (lf 1135012667535654940) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858267791) (lf 1098994318964588586) (lf 114912858267791) (lf 114912858267791)) (node (lf 7047094321) (lf 1098971775351881770) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 9463472261) (lf 1139548161054703836) (lf 8781713142954398154832) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 13691805772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 68723839311901) (lf 9371864818334892130348) (lf 68723839311901) (lf 68723839311901)) (node (lf 778333) (lf 9002893888271801679880) (lf 778333) (lf 778333))) (node (node (lf 24740957921293) (lf 3408159) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477755949) (lf 7600923328666862616592) (lf 59927477755949) (lf 59927477755949)) (node (lf 4362575921) (lf 7084387493895012302902) (lf 4362575921) (lf 4362575921)) (node (lf 1990819) (lf 765690006005432334) (lf 1990819) (lf 1990819))) (node (node (lf 3288473609) (lf 3342661) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 918821190502694940) (lf 1450033) (lf 1450033)) (node (lf 5302231115) (lf 950367283044712462) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 8781415881189735350308) (lf 8389501005) (lf 8389501005))) (node (node (lf 1677893641) (lf 3383707) (lf 1677893641) (lf 1677893641)) (node (lf 1098977826827436180) (lf 9297933719155262193694) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5436448841) (lf 104459175182396) (lf 5436448841) (lf 5436448841)) (node (lf 64328208916533) (lf 1062946276330930224) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 10134560903) (lf 1153061709118619886) (lf 10134560903) (lf 10134560903)) (node (lf 15637815463) (lf 774698303697944592) (lf 15637815463) (lf 15637815463)) (node (lf 35738356211743) (lf 7084369475098456277038) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 6567779557548658819084) (lf 2056395) (lf 2056395))) (node (node (lf 774698310208405636) (lf 3195179) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 864774695634042904) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 46734412161093) (lf 109963645616186) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 7674584206371291693076) (lf 15638241445) (lf 15638241445))) (node (node (lf 936845489248256136) (lf 3391829) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12953460909) (lf 1144008871808172060) (lf 12953460909) (lf 12953460909)) (node (lf 100344827885064449117683724) (lf 1071972719723921428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298226494919463764140) (lf 1062939679261163556) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15944730714125) (lf 864780748853870616) (lf 15944730714125) (lf 15944730714125)) (node (lf 12282405017) (lf 9371765731446508404766) (lf 12282405017) (lf 12282405017)) (node (lf 1745107) (lf 950373883335802942) (lf 1745107) (lf 1745107)) (node (lf 1135041811574325428) (lf 9445669811227397324848) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 548871) (lf 16980598971) (lf 1153025966801928252) (lf 548871)) (node (lf 4362330137) (lf 13087522846) (lf 4362330137) (lf 4362330137)) (node (lf 105015911276715) (lf 6862972516317008347180) (lf 105015911276715) (lf 105015911276715)) (node (lf 974937) (lf 630578718649188360) (lf 974937) (lf 974937))) (node (node (lf 84122371432581) (lf 3293443) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 7600833256674315042832) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 106115691405471) (lf 9371846805035894243374) (lf 106115691405471) (lf 106115691405471)) (node (lf 17248788697) (lf 7674638245168773726220) (lf 17248788697) (lf 17248788697))) (node (node (lf 113809185431687) (lf 3359031) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123585063) (lf 9371756720948718764056) (lf 61027123585063) (lf 61027123585063)) (node (lf 13490512007) (lf 116561923440716) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 936830091722719252) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840616371656237060) (lf 3309923) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6863008549520194945170) (lf 1144014369366392860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8707800064226900869260) (lf 1062965521677123622) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976881) (lf 7010555475006696325162) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 1335443) (lf 114852565098911132447113276) (lf 1153055653616320572) (lf 1335443)) (node (lf 10773348927599370608674) (lf 864793393975787578) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 68723839311931) (lf 7527109346167288709164) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023575) (lf 792708305234821128) (lf 2023575) (lf 2023575))) (node (node (lf 5033517067) (lf 3277077) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131661) (lf 7084369458605781860368) (lf 26941055131661) (lf 26941055131661)) (node (lf 140200551768223) (lf 102266661453876) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925349) (lf 8707745985290935238668) (lf 1925349) (lf 1925349))) (node (node (lf 1140973581) (lf 3211583) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904783) (lf 9298077831044803428376) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107132035269) (lf 950337596096102412) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 9445777882225291624468) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691241495) (lf 3252619) (lf 3691241495) (lf 3691241495)) (node (lf 11363716799950764785700) (lf 13690830876) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 131405532684431) (lf 1062965522348212272) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380158383141290032) (lf 9445615764733333897258) (lf 13577380158383141290032) (lf 13577380158383141290032)))) (node (node (node (lf 10000375941) (lf 115457138711704186634747998) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1135023667417153620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570745373) (lf 9298113870836938735660) (lf 68723570745373) (lf 68723570745373)) (node (lf 1007699) (lf 9002947931467330224136) (lf 1007699) (lf 1007699))) (node (node (lf 42334217805837) (lf 3195173) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 109960827043856) (lf 59926403915789) (lf 59926403915789)) (node (lf 11806492703664705601584) (lf 9371810780636921724982) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7315726437) (lf 801718803024461838) (lf 7315726437) (lf 7315726437))) (node (node (lf 79724190736521) (lf 3375437) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477615) (lf 1144001175226662940) (lf 4362477615) (lf 4362477615)) (node (lf 13758980235) (lf 1098994317085540366) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 7674638258362913259556) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14563877013) (lf 3506559) (lf 14563877013) (lf 14563877013)) (node (lf 11437512784544503578662) (lf 6862972508620426952734) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 114912858317001) (lf 116012436029500) (lf 114912858317001) (lf 114912858317001)) (node (lf 112434676543674628493180980) (lf 7231979457584931782704) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 11208351879) (lf 1148555360443678910) (lf 11208351879) (lf 11208351879)) (node (lf 1450149) (lf 864770297587531792) (lf 1450149) (lf 1450149)) (node (lf 69823350956063) (lf 100067235512366) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 8560027917512914272268) (lf 1810525) (lf 1810525))) (node (node (lf 918828891447050372) (lf 3326251) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 10200776728) (lf 1433647) (lf 1433647)) (node (lf 97926681115943859833552900) (lf 138550948364346) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 747678906030800916) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 864786790262095900) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306155323595) (lf 950352990869733412) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735087) (lf 8707718976887310499876) (lf 8523735087) (lf 8523735087))) (node (node (lf 4093878285) (lf 13087473688) (lf 4093878285) (lf 4093878285)) (node (lf 1581237) (lf 9371783745845017919518) (lf 1581237) (lf 1581237)) (node (lf 1744981) (lf 1062965523690389572) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 9003074054247129382960) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16846315707) (lf 1071964470836232252) (lf 77978150488493595035746308)) (node (lf 4362313745) (lf 918841537910636588) (lf 4362313745) (lf 4362313745)) (node (lf 138001528610987) (lf 9297942734051098345516) (lf 138001528610987) (lf 138001528610987)) (node (lf 974919) (lf 666607515668217864) (lf 974919) (lf 974919))) (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (node (lf 102815948431499) (lf 6641611572038928285712) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200686117047) (lf 113261375242286) (lf 140200686117047) (lf 140200686117047)) (node (lf 14765719760) (lf 9002803818478277361676) (lf 14765719760) (lf 14765719760))) (node (node (lf 96217938911371) (lf 3522871) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155307) (lf 7084387477402337886232) (lf 105015240155307) (lf 105015240155307)) (node (lf 1646665) (lf 138552290541646) (lf 1646665) (lf 1646665)) (node (lf 7047258185) (lf 1098959680723976212) (lf 7047258185) (lf 7047258185))) (node (node (lf 117108257235077) (lf 3178861) (lf 117108257235077) (lf 117108257235077)) (node (lf 8929061901273685835922) (lf 12482723868) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1695823) (lf 950357389318963242) (lf 1695823) (lf 1695823)) (node (lf 8657952817) (lf 9445525692740786323498) (lf 8657952817) (lf 8657952817)))) (node (node (node (lf 872488965) (lf 139105067245805) (lf 8781713133058793504830) (lf 872488965)) (node (lf 12148121765) (lf 1144016570873266234) (lf 12148121765) (lf 12148121765)) (node (lf 33539064438813) (lf 9297996777246626889772) (lf 33539064438813) (lf 33539064438813)) (node (lf 5973385241) (lf 882780298319200264) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624254603) (lf 3424537) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 7084387473004291375120) (lf 59926403964965) (lf 59926403964965)) (node (lf 9371810785588751483038) (lf 105565196386356) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1925351) (lf 9003074034455920082956) (lf 1925351) (lf 1925351))) (node (node (lf 44531361898505) (lf 3408193) (lf 44531361898505) (lf 44531361898505)) (node (lf 131404458746023) (lf 9298113859841822457880) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035209) (lf 116007872462860) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 9445480653445977653284) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893319) (lf 3375485) (lf 10268893319) (lf 10268893319)) (node (lf 12148170901) (lf 14227767324) (lf 12148170901) (lf 12148170901)) (node (lf 1071971074416623758) (lf 950363986925699122) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16846332147) (lf 9003074050948594499626) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13221666949) (lf 115457101795695841518534718) (lf 13221666949) (lf 13221666949)) (node (lf 12282290311) (lf 17047249022) (lf 12282290311) (lf 12282290311)) (node (lf 95509714816837451367415836) (lf 6715425586424339398702) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 104576584825608356753915930) (lf 6493893502061884063756) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000834017453136398098436) (lf 3326245) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 95119232770189) (lf 9371873810140984098832) (lf 95119232770189) (lf 95119232770189)) (node (lf 17248559281) (lf 116560447045686) (lf 17248559281) (lf 17248559281)) (node (lf 7315693637) (lf 7674701296663068655630) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697059465) (lf 3490125) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477585) (lf 837764092583575580) (lf 4362477585) (lf 4362477585)) (node (lf 42336231399437) (lf 950352989795991572) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590605) (lf 9445525689442251440164) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3959660571) (lf 774698305241579536) (lf 3959660571) (lf 3959660571)) (node (lf 12282388647) (lf 6862999530218191224862) (lf 12282388647) (lf 12282388647)) (node (lf 114912858284177) (lf 129756532932668) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664461493) (lf 9002866888664269963312) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 7305658333200028598407) (lf 8658083905) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1908901) (lf 6346391609265000529936) (lf 1908901) (lf 1908901)) (node (lf 34638576082975) (lf 7527109347266800336942) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389369933) (lf 9445471633052583362572) (lf 8389369933) (lf 8389369933))) (node (node (lf 43432789811215) (lf 3211569) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026184060971) (lf 9297870665461944008728) (lf 61026184060971) (lf 61026184060971)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 6494019607249497178132) (lf 1892455) (lf 1892455))) (node (node (lf 12013756563) (lf 3473751) (lf 12013756563) (lf 12013756563)) (node (lf 63225878454323) (lf 11677319196) (lf 63225878454323) (lf 63225878454323)) (node (lf 130305886871693) (lf 950363985986175012) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773485263) (lf 8707908128071660404772) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 4228112399) (lf 102265520603164) (lf 4228112399) (lf 4228112399)) (node (lf 105565331554456) (lf 7822284265248361283614) (lf 105565331554456) (lf 105565331554456)) (node (lf 102762974726248130400632852) (lf 1071972723750453328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 936846584397135922) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1335429) (lf 70926889558125) (lf 1098992666072973372) (lf 1335429)) (node (lf 352291) (lf 878300895061114926) (lf 352291) (lf 352291)) (node (lf 1126004372998078634) (lf 7527082324569524437036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777863) (lf 738665109706276872) (lf 1777863) (lf 1777863))) (node (node (lf 13490135177) (lf 3178765) (lf 13490135177) (lf 13490135177)) (node (lf 6862972516324592599178) (lf 95667175669776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 105015911309471) (lf 9298113871936450363438) (lf 105015911309471) (lf 105015911309471)) (node (lf 843877) (lf 882782497342455820) (lf 843877) (lf 843877))) (node (node (lf 113811198828687) (lf 3473723) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524477583) (lf 7600923333064909127704) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120437257) (lf 139652204838996) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 7674728321559367811092) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 954846693886673028) (lf 3375473) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325524299827) (lf 918839882200645660) (lf 64325524299827) (lf 64325524299827)) (node (lf 100949364644900102929465358) (lf 950373881993625642) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315726385) (lf 936842186350624810) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 2483134469) (lf 9445872513900345131228) (lf 8781713136357328388164) (lf 2483134469)) (node (lf 99517413499013) (lf 1135014321366990912) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738221977629) (lf 109962706092076) (lf 35738221977629) (lf 35738221977629)) (node (lf 14564368537) (lf 1098953083654209544) (lf 14564368537) (lf 14564368537))) (node (node (lf 11476885643) (lf 3391773) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350181) (lf 9297996761853464100880) (lf 33538393350181) (lf 33538393350181)) (node (lf 35738356260913) (lf 113261777895476) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990891) (lf 6272631653468280750094) (lf 1990891) (lf 1990891))) (node (node (lf 44531361882121) (lf 3178821) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959783715651750) (lf 774706000279355420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262138234951729288) (lf 950352989393338382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 7010528450110397169700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546503) (lf 3473789) (lf 10671546503) (lf 10671546503)) (node (lf 12148056213) (lf 6641602572536254922782) (lf 12148056213) (lf 12148056213)) (node (lf 5436465229) (lf 1062965522482430002) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 855780690384879664) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 141304358953199) (lf 1006706695) (lf 1006706695)) (node (lf 11879637157) (lf 7526956208386795044880) (lf 11879637157) (lf 11879637157)) (node (lf 35738356244527) (lf 7822230230848925761582) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810587) (lf 9002677717688710758412) (lf 1810587) (lf 1810587))) (node (node (lf 95117487743109) (lf 3260711) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 9372080975723843518480) (lf 130304007577741) (lf 130304007577741)) (node (lf 1614019) (lf 105565599039546) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 6272631656766815633428) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559501) (lf 3457359) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524526737) (lf 927836086473162780) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162573) (lf 950373880517230612) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 9445534696641506197540) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12550660251) (lf 9664225296) (lf 12550660251) (lf 12550660251)) (node (lf 105015642841255) (lf 98966650126366) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027432081) (lf 134154579509308) (lf 14027432081) (lf 14027432081)) (node (lf 1135041812513980596) (lf 8560226095687728234544) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 9740205138888510980100) (lf 17249067201) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637815433) (lf 86871082516496) (lf 15637815433) (lf 15637815433)) (node (lf 69823216672815) (lf 9297996778346138517550) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810637) (lf 765688906493804556) (lf 1810637) (lf 1810637))) (node (node (lf 81605370723237347941498886) (lf 3195187) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 9297933715856727310360) (lf 34637904994319) (lf 34637904994319)) (node (lf 7822338331541218279556) (lf 116561118134336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 792714902304587796) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004497941) (lf 3391835) (lf 29139004497941) (lf 29139004497941)) (node (lf 92487031319405306755432466) (lf 864790088797028380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510062301325) (lf 1062965521542905892) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773255855) (lf 9445795905419894161444) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 104464276209814) (lf 286748) (lf 104464276209814) (lf 104464276209814)) (node (lf 33539064487979) (lf 109961766567966) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704470204565) (lf 1099005866588143720) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615675) (lf 1153019369732145202) (lf 8389615675) (lf 8389615675)))))) (node (node (node (node (node (lf 548869) (lf 17114833147) (lf 1062953972912341052) (lf 548869)) (node (lf 2080612369) (lf 139651063988252) (lf 2080612369) (lf 2080612369)) (node (lf 94905178124558541550600218) (lf 138549069316126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002017000365523092) (lf 1153052355081388115) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 9731907719) (lf 3219847) (lf 9731907719) (lf 9731907719)) (node (lf 90067113590792198824411146) (lf 6715389541134645952528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 96114251527134608856825886) (lf 9298023799943902789678) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 778319) (lf 8781415867995595816972) (lf 778319) (lf 778319))) (node (node (lf 113809185431691) (lf 3391797) (lf 113809185431691) (lf 113809185431691)) (node (lf 61027123585067) (lf 9297942723055982067736) (lf 61027123585067) (lf 61027123585067)) (node (lf 5302198343) (lf 138551887888456) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 9002812830075578630164) (lf 16040911047) (lf 16040911047))) (node (node (lf 83417800140907063963435012) (lf 3195235) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816619585683) (lf 837769590141796380) (lf 102816619585683) (lf 102816619585683)) (node (lf 130306960629901) (lf 950357389050527782) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144045712428351662) (lf 1071947978161750054) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 1204363) (lf 114852675792889672658419772) (lf 1099008059235991612) (lf 1204363)) (node (lf 1466531) (lf 13087703092) (lf 1466531) (lf 1466531)) (node (lf 35738222026805) (lf 100067101294636) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728663) (lf 765686707470549000) (lf 1728663) (lf 1728663))) (node (node (lf 5033271307) (lf 3293455) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 7600869285471334072336) (lf 1417261) (lf 1417261)) (node (lf 105015642808479) (lf 6863008549512073887796) (lf 105015642808479) (lf 105015642808479)) (node (lf 876611) (lf 1098955282677465100) (lf 876611) (lf 876611))) (node (node (lf 7600842271574581174406) (lf 3277117) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904807) (lf 109961363914776) (lf 105015105904807) (lf 105015105904807)) (node (lf 99135754527527676485877768) (lf 950373879711924232) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960523) (lf 8781587009179482718228) (lf 7449960523) (lf 7449960523))) (node (node (lf 2080579607) (lf 3178869) (lf 2080579607) (lf 2080579607)) (node (lf 64325524299813) (lf 1144019866924613660) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405666967695) (lf 1153037514493132842) (lf 131405666967695) (lf 131405666967695)) (node (lf 8657707057) (lf 1153014971685634090) (lf 8657707057) (lf 8657707057)))) (node (node (node (lf 10000343173) (lf 1153060609204256988) (lf 9445804936808404729936) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 1135019269370642508) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 33538661785629) (lf 113261241024556) (lf 33538661785629) (lf 33538661785629)) (node (lf 761931) (lf 8560226073697495678984) (lf 761931) (lf 761931))) (node (node (lf 42333143965709) (lf 3473695) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416781) (lf 105562780467216) (lf 59926672416781) (lf 59926672416781)) (node (lf 70922862567473) (lf 102266795671606) (lf 70922862567473) (lf 70922862567473)) (node (lf 1597603) (lf 8707628892800135020558) (lf 1597603) (lf 1597603))) (node (node (lf 5435957257) (lf 3408201) (lf 5435957257) (lf 5435957257)) (node (lf 26941189365777) (lf 927828389891653660) (lf 26941189365777) (lf 26941189365777)) (node (lf 99740291179273090748661770) (lf 1044951121556996110) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389500973) (lf 9445498667844487168036) (lf 8389500973) (lf 8389500973))) (node (node (lf 10330573011789929414664) (lf 3408255) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499191) (lf 9371720695450234617886) (lf 1499191) (lf 1499191)) (node (lf 44535388905489) (lf 116011227922492) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724936101522781798484) (lf 1071953475719888944) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 11208302727) (lf 1153061709118619838) (lf 11208302727) (lf 11208302727)) (node (lf 1368201) (lf 783705503086903312) (lf 1368201) (lf 1368201)) (node (lf 69823350956087) (lf 7527091332868290822190) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 738667308729532428) (lf 1663131) (lf 1663131))) (node (node (lf 918813498284261508) (lf 3244331) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062946280693907596) (lf 900803493189877784) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734143692805) (lf 112162668904506) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 8707601874500905631764) (lf 16443613413) (lf 16443613413))) (node (node (lf 936845489248239752) (lf 3424597) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879686289) (lf 810743593928343580) (lf 11879686289) (lf 11879686289)) (node (lf 100344827939109294114947084) (lf 1098994317488193556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 1071946878650122276) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 33537051025421) (lf 10200834072) (lf 33537051025421) (lf 33537051025421)) (node (lf 1581239) (lf 7084387480700872769566) (lf 1581239) (lf 1581239)) (node (lf 1728707) (lf 1044951124778221630) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 8707908134668730171440) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 155659) (lf 17114816755) (lf 936856480001851452) (lf 155659)) (node (lf 4362330129) (lf 1134996726899245086) (lf 4362330129) (lf 4362330129)) (node (lf 105015911276699) (lf 7084333445201925619756) (lf 105015911276699) (lf 105015911276699)) (node (lf 729111) (lf 7674476113383164837896) (lf 729111) (lf 729111))) (node (node (lf 9731907717) (lf 3318163) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 94567664025616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200686117051) (lf 112161863598126) (lf 140200686117051) (lf 140200686117051)) (node (lf 17248788689) (lf 8560081960708442816524) (lf 17248788689) (lf 17248788689))) (node (node (lf 96217938927759) (lf 3408183) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049777679) (lf 7084369463003828371480) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893165191) (lf 138552156323916) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 1044916484390223892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190675) (lf 3342691) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929061901273753084066) (lf 864793387331960860) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8707854109071898132620) (lf 1071972720931880998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8657952873) (lf 7674638261661448142890) (lf 8657952873) (lf 8657952873)))) (node (node (node (lf 1597587) (lf 114852675792886373586534460) (lf 8781532989073698357310) (lf 1597587)) (node (lf 10773348923200854310916) (lf 12482723875) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 33539064504365) (lf 7600896322462261133356) (lf 33539064504365) (lf 33539064504365)) (node (lf 1108004269683425430) (lf 7674638242969750470664) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 9597722763) (lf 3293461) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416811) (lf 7600878292670588829712) (lf 59926672416811) (lf 59926672416811)) (node (lf 7084410014100092207262) (lf 7379562419573154644020) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1990885) (lf 8707800028486463782924) (lf 1990885) (lf 1990885))) (node (node (lf 26939175854093) (lf 3244351) (lf 26939175854093) (lf 26939175854093)) (node (lf 131404458746027) (lf 113259898847256) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912455598217) (lf 950349690724188172) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 9445795896623801139220) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691175943) (lf 3449251) (lf 3691175943) (lf 3691175943)) (node (lf 11363716799950764785684) (lf 1135019264605519900) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1071971074416656582) (lf 97862105399346) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1990771) (lf 8707800044979138199594) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074117765) (lf 115457138711704186634616894) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 16912769148) (lf 12282355879) (lf 12282355879)) (node (lf 95507501207548606221221916) (lf 138550008840236) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1007691) (lf 9445669789237164769288) (lf 1007691) (lf 1007691))) (node (node (lf 80999653353768227677749252) (lf 3227941) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59927477723149) (lf 112159850332176) (lf 59927477723149) (lf 59927477723149)) (node (lf 12953575601) (lf 109963377180726) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 1062927584633257998) (lf 7852597349) (lf 7852597349))) (node (node (lf 97316511015053) (lf 3391821) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288719377) (lf 783720896249823260) (lf 3288719377) (lf 3288719377)) (node (lf 13893197963) (lf 1153037512614084622) (lf 13893197963) (lf 13893197963)) (node (lf 139104127639757) (lf 8560081973902582349860) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 972861642219094152) (lf 3539327) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11437512784544503578646) (lf 7084333437505344225310) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14027448525) (lf 127550328823868) (lf 14027448525) (lf 14027448525)) (node (lf 139104664576213) (lf 7674701315354766327856) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13355835527) (lf 2105473) (lf 13355835527) (lf 13355835527)) (node (lf 11879620745) (lf 900799095143366672) (lf 11879620745) (lf 11879620745)) (node (lf 34638576148527) (lf 9297978763947629002798) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 8707601870102859120652) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828891648401540) (lf 3457327) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189349415) (lf 6346391613663047041048) (lf 26941189349415) (lf 26941189349415)) (node (lf 117111747322053) (lf 139650460008506) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 7674593213570546450452) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 918829986595848220) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 950356289404665892) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 9445588739837034741796) (lf 7449731119) (lf 7449731119))) (node (node (lf 33537050976269) (lf 1135014318682636312) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953493657) (lf 7379562407478526738462) (lf 12953493657) (lf 12953493657)) (node (lf 64327135043605) (lf 1071972722945146948) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 9445795912016963928112) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1106053) (lf 16846250171) (lf 1044949469739221052) (lf 1106053)) (node (lf 4362280977) (lf 13087637548) (lf 4362280977) (lf 4362280977)) (node (lf 102816351084699) (lf 9371729710346070769708) (lf 102816351084699) (lf 102816351084699)) (node (lf 974871) (lf 7674512142180183867400) (lf 974871) (lf 974871))) (node (node (lf 10268844169) (lf 3178761) (lf 10268844169) (lf 10268844169)) (node (lf 129205167038635) (lf 6715398548333900709904) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115691307167) (lf 9298086850338686091310) (lf 106115691307167) (lf 106115691307167)) (node (lf 17181671640) (lf 9445525676248111906828) (lf 17181671640) (lf 17181671640))) (node (node (lf 113810124955787) (lf 3359035) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524510351) (lf 102264782405656) (lf 97318524510351) (lf 97318524510351)) (node (lf 40136939708425) (lf 139651802185806) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 1153002877057728532) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136316053) (lf 3244397) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 1135009369000722460) (lf 1482805) (lf 1482805)) (node (lf 61028331806735) (lf 116009885728810) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449747505) (lf 801734196187250730) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 2483101701) (lf 141304224719085) (lf 9445795919713545322558) (lf 2483101701)) (node (lf 11611185285) (lf 927847087293972544) (lf 11611185285) (lf 11611185285)) (node (lf 68723570860077) (lf 9371783753541599313964) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973286937) (lf 936823494652952584) (lf 5973286937) (lf 5973286937))) (node (node (lf 10403045515) (lf 3490073) (lf 10403045515) (lf 10403045515)) (node (lf 33538124898317) (lf 7527109330774125920272) (lf 33538124898317) (lf 33538124898317)) (node (lf 9371810785588483047582) (lf 9298023803242437673012) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990887) (lf 9445795892225754628108) (lf 1990887) (lf 1990887))) (node (node (lf 3288473615) (lf 3506497) (lf 3288473615) (lf 3288473615)) (node (lf 131403384938639) (lf 138548666662936) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769540) (lf 950340894765252622) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 6494019616045590200356) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282175639) (lf 3391869) (lf 12282175639) (lf 12282175639)) (node (lf 16443154611) (lf 16912449564) (lf 16443154611) (lf 16443154611)) (node (lf 1071970524325265550) (lf 950367285460631602) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443662515) (lf 9445795908718429044778) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221798021) (lf 141304358985975) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 684626310076760080) (lf 15503646887) (lf 15503646887)) (node (lf 95509714830349899516968988) (lf 6862999539014284247086) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1810643) (lf 639588116927201292) (lf 1810643) (lf 1810643))) (node (node (lf 95117487743115) (lf 3162407) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 116557896908816) (lf 130303739125925) (lf 130303739125925)) (node (lf 140750441922736) (lf 138550679928886) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693605) (lf 8781505941087655018510) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559503) (lf 3359055) (lf 114910844559503) (lf 114910844559503)) (node (lf 11215908654132681342992) (lf 864785690750451740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 59928551710733) (lf 950357387842568212) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 801730897652367396) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3959676955) (lf 878307490117713936) (lf 3959676955) (lf 3959676955)) (node (lf 12282388631) (lf 7084360459103108497438) (lf 12282388631) (lf 12282388631)) (node (lf 14027448465) (lf 130849266360380) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 9445588746434104508464) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1122313) (lf 8658067521) (lf 1122313) (lf 1122313)) (node (lf 15637717129) (lf 6641539514444890226704) (lf 15637717129) (lf 15637717129)) (node (lf 69823216705583) (lf 7600896323561772761134) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241755165) (lf 747674507984289804) (lf 6241755165) (lf 6241755165))) (node (node (lf 43433863553039) (lf 3244337) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637904994343) (lf 6420241640352802766872) (lf 34637904994343) (lf 34637904994343)) (node (lf 125908377247941) (lf 112163071557696) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 765693304540315668) (lf 7449944167) (lf 7449944167))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92484965266054652776169490) (lf 1135002771930857500) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306155323589) (lf 950367284521107492) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 9445777891021384646692) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86441664369572064459407374) (lf 105564055535644) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 105563719991326) (lf 1531963) (lf 1531963)) (node (lf 102762974726246480931749908) (lf 1098994321514725456) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144050111280365750) (lf 1062947375842558002) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1597573) (lf 70926889558077) (lf 1153035862406725692) (lf 1597573)) (node (lf 417827) (lf 837765199141748782) (lf 417827) (lf 417827)) (node (lf 1126004372998078618) (lf 98967589650476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023641) (lf 7674584199774221926408) (lf 2023641) (lf 2023641))) (node (node (lf 7379382255801213173892) (lf 3244301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633913991695816810658) (lf 9297942718657935556624) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200551866551) (lf 9371900848231422787630) (lf 140200551866551) (lf 140200551866551)) (node (lf 876645) (lf 936825693676208140) (lf 876645) (lf 876645))) (node (node (lf 6420178585566483398790) (lf 3506491) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 7822284261949826400280) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729259970569) (lf 139654889193596) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 8781532965983954173972) (lf 1925227) (lf 1925227))) (node (node (lf 954862087250813074) (lf 3408241) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 29140480991253) (lf 927847081589604380) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929432590) (lf 1044951123436044330) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8657936433) (lf 1044928579018129450) (lf 8657936433) (lf 8657936433)))) (node (node (node (lf 2483200005) (lf 1153060609606975724) (lf 9445795923012080205892) (lf 2483200005)) (node (lf 125906229502117) (lf 1144019869408149568) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311925) (lf 7600977387255553949740) (lf 68723839311925) (lf 68723839311925)) (node (lf 1777865) (lf 7674701293364533772296) (lf 1777865) (lf 1777865))) (node (node (lf 13624500363) (lf 3473693) (lf 13624500363) (lf 13624500363)) (node (lf 26941055082509) (lf 9371783738148436525072) (lf 26941055082509) (lf 26941055082509)) (node (lf 4362592317) (lf 116560312827956) (lf 4362592317) (lf 4362592317)) (node (lf 1925315) (lf 738668408241160206) (lf 1925315) (lf 1925315))) (node (node (lf 3288473613) (lf 3195205) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 783713199668314140) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262142083443769480) (lf 950357387439915022) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 7674611236765148987428) (lf 1941613) (lf 1941613))) (node (node (lf 12282224791) (lf 3506557) (lf 12282224791) (lf 12282224791)) (node (lf 16443154597) (lf 7527046288075924013086) (lf 16443154597) (lf 16443154597)) (node (lf 5436465225) (lf 1071972721737187378) (lf 5436465225) (lf 5436465225)) (node (lf 64329148440629) (lf 882802288551755824) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 2617319431) (lf 141304358953151) (lf 2617319431) (lf 2617319431)) (node (lf 1368229) (lf 83572547584016) (lf 1368229) (lf 1368229)) (node (lf 35738356244511) (lf 98967723868206) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 9445399575458545303564) (lf 1728715) (lf 1728715))) (node (node (lf 112709673787525) (lf 3309863) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 711652306021744664) (lf 130303739076749) (lf 130303739076749)) (node (lf 1630403) (lf 9298023806540972556346) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 6493992585651732906004) (lf 15906709733) (lf 15906709733))) (node (node (lf 792713258540826760) (lf 3490127) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460911) (lf 954857684640038940) (lf 12953460911) (lf 12953460911)) (node (lf 59928551661581) (lf 1044951121959649300) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 855774093315112996) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12550627475) (lf 13087408144) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 6863008537417445982238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027399313) (lf 134148203995196) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513849524) (lf 8707800048277673082928) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 9740205143286557491204) (lf 17249050817) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1908873) (lf 9297870661063897497616) (lf 1908873) (lf 1908873)) (node (lf 69823216672799) (lf 9371783754641110941742) (lf 69823216672799) (lf 69823216672799)) (node (lf 2072797) (lf 7010528436916257636364) (lf 2072797) (lf 2072797))) (node (node (lf 81605370723245044590043142) (lf 3227955) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 61027123601455) (lf 6715398552731947221016) (lf 61027123601455) (lf 61027123601455)) (node (lf 8412634141899923931268) (lf 138551351017536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 7010555462912068419604) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190542357) (lf 3490139) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816619602099) (lf 918833285130780700) (lf 102816619602099) (lf 102816619602099)) (node (lf 130306155323533) (lf 1071972720797663268) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983758) (lf 9445804912619148918820) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 104464276209806) (lf 1335324) (lf 104464276209806) (lf 104464276209806)) (node (lf 34638576115755) (lf 112160789856286) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406084) (lf 1071986467847127148) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523833459) (lf 8707718984583891894322) (lf 8523833459) (lf 8523833459)))))) (node (node (node (node (node (lf 90119) (lf 16980599027) (lf 1071961172301299772) (lf 90119)) (node (lf 4362330141) (lf 878307491057238046) (lf 4362330141) (lf 4362330141)) (node (lf 94905178115550791936065562) (lf 139648580960286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 778329) (lf 1153052360651571310) (lf 778329) (lf 778329))) (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 90068884532267570048622626) (lf 6862963493724590800912) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115691405495) (lf 109962840309806) (lf 106115691405495) (lf 106115691405495)) (node (lf 1040479) (lf 9445498654650347634700) (lf 1040479) (lf 1040479))) (node (node (lf 87420906365063) (lf 3424565) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049810447) (lf 7084360455804573614104) (lf 61026049810447) (lf 61026049810447)) (node (lf 6912811079) (lf 139651399532616) (lf 6912811079) (lf 6912811079)) (node (lf 16040911015) (lf 855765297222090772) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840614172431630340) (lf 3228003) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 133603213631667) (lf 864791188308672540) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707854109071898132676) (lf 116009617293350) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 1153012772662378534) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1335435) (lf 114852675792889672658288700) (lf 1153051255569743932) (lf 1335435)) (node (lf 1351717) (lf 12215148598) (lf 1351717) (lf 1351717)) (node (lf 35738222026797) (lf 9297978762848117375020) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023623) (lf 7674611221371986198536) (lf 2023623) (lf 2023623))) (node (node (lf 2885804043) (lf 3178773) (lf 2885804043) (lf 2885804043)) (node (lf 26941055131685) (lf 98965710602256) (lf 26941055131685) (lf 26941055131685)) (node (lf 140200551833775) (lf 100067638165556) (lf 140200551833775) (lf 140200551833775)) (node (lf 106994141370981130044981282) (lf 1152998479011217420) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1187857) (lf 3309885) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 9298059816646293913624) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147973) (lf 1062965519663857672) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 9002947938064399990804) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 3277173) (lf 3691192343) (lf 3691192343)) (node (lf 64325524299797) (lf 918844280247222300) (lf 64325524299797) (lf 64325524299797)) (node (lf 113813078204559) (lf 96762593771568) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380159482921353264) (lf 8707718980185845383210) (lf 13577380159482921353264) (lf 13577380159482921353264)))) (node (node (node (lf 11074084997) (lf 2089087) (lf 8781713156148537688168) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 13826023502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 68723570810925) (lf 9298086849239174463532) (lf 68723570810925) (lf 68723570810925)) (node (lf 1007709) (lf 8707800026287440527368) (lf 1007709) (lf 1007709))) (node (node (lf 42334217707533) (lf 3490079) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538124849165) (lf 9298023783451228373008) (lf 33538124849165) (lf 33538124849165)) (node (lf 8657575997) (lf 9371783759039157452854) (lf 8657575997) (lf 8657575997)) (node (lf 8929278100447367282850) (lf 792711603769704462) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398537) (lf 3424585) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288719405) (lf 954849988058529820) (lf 3288719405) (lf 3288719405)) (node (lf 13893214411) (lf 1062965520066510862) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 792723698397610020) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268893333) (lf 3441023) (lf 10268893333) (lf 10268893333)) (node (lf 34638307680295) (lf 6641611579735509680158) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436448785) (lf 116011630624828) (lf 5436448785) (lf 5436448785)) (node (lf 13724936101522781798452) (lf 1098975073886765104) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 13355786375) (lf 1153061709118554302) (lf 13355786375) (lf 13355786375)) (node (lf 1908903) (lf 819734300642738192) (lf 1908903) (lf 1908903)) (node (lf 35738356146207) (lf 7600878309163263246382) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056347) (lf 7010501415318493364236) (lf 2056347) (lf 2056347))) (node (node (lf 7527046280383705464964) (lf 3260715) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 918817891967795224) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 97926681079912863791333380) (lf 113262180548666) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 8781388850795878055956) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 3473749) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 819750793317302300) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939107644646129676) (lf 1153037513016737812) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 1098968476816998436) (lf 1957999) (lf 1957999))) (node (node (lf 1946329101) (lf 10939990040) (lf 1946329101) (lf 1946329101)) (node (lf 12953510041) (lf 102265185058846) (lf 12953510041) (lf 12953510041)) (node (lf 1990867) (lf 1071972722542493758) (lf 1990867) (lf 1990867)) (node (lf 7986896951) (lf 8781695110963702595632) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 548875) (lf 17114816747) (lf 1044942872669356092) (lf 548875)) (node (lf 1946361873) (lf 1135014319085289502) (lf 1946361873) (lf 1946361873)) (node (lf 138001528610995) (lf 7527055302971760164908) (lf 138001528610995) (lf 138001528610995)) (node (lf 680007) (lf 639585917903945736) (lf 680007) (lf 680007))) (node (node (lf 110510650499205) (lf 3350935) (lf 110510650499205) (lf 110510650499205)) (node (lf 102816082665643) (lf 9297933711458680799248) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691372719) (lf 9298077843139431333934) (lf 106115691372719) (lf 106115691372719)) (node (lf 17248755921) (lf 8707655913298387664908) (lf 17248755921) (lf 17248755921))) (node (node (lf 113810124972175) (lf 3424567) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122169870) (lf 100065759117336) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15503777927) (lf 139651667968076) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 1062930883168141332) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 3211625) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 918836583665713180) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 1098994318696153126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 8560081977201117233194) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 7158066364012550996100) (lf 141304224768245) (lf 8781587032269226901566) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 12483584058) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 33539064504349) (lf 7822257251347178405932) (lf 33539064504349) (lf 33539064504349)) (node (lf 1777753) (lf 801715504489578504) (lf 1777753) (lf 1777753))) (node (node (lf 10403029131) (lf 3375385) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898341) (lf 100065222246416) (lf 33538124898341) (lf 33538124898341)) (node (lf 9371810785588751548590) (lf 7527136372163099492404) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1876163) (lf 8781587004781436207116) (lf 1876163) (lf 1876163))) (node (node (lf 1140973577) (lf 3350935) (lf 1140973577) (lf 1140973577)) (node (lf 131403384971407) (lf 9298086838244058185752) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906181) (lf 950352989259120652) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 9445804903823055896596) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893331) (lf 3187075) (lf 10268893331) (lf 10268893331)) (node (lf 11363716799950764670996) (lf 13825064988) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 936862535504150670) (lf 116010422599730) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7852679219) (lf 8707908131370195288106) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13221601413) (lf 115457138711704186097745982) (lf 13221601413) (lf 13221601413)) (node (lf 11745419399) (lf 16913031292) (lf 11745419399) (lf 11745419399)) (node (lf 95509714830349899919687724) (lf 139649520484396) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 614427) (lf 6051171644292049518604) (lf 614427) (lf 614427))) (node (node (lf 81000834017446539126980612) (lf 3260709) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 9298077826646756917264) (lf 97318390292621) (lf 97318390292621)) (node (lf 17248559295) (lf 112162400469046) (lf 17248559295) (lf 17248559295)) (node (lf 7047258181) (lf 1071934784022216718) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697059469) (lf 3440973) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477613) (lf 810742494416699420) (lf 4362477613) (lf 4362477613)) (node (lf 8634004080183119200394) (lf 950349691261059092) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639725) (lf 8707655926492527198244) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269787) (lf 878285499884830736) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503480342) (lf 95668115193886) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 114912858316945) (lf 127557509644348) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104664576181) (lf 8707718983484380266544) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11208417415) (lf 8658083965) (lf 11208417415) (lf 11208417415)) (node (lf 15637815461) (lf 927820693310242832) (lf 15637815461) (lf 15637815461)) (node (lf 34638576148511) (lf 7084387489496965791790) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 8781388846397831544844) (lf 8389369941) (lf 8389369941))) (node (node (lf 1171471) (lf 3522863) (lf 1171471) (lf 1171471)) (node (lf 34637904994347) (lf 7084261376612771282968) (lf 34637904994347) (lf 34637904994347)) (node (lf 112713432342661) (lf 7527172407557188288576) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 8781397857995132813332) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3408215) (lf 12013707411) (lf 12013707411)) (node (lf 32439284441139) (lf 927837185984806940) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886871749) (lf 950357388916310052) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291535) (lf 9445615761434799013924) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 85837127663780156267462668) (lf 107212987154460) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1482905) (lf 7527136360068471586846) (lf 1482905) (lf 1482905)) (node (lf 102762974726248130400632900) (lf 1044951125986181200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 9445804919216218685488) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1138821) (lf 9372081034555501134010) (lf 1062963868517138492) (lf 1138821)) (node (lf 303139) (lf 1135014320024813612) (lf 303139) (lf 303139)) (node (lf 138001260109995) (lf 6862999537914772619308) (lf 138001260109995) (lf 138001260109995)) (node (lf 103367511432038938879508502) (lf 6272631650169745866760) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110511187435657) (lf 3293449) (lf 110511187435657) (lf 110511187435657)) (node (lf 102816082649227) (lf 6862972500923845558288) (lf 102816082649227) (lf 102816082649227)) (node (lf 140200686117023) (lf 9371873826633658515502) (lf 140200686117023) (lf 140200686117023)) (node (lf 17181671632) (lf 801717703512834060) (lf 17181671632) (lf 17181671632))) (node (node (lf 96217938911367) (lf 3391803) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221931) (lf 9297996766251510611992) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535120453641) (lf 9372081009808703979598) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 8781505944386189901844) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283269) (lf 3342701) (lf 117110136283269) (lf 117110136283269)) (node (lf 33538661834789) (lf 1144016568389681180) (lf 33538661834789) (lf 33538661834789)) (node (lf 100949364644900102929465414) (lf 950363986388828202) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8657936489) (lf 8707664936990316838954) (lf 8657936489) (lf 8657936489)))) (node (node (node (lf 4630585349) (lf 141304224653533) (lf 9445804926912800079934) (lf 4630585349)) (node (lf 15369347237) (lf 12886237248) (lf 15369347237) (lf 15369347237)) (node (lf 68723570860061) (lf 7527136367765052981292) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777877) (lf 1044909887320457224) (lf 1777877) (lf 1777877))) (node (node (lf 11476787339) (lf 3522841) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723179) (lf 7600896307069098344464) (lf 59927477723179) (lf 59927477723179)) (node (lf 9371806279240076607646) (lf 109963242962996) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1892547) (lf 9445831921022773657612) (lf 1892547) (lf 1892547))) (node (node (lf 1140957193) (lf 3522881) (lf 1140957193) (lf 1140957193)) (node (lf 131404458745999) (lf 139648178307096) (lf 131404458745999) (lf 131404458745999)) (node (lf 7969930299079227113608) (lf 950349690858405902) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 6567806592340562624548) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546515) (lf 3416479) (lf 10671546515) (lf 10671546515)) (node (lf 99517816152213) (lf 17046683676) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 950373882530496562) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 9445804915917683802154) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7231862348606289805445) (lf 141304358985967) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 6346364587667236257808) (lf 15503515783) (lf 15503515783)) (node (lf 1564735) (lf 7527082325669036064814) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 666609714691473420) (lf 1810635) (lf 1810635))) (node (node (lf 112709673787531) (lf 3211559) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125901) (lf 138548129792016) (lf 130303739125901) (lf 130303739125901)) (node (lf 565315) (lf 139650191573046) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8781587005880947834894) (lf 7852564549) (lf 7852564549))) (node (node (lf 97316510998665) (lf 3408207) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702701) (lf 900814488306286620) (lf 11879702701) (lf 11879702701)) (node (lf 59928820162629) (lf 116008409333780) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 7674647265562168016932) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671579283) (lf 918841536031588368) (lf 10671579283) (lf 10671579283)) (node (lf 16577388723) (lf 7527082316872943042590) (lf 16577388723) (lf 16577388723)) (node (lf 14027432137) (lf 130856044576828) (lf 14027432137) (lf 14027432137)) (node (lf 134705544077493) (lf 8707746005082144538672) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 40133852274697) (lf 17249067261) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450121) (lf 6862900443329807499280) (lf 1450121) (lf 1450121)) (node (lf 69823216705567) (lf 7822257252446690033710) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369885) (lf 6494019602851450667020) (lf 8389369885) (lf 8389369885))) (node (node (lf 43433863667727) (lf 3309873) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189316623) (lf 6641602569237720039448) (lf 26941189316623) (lf 26941189316623)) (node (lf 117111747289221) (lf 9298077853035035983936) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 8781415872393642328084) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 3539287) (lf 1220629) (lf 1220629)) (node (lf 92487031319406406334308386) (lf 1144009971319816220) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912724033677) (lf 950373881590972452) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452495) (lf 8781713118765142343716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 105014032031887) (lf 107215269134364) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399027) (lf 9298023791147809767454) (lf 34638710399027) (lf 34638710399027)) (node (lf 119311307415701) (lf 1062977069569114216) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056315) (lf 1071954575231516722) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138823) (lf 70926889492541) (lf 1062977062656868412) (lf 1138823)) (node (lf 1351843) (lf 13087653934) (lf 1351843) (lf 1351843)) (node (lf 1126004372998013082) (lf 9297969755648862617644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777815) (lf 8707601867903835865096) (lf 1777815) (lf 1777815))) (node (node (lf 1138699) (lf 3260685) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 6862999522521609830416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 105015911243935) (lf 138550143057966) (lf 105015911243935) (lf 105015911243935)) (node (lf 876647) (lf 1044912086343712780) (lf 876647) (lf 876647))) (node (node (lf 7600770206283894702214) (lf 3522875) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155279) (lf 105563317338136) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729796874249) (lf 950352988990685192) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 9002893894868871446548) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230218758660702340) (lf 3457393) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987412517) (lf 954868679756480540) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405666967755) (lf 1062965521945559082) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315529777) (lf 1062942977796046890) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 4630683653) (lf 1153060609606975708) (lf 8707908152260916215888) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 13423370312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221912093) (lf 112161729380396) (lf 35738221912093) (lf 35738221912093)) (node (lf 1777817) (lf 8781505937789120135176) (lf 1777817) (lf 1777817))) (node (node (lf 7453250302387237781643) (lf 3490077) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 7379562399781945344016) (lf 59926672416805) (lf 59926672416805)) (node (lf 70922862583869) (lf 138550545711156) (lf 70922862583869) (lf 70922862583869)) (node (lf 1925283) (lf 8707601871202370748430) (lf 1925283) (lf 1925283))) (node (node (lf 5435957261) (lf 3227973) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 864777994168942620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443753096) (lf 116008006680590) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389501035) (lf 8560054952304818077732) (lf 8389501035) (lf 8389501035))) (node (node (lf 12282159239) (lf 3539325) (lf 12282159239) (lf 12282159239)) (node (lf 16443154581) (lf 7600833264370896437278) (lf 16443154581) (lf 16443154581)) (node (lf 44535523123217) (lf 1098994319501459506) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329300565) (lf 936845484885508144) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 2617368583) (lf 141304358887615) (lf 2617368583) (lf 2617368583)) (node (lf 11208532105) (lf 9297843639466133225488) (lf 11208532105) (lf 11208532105)) (node (lf 69823350956091) (lf 9297969756748374245422) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 6272631652368769122316) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 3326247) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 774702701744455704) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663171) (lf 9371810782835944980538) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 6567779561946705330196) (lf 16443580645) (lf 16443580645))) (node (node (lf 936828446616682632) (lf 3539279) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11879702673) (lf 11543085084) (lf 11879702673) (lf 11879702673)) (node (lf 100344827939109294114947140) (lf 1062965520469164052) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 936838887815741476) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12550627467) (lf 1135014318145765392) (lf 12550627467) (lf 12550627467)) (node (lf 12953510069) (lf 7084369466302363254814) (lf 12953510069) (lf 12953510069)) (node (lf 941365585509941392) (lf 140746078969916) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1103514964915290292) (lf 8781587024572645507120) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9740205143287027277830) (lf 141304291885248) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1044931881714614408) (lf 9371657637358869921808) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 69823216607263) (lf 7527136368864564609070) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832804045) (lf 7674611223571009454092) (lf 14832804045) (lf 14832804045))) (node (node (lf 81605370723245044522893318) (lf 3277107) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637770743847) (lf 6862972505321892069400) (lf 34637770743847) (lf 34637770743847)) (node (lf 8412670170696942895236) (lf 139650862661696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 9002803822876323872788) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617462112403) (lf 12080021532) (lf 100617462112403) (lf 100617462112403)) (node (lf 130306960629957) (lf 1098994318561935396) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 9445831934216913190948) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 104464276177038) (lf 548892) (lf 104464276177038) (lf 104464276177038)) (node (lf 94902964506261946789871642) (lf 9298077834343338311710) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8117540287063797563540) (lf 1099008065611399276) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523833451) (lf 9445831941913494585394) (lf 8523833451) (lf 8523833451)))))))
set_option maxRecDepth 524288 in
private def p32356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3902870c06d0c59435e2a8875aa1a7136c280509b80e218b2829c85f0efd26160f484548d970bac1358e2d043e0be417b8e491c2202dc3c24373a1a6426c36583f5072a087c1b986ed047e006402890b71c2a43ac718437384e63914869909b0d96087c72583731c6238d486b83a71c4e414c70a437384e63914366825d1c421bdc869909b0d960e54135821f06e60dbc1d08e1500a208fc37486ef1c8e390426b90531c4e422c39182450d4e235c4d88984a0a70e54829805121361b2c1fa821f054202c48708a10a133087c84c50d3a1361b2c10f90cd1c4e434c7188e3521af0fd41ca83f91c7a0f441c6838b0f6a05bc72583a71c29434e8668e2721361b2c4cbc3fb1c69223e4478996a13b26bc46a509b8432097471046cb84d638b41398e4521d21b2c3e2c2d521351b2e874909d04e6391412e8e210dee435c3e28e311c4e4344867837111c6221446b82470016434c72386cb21c9434e12e8e2104e6391437b90d721d2389c86788e3110a235c123800b000e00044728887130e238444087c51c6243441b88235046e42741ca826b1c5a0b7471a8e0d07320e6c70a8e4b21a6390483b85fb0eb21f8a869c89b0d9e1a9c38e90d3027a033a869c92111e215443ad90d3087603141aa50e98f8a38c487480511c2a43ae1cc8e34a1d309cc722839504d638b410f90aaa1cf221c46c4a11843e08fc3778e410dd2391c1358e2d1c1a162c2ae8a10a1cb437c39188eb0d4e223c4c6509d854a0e541358e2d043e427411f90e38dd2391c1618e34a1c30a941358e2d043e005c058823f1c1a1ba41628e46a1af09ac86b825d2115435e175826b1c5a087c12e82731c420be417b8e491c221cd405b829f05aa391484d8e2ca153137403685ab0e0a14423e2c395043e1f1470a805121ae08fc356904f02de0e5485450df8e460a1a86ec3d11c79435e3e28e1502de01441ca826b1c5a087c8668e2721ae097413990d11c42422c72283c5219e1bdc82788e311ca1ad435d86c10f5a1ed44098885110e392c46b89870d9a091c84b800b00b23844353802f0e4e077c724841f066e436e3d0877f10be393286cc72b0e5a19a2867c2a504d6433c71650d7a19a1f1470a816f072a087c1c583c521a3389c152826b21a238b2866c2d51c8e09ac8668e2ca1ab23544d788f0a1530fa40cc47c584d638b43e28e2721520b5472390cd84e61e6c72250cb90321f6a854d0a90dda392c1d38e34a1530e5410f823f002e006485483910d760a82854c21f072a08fc84e804d1c1a09ac716840b1c7a38d40f683a70976392c86b83e516a942760268e0d04d638b41608e348f8b0e541358e2d043e43543e282ab055a3834723804d0dd208fa3e2d0cd078a43541398e45050209ac12e908b1c4238b484e839521ae392c36686f704d638b410f823f003200c40268055071e383472086bb0f5a432c26b85ed215223842a8855d1102391c4d2876310321f1286bc21f0dda1ed411f8019071d4356140826b1c5a08dc12e82732116391484d82a5072a09ac71682dd1c6a38340f683a72196392c47087b5110224843ed90d3903220d422884c51c994336140826b1c5a433415290d184ba09cc710908b1c8a1bdc12288d7110a238c867d0cb050e383439182dd1c8d43361ca828104d638b410f825d04e638848458e450dee091446b888511c6432c706804d047e1ba47238723055a0a1a865c0a305560a12864c8d7218f26c447150a185fe389c175830b06124282862c1ed01460ad42268285217e2482861c4db00aa1bbc27e50c18bd617b472088ad89b6015437784fe911b223445650bf935e238285ec72f0ebd42ee46b90b9936223ea2c8c01f053d162e2c886570b15067e010850b033e190429e48a192fe228249fc9ab127d42de3da8390a16b013407150b3932a42c64d588cca15f1b5401e8230a15b1ce405e82a094232844855d09d047d42a605190a9110223544708245050a0f141b783f5071638c2854c89b127603440c084eaa14f221c4c386a6a14b1e4472450a385ee0be4850ce111c9202dc84fc735053d4276374909b8f36391a84cc38b071a0064356823e8ecb19e431b86928ec31d843558764a12f086c02f8301048d049637d871a8247048c00f8124a12b387471a83a31c29424e5538ad50f822b5a848caa7161201dc65b508f80ba1bdc1234e4389ae010427584e71c8614642f68e149c87392c28c8e42a11b02dc39782a298170aa41fd8c0aa117388471682ed1c4d422631e85dd0d25421e2f186370c5942162e685470b5d420e05882cf01c514be19490808a4f14bc293862ca1031cd43c0507f8e621df283ec42120f7205440986c6a0f30764017453f8dee092229cc53f0c3614e283bc4db0bf61bac28047318e661cc43345075936e258a4aec5430ac12246448895ca0e714242a385cb0b5d41c61478357067941be405906d851e107a835c5090ba216ba834c81110cd419e2eb90658cf61a42831c80b10851e1639a82a28f071e1435987828837074c21784028833106c3338418a0c306dc0eb8200a0bf0cd412c505d8dbe1c6a82dc1db03f541660d3817f0389415e3c78789203d190e04a81cc8c0f178430386430be541567248e470f1638b2059c0af016619a2829c6bf0d56014411f505184360c141fc8286a09f05bc1c7504d842e08b2825c04b01c9) (ReplayFast.packedGroup 6 0x38b410f83f90976433c86890c511c60f1470a888502de413c46b86c1048e016401749979c1a221c1d8829104d6422c1b98a931c59221e7108e310522389c10d826b211609cc72286f7132e238c44288d7048a0f1c71e90971c2238b485590fd046608d411b829104d6422c713821b1c4209cc72286f71c62265c471888511ae091c02c800911ca221c47e800b06e6087c50d8e35005e0fec1bd8c550f5a1ebc0ee8e4b0842202c3ed50ab932e239444388fd052209ac84588a706e6440460490ab07ea4302880ce210522389c10d826b211609cc72286f7132e238c44288d7048a0f1c71e90971c2238b487ec3372149265e71082731c8a1bdc148826b2116389c4538373132e086c14382850d46001c006824721760dea83ec21b11aa238412380070511302e09e8e0c876f004c01c8e148017302c1db8e310016009400b829104d6422c7108e270436087c13983b11c8a08fc37b86ad048a0f141c74c0b876e38c4005809f002e0a44135908b1c4e086c453821f11ae221447182890e46391c37483b1047d0ede04f829104d6422c713821b114e0edc46b888511c6265c14243b7a0fa0edc148826b21164402005ce2118160a44135908b001638c487e88e3110a235c1db91019c42389c10d8e2d048a425c1e38e111c7a09cc19b90ffa14a391287ec2911c4e086c4cb90ce8017027c148826b21163884713821b114e41f40058e4705ca1c8c05682891c22437647290e7212d002e83e8e35046608dc1db809f0052009400b829104d6422c7108e270436229c10f8d2521b609141239097078a002c708838b071e02e405a83f51026107c35d87ad0f6a19a414283371c96239472488870e4e261c35386d71c8215bc28086810eb5436e11982911c4e086c10f88d7110a238c86d507d9816388250cc13d06a90ede71a907d076e08cc012829104d6422c713821b043e286486dd0cf07ea0fe486e838a943341f471082731c8a1bdc148826b21160dcc1db823314320094713821b1c5a087c47188e5110a221c46b8987048a425c1e28e1107160e3c05a86b50d761eb440987b5083e392c36686a70e4e436c724507d9c4209cc72286f7076e08cc11b809f00520a44135908b1c4e086c4538373043e38c471a83fb18aa0a140ef907d11c6239421086b5110a221c40588d711fa091c004837b0f5e1f6c72550fb8e4e39221dbce21076e302e37b82731c890ede04f82911c4e086c453826b21160edc1fa828511c6221446b83731812388484b8e11015a0eec70a8e351c1a0a44713821b06e609ac71684c321890ede135829121160edc70888a704d638b409a816315010ede1488e27114e0dcc604826b1c5a02b47068e35181638c41db8e1503da2d32855c8a706e630241488e2704d638b41d88e35181638c2829c32700d60a7c3598258969f04b41aa4a219032229c1b983f5089e38d2508ce0d1c8e136c720858b0aba28823e2c1dd08391b2e37d90528523229c1358e2d043e09741398e211c8a086437b87c507ea1b2c5a7873514220b4c71a8e0d05220a8c196832f1c7a384425d805f025a091c4e9c8d5135e23c41aa429194220b4c5a7873513a609747108291016e42aa508cb4f0e6a274c3e283f504e63914453821f0542005c0588a1093a738d43e283b11c620fdc71e83bb1c2a05a411983f504e6391412e8e210dee0864453826b1c5a087c14e82a1134a0cac04f80b111ae38440b08e0d110a017c09689d30072438e4418012a19b1ed472547c58f8a2d3e1398e4504d6429471647c58f8a38c41d882731c8a097471086f70432229c1b9826b1c5a1cd48668e1100be0bdc12388d5110224845a7832d1c7a438c71a84bb089e1e6c40c8e4721f31ba43ae50e39c220dcc1358e2d05a60a3c7068161025a2a7a5a7cb4f05a642aa866c73507620974710837304d638b410f80b7065e0a7c3c282d30816383471e82f51527059409e8a92a15738341b9826b1c5a38440b0812d05ee2a4a851c9ab12452d3e453837304d638b410f90a318111f163e290c104e639141358e2d043e43345a7804d2155430612e8e2104320dcc1de83bb1c9638543d7816906f52d3e7068e45114e0dcc50880511c2a38d40f68b4e8f8b097471082731c8a1bdc47d888511ae26941358e2d043e1f1417b82f91c22392405b8735218126260c2844d0382222625c83f28f8b097471082731c8a1bdc47d888511ae2694453837304d638b44448e4b077a1f14604488984ba388447d888511ae08641398e450dee091c02f8e11016e002c4d288ff111226241358e2d043e1b343d786a70e3a43063e2829e934b08641758245048e0f1c02f8e3d06563842453c26b1c5a438c152826b1c5a087c71a82c11c1a013411f88a7077a392a453c2a51c6a09ac71682c31c8e0aa4713872f043e0b04706804d047e02c415083f521f2390487d83730dae097413983b10776388429c8e311c2a086486087af02d20dec47c8881114e26940c4844b0f9543ee01f83bb1c2943e6026858301d543de39b8668a1eb04d470850f38bd617b472090f189b643be2c185008aff135c36b85ed09d515be2bf856f0cd122de4d788f89127224c45b49a990be12ba446c7cb031222344d450e58f96154487250ed8d4e264c4d78982908b0ccc71e483d907a196442250eb83d61132874c13d019943962f585ed0a02)) (q (ReplayFast.packedGroup 6 0x99c8458e27108b211471a4bd188ba11645e8400f8e4e1bd400748458016387415383d3044a149c46489af11c221140538e1120be0cc47248e3d20a31c9c828508b9c8a38b42d59055865242925ddc3d3114e08940058e1d003e009404f838b07260ecc35a8e151c6a096401e82bb0a4e232446689af1356238444e88451c4e0c9c0588e111c1a28860f68c0a908b002c70e82bb042e0a2450d872707f2211472448a7844a0bac4538997803e009412c86b50725229e1758225132e0964010806b0726384435d82f1114d265e17586b30e0e0a8c72482f31c4d16ae71682251c4216ac17582f721160be417a8e111c9238f405b873508160a8a2d5ce2d0b5626bc4648e350a4f002c70e821705761a8472583b50f6a149c72386d5045608b484a80411c821bac442c5fb0fbd149e11287b5110a0ed40058e1d042e3494372879d045208b484a86db0da2413c7208e4507ae136c02985fb0a4e13fa3cec6e5001638740188041007a00ec7208e151c1a136c2fd90ee8d43085c36c83a5045516ae7108e2d044a002c70e821711aa23844cb85ab072a0ecc1da8e151c6a392c15d8bbb1442389c86883f91c7a1e743508819103a393482a8e490df21c9c83e5055899e1f2e42f887e8d43002c70e8217007a08a44678999134e1b6435082890d461f1a350c00b1c3a1b6410b80070146091c70686a10dee1f2c72285ed0dba390402790f28f3b002c70e8e2d0576085c723872320aa0a243ce80a71c9a384426790aa9443288439a872f20a928860058e1d042e38b471a82bb007a08a446689ab1246227486b8e0d03da302c70880b705420a8c174832f1c921be41238791000e391436e8a20a1af002c70e82171c5a0aec01e8229119e26644d388cd1356265446589b111e61b6405882a105460b5c723882120aa0cb41978e3d1c2212ec02f8355048e049c34f86a10e961f2c2a885ed01ca013c7204c0b814204b40664bbb8016387410b8e2d0576385401e8229119a26ac4918e4b11c238841fa8a9321a2391c713872f17761b7413f49979252238446a82250016387410b83c5132e0f4412186f30d3e1be471e800700be39247088c0b0512389c39a832f016e0a8c1fa8e350976120c423877e9817002c62d8e1c8b5738847168225001638742d5838b071e1ab435d87b51c96316c0058e1d0db20fd4470821721a2389c2058e3d1c6a12ec1d2822b119623344d889ab11e6248c1aa8a93089e391c40c875d05ae302a868c8e111aa0a1c142869f000e091a5ddc3f5081638f425d844d089e07b440c875d05ae3832549c3f50016387410b90df1c4e102c71e8e350976208422745ab91c2388471682250016387410b8025003200b40b3817302e205bc70a803d0b562a4c1c686ad0d761eb43dc87b51c961b641d4822f119a233c4d58999132a22ac4d3909917760a8471a800b1c3a0ea436c90d11c8e2084872874aa1a3002c70e83a9007a349416b8e0d03da06242f585ed219f3904860c56f0a012eee0058e1d007a085c1d486d9045e233c4cc89a71156238446a8e2720fa0a1c14486f9000e028c0538e49048638347088bbb1c6a0b8487987cb086e0622855c33713512eee60483371c7a11bc0fd8bbaa133002c70e82a5054e0a847134a93801638745498c5b857638d2549c3f50016387470a803d042e0a1c713840b1c7a38d484a84bb045223344d5892303d211322d5c00b1c3a05bc70a803d0032009447088d51c4238b410b869d0d3e091c003805f1c2216ac1fa8a1b1c4e102c71e8e35212a0aec25d822f119623344d889ab11e6248c1aa844d089e049c0f68e0d0e7e038c16b8e469437085c15382848b57002c0b78e1502e200947168225071a1ab435a87b70f6a392c50d8e470b5609fa50dc71d0e46286c453c2a31c4d16ae0058e1d07521c7469288a70546389c3938e490f0216ac316871b0a4e18e472085ed18b5229e0058e1d007a085c34e822f119a26ac491889d0e3a28847138727054e39241428337114e38f2510c00b1c3a00f419582a105ae38f41528e0d1c6a07b425d845501a2206486b4a1b8e461c7c713832f1c91265e0058e1d042e0f141e982451c412206051800b1c3a38f410b8881050a229e1fc8e34910323240058e1d0076085c4408228910b0ed41ea8171071d22064408e2111c6221446b88c90016387401d8e3d072a002c70e8217114e392c826869b048a0f141e38e31044a1ed48279094914f002c70e83a51c69221e10b822891032204441c2671c892206464800b1c3a00ec10b86d104620ede1ca82210016387471a9095072e0e947188e4b07a61ed4827400b84ba002a007c289001e1a9a1b9c7290eb90a460ef81dd005d002e1358e2d1c6a130c71a88a70522389c710826b211609cc72286f7076e41f444088f11c5a0d543c8879b1c92391c1b982dd1c1a265c096800b1c220cdc71e437384e639141358e2d114e0a447138e2121161bdc1db907d11021e44724879b1c8e1ca43748921110e0ec41b98c190eba0f945109098876f0dcc44383b1076e229c60e46a584360fe425d90c4876f0a4471387271c921c8c72386a5110e38841398e450dee09ac845821b05ba38d470680a3132e002c71e83371c22017c84b88d721b622140b3816f11060eda005c235110e0ec471082731c8a1bdc005829104d6422c713821b06e6) (ReplayFast.packedGroup 6 0xfd4007800b1c3a085c71a841f099a09847108b55119223344d789ab11c222745b2836b024e43441808e11029a383405181eb01992d960058e1d042e0bac19090fb050d2d5600789a98e5a2a4a274c4e90ec11cb60058e1d0d431b4482644e9801638742748e351c4e0abc0078187083e13343968e0d1c4e002c70e8e35055e07ac350836b063e38440958a628d4338340f5800b1c3a00ec04f8d25024e057c06680b9113a19a44d58839119a1a84725472d8016387469280b3107220dc7258e4d074a131c5aa8c1903d20ecc70a44e99c4e13a40758e0c89d31d840058e1d007638d41578189044a349440c89a90ebe1aec35e872d071e19a41d983b50d02385472584e903d22d724d4c189030e0fd4112800b1c3a085c35686c9071e0e541d982311c2a23340f489ab1246114a4c4c6ad0d761d7a0c4c025003205cc0c48e35054a061c0058e1d1a4a0b1c15782c91c1a389c7238417130b03ac4c1c5730b0a19a23e3c00b1c3a349436d8e41071315bc3af4189801638740b78e15007a061c1c4838102e6059c016801907ea085c6928e35212a1f1c72381e91306392c37287db1032202c229892313562334454823103121b6c2f590ce9307002c70e803d042e1b6411888cd119e26ac4cc8923115626223e3c16f0016425470a8e35030e0e040b3800f044a1f1c0e083f3099a09841ae83631c7a38848508c088f8f002c70e8217215e233c4cc88ab007a07a40c244e99a4a17ac2f68e410dce43021bfc2ff0617098471041879c6a002c70e821706fe0894185838d0f6a392c36c84e9071605bc70a803d075208c446689ab1246003c0c384b909a6393440e8984830f003c0058e1d06fe0894185838d0f6a392c1c5816f1c2a0ea427482170db200f411888cf133222ac0b9816713060fcc0f681c11c1a1f1c0c3430b87a638841e88e3d078a13a41bf800f044a002c70e8e351352392c85b802502de385484a803d06162a4e13c8e448617002c70e82170da21bdc118830b135e23224d4ce3507a238f41eb84e906fe003c0058e1d074a0f944d48b7916f60fe422f842b08b6389c5c18b8116ca201418b886a935338d40058e1d074a12f46548c1907f2389c16781eb1c19269e0b7898f80960662185c00b1c3a085c46a88e1048a1f24175830b1c4e1e14724498389d20dfc112800b1c3a085c1c6838b0f6a059c0b78e4b1c2a1b6401e83a90462233c4cc88ab030a16ae0e083f289d3003c112800b1c3a13a47138527855e38d2274ce350016387416382c909d238321bfc00f044a002c70e8e3506fe0b1c15782c91c1a389c274ce4701621cbc293437f801638741da8e4b0db20ecc70a803d1c6a0e540078225042e08c446489af11aa238427485ab06fe0e4c1e283d107a638f471087c91c4e0b3c05885270536428439a88a7862a392470888838df2211602f824a8f930bfc1fc8287050a1a7c003824a86ff002c70e82170db20e5401e8231119e2664455822502ce05cc1bf87c703d206223e3c02d0032009469285eb0bda39043e48e2703d21f1a3e4c2cf0a4e42b435587370a02160433447c78bda39040058e1d042e1b6401e8231119a26ac49189950f8e1b843738e451c8e208422984550f0e1e5c1fc84b91c92393471e832113511f1e2f68e410bd600b400c800b1c3a1b6428090f30aa2391c41087b78e461d2a2d5ce0d0766385471a81ed09d2002c70e8217076a392c36c8395007a08c446789991156232c4d8898f001e089413c826107c2391471083930dee00640168167031217ac2f68e410b561aac3db84fe8b5717b472085eb0dee07b40058e1d042e1b6401e8231119a26ac44e88cb1362263c46489af11aa16ac068855109f61ede289871489d30ed472583950766385471a84e9001d16ae0058e1d042e027c00380a3048e389c17582a28a4f0b3c150450b8a1600ba274c7ad0d761ab40058e1d042e1b6401e8231119e26644d388cd135622743e387c9103220842f68e471c821d6c3ae85510b060b447068e2703da028c06840ff903a3932038c4d70bda13a2007ce2d0b560f4c00783f5114e0bac4418e2700e221140058e1d0d6a1c1c3808e491c8a1b444c1407187ea349400a802100e201bc03585271c221edc3da83830c5a03fc72548839c5a16ac00788a7065239243c88882914f0f4c11288a70a4e42924c1c2250016387410b82a705e61c9c14388e513562334115822d072a00f48278e148a4f0fd41e982250016387400a801f004201ac1c78e11072a0ed471a8e4b0a4e232446588cd135e26c44d588e111e6248c4c18e2705e2029c50d49838016387415d840b1c7a0bec25d8a9306aa391c093812d1c1a0b5c07148a787ea0f4c1128d250d6a0e243db87b507060964725801500e201bc035862d1c2203fc713840b082a0edc71e820105f607cc5e340ff8016387436c821705e20a9c053828511ca26ac466822b075238540e58198801f16ac1e98e2d044a002c70e8217114e2eec84590ab21320a8c71390d70d6a1eb43da82591c96008402c806b04ce1b641c58e111c8a0e541f580a7045638d446489af11c2228c4c18a1b001e0fe47248e3d095a1e040f8859301fd435e11283d307260084852d0a504b142ae11286b30d7609640108392a11716ac855824f211542ae71685ab214b1c1c38090fea11738b42d583d3114e))) (q (q (ReplayFast.packedGroup 6 0x92c1c4c8d5135e2324117419f8312389c00590951c2a38d41fa8e1d042e067c46488cd135e26ac46a89230712392c39690a118120c5c453472d85a20b3c7238e0d104217de0f68452871338541fa800b1c3a085c13c8e450dee091412490a100b20b4416782931c1a284401781ed00ae114c37590ca86ff002c70e86d11525067e0058e1d1c2a00f44d441898016387470a803d1c6a085c15785f9135e23244d440039c6a03fc1e98e2107a238f41e2800f0016387410b819f00060a9416882db1c4e383417f85f9135e2202001c19f1c6a061c0058e1d1a4a0dfc72083891c4e0abc692800f030e067c1bf8e410712389c11280ff07a638841e88e3d214238d41e283f50016387410b85f9135e23244d4800b1c3a085c001803b050a38344718583136224ac0c443898dce105420b872f07110dfe71a80ff07a638841e88e3d078a002c70e82170db601041bf8e27055e17dc46489af0bf3235447087c88bef002c8268e1c8a03002c70e82af042e41441428e49014e0c8c708437f844a03fc1e98e2107a238f4850819f1c6a061c1be83c507ea003c0058e1d042e349420a84170e5e0dfc5c08e0d1306012c058818901ce0a7c496814d062e26ac7088e4911b2220a1bfc72f1c7a428471a800b1c3a34941bf829f1812303405e83a5087a19a4725883918250dfe0058e1d00821b6c10b8317062a392470886f900be092c46a89af119208b20cfce3501fe0f4c71083d11c7a061c1c2837d078a003c112800b1c3a085c72386d505922d9446488cd135e26ac46a88e1132a0dfc3e48e0d1c4e105c0cf90a10a0239042c5855d181e30dc60d8317087a392438f874a8a03306471a800b1c3a391c16485fb0bf2392c42183a51042307a0cfc00b1c3a08940c380ff06fa0f541e8838507a638847238b65119226bc46a837f1c1a00ec10b83c51c6a0b244708e3d0f92389c468897f12821b541eb8d2505262eec1848e11033e17ac3968e4109b6014c2fb90e1005d067e0058e1d042e03fc1e28e3505922d9446489af11c20f4c71083d11c7a23543e48e27030e0a4c112800f06fa0e141bf8e0d119a26ac44e81eb1c8615442ae8e4109b6014c28084fb005e1b840cf4e438016387401d821701a2001c12486f715252eee0058e1d042e03fc1e28e351c8e0b245b288c9135e23841e98e2107a238f446a87c91c4e061c147841706fa0e141bf8e0d007623444bf8941119a26ac44e89950daa2eec0f58c191c82162c2ae8c7f18ae034421e80070e96317e34f824a9833014c0d04bbb8016387401d8e470daa38d42f5872d1c8217ec2fc8e4b10860e944108c5e96cb002c70e80ff030e0e141be8b6500760dfc7064b659c6a002c70e82c916ab1b54826472d89ae1574275437f80961d940d0418980960dfc07380ad03110dfe0a681899c2212f40f9848081ff002c70e80ff1c8e06241648e34831338d40058e1d06fe383401d80ff1c8e06243968e4b0db2061c1fa82171776208411888cd1356248c60c437f81fe391c0058e1d03121cb472586d9030e0fd4007821706fe0b3c71a8e27177620843918b550462232446689af135623844ca892305161d2c229809f014e1544708814d01ca012c0f48e1496ab03fc723800f06fe0b3c713872303121cb47258e351776002c70e86d9030e0fd410b8003051623944d588cd04550dfe07f8e4703121cb47258225001638741bf8031008200f47208e1509b60ecc82786ad0f7238d45dd8821183e210c34186810a010dfe0c48b5501fe391c0058e1d03121cb472586d9030e0fd410b8231119a26ac491837f1c4e102c71a8e3d104212f4227437f919226bc47080ff1c8e002c70e818707ea003c10b872321be0a2c175837f014e38f470884cd029a0daa207d0bf119103fe0058e1d03121cb472586d9030e0fd40078217081e03fc0ef841503b6103471a8e271c7a2eec157837f16ca08c446489af11c241441428e490146029c7068e1105b6053419180e3002a04725b2c00b1c3a00c4020803b1c8238342c182db01d51cb611283b50f6a0e3a207c189030e0fd400782250016387410b872b0f72105c405840f071e38d47138e3d072a0ecc1da82af1c2a392c01e86d90462232446889af12fe23844a08b6505b63834396837f05092d960058e1d1c961b643ae87610dce1b742a88e411c86391207fc189001e08940058e1d1a4a03fc2a8856f1306390470686db00821cb45c08b6503d638d2845c97f12812e060058e1d058e38d25b2c00b1c3a085c068889d135623341188b55977638d2396c09f014602847138e1105a21cbc274c315053d03fe0c4818707ea003c0058e1d042e13a415282d105b638d420f8e271c1a00ec0518b5516ca0a2c38e87271c922e04722872d119a26ac49180ff177630660f58452977708940058e1d072a0e94866838e81ff20643ad86a90dca1dfc725885f01fd2e0613c800e96ab002c70e803b001e23944d588cd135113a60c382250016387469284e908161cbc71a8e3d17020a7c05880bd1c1a19a4163803b1c6a061c1fa800b1c3a1d845aa8819107220dc4668e4b1c9a26ac1d284bf1246113a5c0c72f0312003c112800b1c3a085c1758311062e0c547108e491c221be402f875f0d5a1b24373838f1c820e54020822f048e149e84e88c889d3002c70e8e270a4e13a40188e27030e) (ReplayFast.packedGroup 6 0xdec0068a1b06150a1e11480051c5a002c70e828d1c8a00c446489af11c20024710801105d6085c351828720aa389a185ce27064e43d2168c98111690a36114800904ce3882125c0b101c508a60018e31001608a470e4243809602cc07140ff800a38b407f8e3d0982092a004c00b1c3a000c71880ff1c7a0f1c00882eb042e00c446489af11aa23e4121800906e9092e00880051c5a03fc71e82eb000638c40058e1d042e092c708828d1c420cd41938e491c4e1c9c14388e3136223cc1aa428d878e0d5447a89ab0a7e0d9a125c0051c5a03fc71e82eb000638c40058e1d042e092c71083c700be0d5486a824284970a344d583b704950a360028e2d05d623d41aa424b919a00c2115c6dd0ebd004607f8e3d00060e24718400581fe38f40018e310712000c71880051c961ebc0058e1d0db20e7c17582170496389c1158e21063a0c6c1858e491c22029c14688e5135623f44c3837b00221a9c37a83188457092c71380031c62001472587af001638741cf80ff1c7a0bac10b83c706ee23fc4cc88db11ce0b4470883231c921c9c37c822a85a3029c02f8c5f0519092e0018e31000a392c3d7800b1c3a0e7c07f8e3d05d6085c18a8311062e38447108e49078e017c37c83772176092a002c0ff1c7a0bac0018e310016387410b8333000a1b2434d86db0daa39047238341062a0c44168872f1c2238843af875d078e017c2c18819106a092c7068e351c9a235416383f7072e12fc4d78921089d0d06199800501fe38f417580031c62002c70e8e270682384418d8e210a020f1c47289ab0a7d140607f8e3d000638c41fe82eb0a0114fe34d821711b209121a0c0ff0a7e002c70e8333000a1b4472280ef04c60d0229fc333000a1a6c07f8e3d05d6000c718800b1c3a085c18b831d0646389c7108e1107fa0f1c02f80a704964324146433381fe38f417580031c62002c70e82170d3e0c2c71083c70666392418b83231c4e38441fe805f0496235c4d888e30a03140471a4333800638c407f8e3d07120bac0058e1d042e0c2c710869f000638c407f8e3d078e1c9c71383151c22017c12588d7136223ec351822906ed0c2e188831d21f6389a002c0ff1c7a000c718800506660f1c185433381fe38f417580031c62002c70e82170666392418b831d0646389c7108e1107fa017c053828d11ca26ac46c824286671be437a8e210633098c722400581fe38f417580031c62002c70e82170666391c002898d125e237c47583191c4e0c541888e111c42017c1e3824a87130fdc71a4319842e0ff415990de800b2a4c0058e1d042e38d418c8005008200f43538e411c2a1eb437583bf11090c6607f8e3d000638c40058e1d042e0e5c18c82af1c4e0c541888e111c42017c1e383890a7d0cce3ce80ff1c7a0bac0018e310016387410b8e35072e0c641578e27062a0c447088e2100be0f1c3964319800638c40058e1d072e03fc71e83f705d6085c11888c9135e235447082870b22389c7108315078e2114708422b8496001c14640ff800638c40058e1d042e03fc7108319064a0ccc1988e2d1c4e392470882a707aa23944d588cd04550d9e10b88cd11b208b4000824281ff38d43e48e27000638c40058e1d072e0abc3e48e27001638740188367119238444d7833701fe39223e4c0031c62002c70e8313065a38b472486f9134a23544d788c918b6000c718800b1c3a08ae0188229872e38d2018c00b1c3a085c114822b0062010401e803b0daa1b647208e151c1a391c725858320ed1f1e39780b105ae0a822fcc0bb0cd103b6112899681d303a400b80ec8b230bac18885011c4d13a62268483a1462332240c7070e6a164412c44518dd61f6a07fc72701fd105e39482e687ab1c9c18380a705110d9e02f8301042e0d9c123869b0d3e08ac207818686cf085c46a88d7135e26c446488e304561a740c34069823a01a4316419f933224920c4c20515c5061e0538301051103fe18186f920f9003e33c86008007003c0c380ff06fa0f541e883d3070a38f4710800307ce416c0cf841706b20d9c0c482ff0612389c7088293023a00540cc4189801e000c20b836706b2067c0c480ff07a2061c1ea905b09a639341f384b91c6a0f4c7108e3d070a0df41e283f50906389c16882cf0526391c706881f03d611444908199135e0054494811d090207cc70844839c7a002c70e82170bf226bc440898f1c19105e0c480ff07a2061c1ea800f0006416c2698e4d07ce12e471a83d31c4238f41e283f5044a428420b8e2709d2140447189b11256120424181f3109238441918e4889d32bd45dc82031699105e11280ff07a638841e88e3d214206240c383d5001e000c82d84d31c9a0f5c20b88650f8e07cc708831506fe305439a84e88f8f2ee45e2831709d32124724437f816e13a20cfc189001e000c25c8e3501fe0f4c71083d11c7a0f140c383f50016387410b8e15212a00f40f4844d124624844d589af119a17e485782311c4e391c3648415082e0b4439787c68313003c0018e35030e08940058e1d1a4a0a945c082c9055e38347238e2701621cbc20a8417053e260c1b080e8800738d407f83d31c420f4471e8187070a0e1c1be83c5001e08940058e1d042e000c70a9095007a0624713837f033e0a945c082c92142383472380b10e5e0a7c18b83151c92384437c805f0e5b)) (q (ReplayFast.packedGroup 6 0x13ea146c6e50eb906e60df81b8820b0414146496789c638c42af895112cd438e2ce898d109d148633684e30a4238c2870c6371255268e44889a2a1bf06dc01750db8ff2213286bc1f903b612ba86ac7430f4d02fe05f802ea1a31bac27e50cf8a8e16b23f1c76d0b391f763f186ad0fb943360db8174a1971cc43c0401380261a9a857c877215d432637084fca18b1e1c2cb50c18cee1fec21b8826a16f0154377823ea15f1fcc4c350ad900a218a82fc5430b2d41663268828a0a7014c27e49c38ed611ec42849b78ad619a24d8c7690b2d26be37084f8935b011402485fe9357019c31649a18cf21a420dcc1b9005d26662dd87431323157c2cb898b92aa252a4c0c21b2189062610481888d4b0bbc352497f8c664162116c6db045925f61119052830f08640c34481844612024bdc217215d24e6110905e86f308741bc437b843a0dea123c219048d091610c82448513086c144428584360a12145c21b0515139e26b84e689d7135c2754231842e08c22ccc6850b3117ce2f085f28bdf17842f745f58bc217d2426c687109907d634481f4909f1a1c427484b8d0e212a429c68710a51676342859c8b2f1a142cb459b8d0a166a117c217045d247e49c891e8ca72604329496f930225ba45fc981117d22a64d588a892f326c4871493d936224f2465c9b1119525464d0895092e326b44b84907935a241a4b9c9b712e525364db894c920b26dc4824977938625da48ac9c3122924be4978990928724bc4a1454592fe1512452c97f1149225e4bf8896915726644554929935e24a2451c9af11451a9e4c586a68ca725f4329497792f2194a4b9c97b0ca5185e4b9861692eb25dc30b497192e2185a4b7c9750c2d25264b786168a8b25242a2424984320922276c6390cfe13b2852c1b103f521463438850914f0894453457f807e15fa1eac21b07a90dfe111837e850f088c143508d84464232851c225216d14be383852e8f0b088c3c2423f843e08fa27cc4db09f113fe26d84fe82eb17a40ba42598442096214dc223053518162f186048bff178c2ff46038bc6180a2a7c4df0a9d13ee26d84fa89fb136c27e451189ba1442151c22305450a76111829c8543088c150429f84460a7a1c8c22507210e4e1128392871f08941c7438b844a0e2a1c6c2250719413e112904ea0d718f48354b8189262e023e3c2230f8d428611190aca0cf18f4833509f835e073284cc63d0d2942560889084a0fb151c2c65077821a076c24f81fc92d312a454943898fe20e224b2c8051c8115363e0854c929f195c34945f18c62178433b874309c641dc2f8896912ca26044d689bd129e20a40f58568a0ef19dc0f481e7105215a44a9c9bd0deb26044a9454d8bc219dc224882703021bd2290c54d0a4104060808107005d41ae33d85d70d2541562a390518cf617342c34f5b8cfa4222726c3670995392625281fe9013202440386c69c8f196c3338842928f26b44a348c19272230248bc8010d0e11c43f4884c876f0edc48b4e45900211c420d4e4390ee389a300c63b0c013906254800a9c7b03740174e318bc217c2713c67d1c19222e39489a88a4b14142924013802625fc44546018faa1802710c6dd0d8d3876320809702ca058c05680eb009e012c29b8629039938464c089689c1b18fc34a4c5f80da04824aac9c312a9316e02180e2986f084457c47c984262a32306c2230f910f3e306860b079d13b62f184ec8617178c185499f9342267a60fc4a3063918062f186810c013066341884091df24e447748ed934223b2609c5e30c01303e3848932981b076c1004c098a8e19a25ddc8bf130226f25dcc431104d2e063f9887990f2261a5b2c10902c52bd62d281229527196c42440838116020c017490d921a286e4db89169423178427185ee93831fe4385490b9386242a3bac775135126d6282896d938625b430b49a98fda1fc436349a59242114a4cbc63d0d2124de49c8936931b27244adc9a112b5261e402886492c721944a2c62b03f5250643e892488370dbc20d492d8946416a495c877124b19f434a4601832a1802489c0b3005d243e245905a801f178c00748ff8cf6176c34948fd8cce20fa47dc3a51eb523e61e688eb935a243a459c9ad1165238e33e88e1901620fa1b3c3671381236e24b88d990ca199c0fd48d58096066401280ea919b2044251886a8bfb178c30044ed89da17f2463c5cf0a8e162245dc6dd0eb922d62f185fc914f05bc1c548858cfa20fa3bcc7750ef21b1a441c36f1fe122062488849837a07ea422c1d9020207e240fc93912251f26397829e8f5b270c4e0479d8d0e1fa4232884c8e5b076c82d841d036e06f41c7470b8d0e1fa423e884c8e1326dc4da46f5937214fc2f946c992ca209c4d689b88b230dbc1d6454d92c626dc4a2453f935a2592280c49b037a416a1a0c6870ff221c41a0884d097f26d41dbc9b713890e2637d886286ef26044634375936e22ea1b3c9c312610d0643883338ff2209a18ec1b120b50c660ec81fa845b0104116430b8cfe13b42ff428d8a9a41aa143c0b10652427a114c07b01ff23544d7889480631c2c384862c80231cd43bf400b8fe62192004c6bb0d7e05cc1c84005801638740028e2d18b60022006c04b01d5002600880051c5a0bac0018e310016387410b80ff045200247108031119226bc47088f9050e) (ReplayFast.packedGroup 6 0x83c553886f0f8632e42f888c5196d1f0e33d882a8be3170c2f8472587ca0fac1f89195002606a43e087251a3a236c3dec20318091c963e083e507d60fc48ca8013035205f43198847230a33ac3928203180a243c245861f1e321a641078ad70bba46b46824725908e0f941f583f1232a004c0d481ad08ae466c23d81db193e07f4086820f212506b666a87c1194d06a63dd867d1282187c78f81a92132333466b86970b6e05f43198203041e2f8455789450baa176c635878319a2333c3b581ac83531eec33e8f1f11c2426434b817d0ce2069c0d48cab116633044008471138e1fa442981a309cb17543b48cba835319f44a08f1f0d2e16dc30f909902fa18cc0d48d070406301c1078ad9128a17542ed8ca10f063454687876d035b14147ff8f2e8353250430f867d11c206a40d6845708e211ec0ff8c79021a083c55c41ad8fd2069c84c869702fa18cc2f080a519c6083c55c85d5103e339a052c7e9014906a63f481a72352080c5f380a586de2432009cb3116122bac5878013014a06a43dd87c111c62cd20d4caeb014a2c2459881810ce217844f389eb035219f44a086972132222c30f862f164a2cdc48785f30d0e1fa45788ffb12c225b4102850514ba175459641a995d62c2459881810fba455c59a40a990de3cc2052cb091662060443e87dd166a1f048ab4013961206045878b15002621b443d887d23162cdc3e0918c80272c541b7842f03a6060433885e113ca27a405487bb0f821ef43e18b350cfa250484c862f164a3c7c59b86870fd239144008471123e246448e8653139a25ac47588bf10a638c41e583cd03de1be439284e5035206b4052801281532c541b7842f030219c41d68903121224547088e450be62cdc31788db128202a2889c5d50d2d0dde0d5850508f20dda793c67d0fba3c9a794c87b11b53c7e402883e8b231e0c2c84945892a04340ff48db928a1a5430e861f11b5251632d8659092e251424b886495a71a1c3428ad2935f3c7c4d78f28936b1a144da48c58c7a177434c482b8bb61a5a3f5c7fb0e8620a23f3c11b03f9164623d876d1e2d0eae2a7866886ef03dc0bc418390da21ec8c44179918a07d2054c5e11ff627a44f28b1515e22cd41b781d508de1a2433787c10ff610c42018919123a245448388eb06ee194c4d9859107560f241e681f51056060c0bc87e70fd602a402f86d5222546c632989bca35f42c444e48b3996e2c2431988b30a7e0714718909109c6176c65c51ad8b6e176c2ea8d0d1a2614147ff51ab8c3e1a528d4c47108fa2f9a8d1d1a3235646a47c482c71ced46ae15382bd057639ea8d4c2af05623a228d1d1a31e8e398415a8f34a347468c72f82c11e71469e15382bf05763e7a8d2c2af05663f0a8d1c2ab055239928d0c0510dda08fa8cfc11102c544763f48b0e9fff19b42a185210f2e259a40fc6870b6e14144ba86171126207c4ad911d079a01dc1b78ab90bb61da482f8ce49ff706ac0d38af09eff19b42f946fd8dfe1bf431644838b5e0cdc2d644558906115247dcf7f1ffe23ec7fd4fff87360e7c7b44f7f9efe3ffc815519d8dd20b7411f519b9a3a11f460251939612464c5ed519989c638c28cbc35d053d46561f883eb0339464e1048aa68c1b029c178828485af0b5c3064fff872e3ffa8c8c48920d9463e1b182e8a31732fc8c58b34a31b164448b87ad120516462188590a31333a48c48b30a317335468e918719d546266698d1b230f245c23881a706de23e63f488f9138d461666a8d1d166a460e0d3836f08e21fa4486ce45121a0f320d1c20f154d06760d180190339222e402848d111623828c0c63112cd453e8a78bbc92fb02dc4be517f8ff2153287cc72f21f12316462859ca2fb02c414f517b89be19a28bcc0c109c216228bbc7c1177145d63158200a2e71bec36f86c6a2e311d48834719809a08fa38bc7170e321b1a445c8410dca21e44458866a2df1b948b6c7290d8d2ee63fd8bb88d4f1a9c84584e6a2d70cd43c051698532107a3bbc94311a51dce3bb87730d8d459e37384fca2cb0604290516383b204540fc51618ed21fe43d69125109e03bc22b81fea2bf1444316515d8eda1e9a8adc0f321dd262e4c585648deb1bd44e551598ff625da8abc4491e25455636f905d22a71ad43ed51518dd613e28a7c0c50e863ad28a6c4032297247c4df51498f661f6a8a3c0ad01c54516408886aa28714242d65141811206cc0e6513f8c9a159289ec32f210144ee2a18976a273187431581cca26f013c27d5135809e44ce37584fea263141482f512f89fe1b9c2c641138226045c017493980d624e2896c10f02c543b6876874aa257167409887a8a2531fa486d51278dde434a0b0c5d90a6e058427780d7005d44963d689550ff21da442586130b39448e394875e92cb21dc4b25121895207ea88fc95b1392214288ec1a70389446e02784fca2331a1c0d387e912de272c42551178b2e26344255115815a039a889c72100254446337817f0f8217ca887c7f3095221aa04ec061013944362519108a21700840cc510990222192462c95b118920264048668a20f1dac42751058ff2212a881c587009e13fa880c04b01c543fe326884aa1fb0a5c20f49a18c6e26821bfc81506fd43ee0128198a1eb1b7c82e86b50fb143ce00f809c8b531cc42d4854ea1df14142cc50e58092)))) (q (q (q (ReplayFast.packedGroup 6 0x3cde79b8e8d057639aa79bc2c705823d3273cc6830ea62102731ce631e6e3e541638e789e6f0abc1588e969cc73cdc7aa82b51cc5462e8c58f5f05623a728c5c2b5055e39a28c4cf9b1cfe0b1c79e5157a312455c73d82b31cc9455e15c9156a3133a847b182b11f3d46168c282b5058e3d028c2ce83055e39b27e7c14d02b616ba7c5ca8716a603146154f499f163d241578fba9ed73f3c8c28f6b05863d728c2c2bb057e40127e7cf491f9e0b247dd4b8f8b9a1a4255acb8f0196030c55a4b8f94d2031c5c751659ebe3a7415e8fbea2af0b2c79c487990f218744a0512d862e444639a829ca1bf02cc4b580e2a19b012c0d050c58cea032c0f749398e0e24e21bfc6790c6e1a5208cc1db083a10641bf81fc822b046408a802ea123013c83cc0ad01c93ffe110821f04fd3fee02886049eff014402a85fe9e631ac400d86c303321f6c2fe4f278df61c6c35587809e3f09643f8870710d53bfe4cf87a689cb0fac2728b7e9cb719342cb44e587d60f9465383f107d613941078b0889cb396c00986370cf21d941f584e49cb7004c31b894107d632fa272c69510f621b46608aa70fd21fe4272908911fe17544258cb7197232ec72cc9c912b6145237ac5430ed2159437a884a8dd718dc33c89e50f6a413c3754d618f6a32f637287da93d318dc33c89b1916a26c42fe46eb8fb61bac2ff49e58bfa22d40b789b180a606624d7c6590cb6107a4bfc28f05c125d600a80e492df00c412c430b8c720c2a4b6c6b30e3525ae025804f0bfd0406459810092cf388c0e18ef28c2f256c30b495d849e0ce2080c101128b22cc0ff81fd037641e248fc9a910d1040e0818109005d02360468085005d2446026919c904f1fec413490d815a04823bac8650eea219a481c94d03ce257246dc6630b0d14360ed81fc8217143408585ae9167075c0db81fa916321b426a43cd87360f32457c77709cd224e0eb90cc91170a9c7dc482b891607f240fc1b7121d1ef634186078eb221022c8ce45076e245a29fc1d70cd1145e02180e48353150c2cd41a383023c4a0c1c28f083102a60ee838e814b05fc5754013a32a0fc41f583e50026029443684cf09a621ec43e81a9015232f466981831a3634640bd84491e0e080c107847b18062b5440f8c9881531f740be80a9194e06b48ab8cd4815305f43ee80a903461f048c5820f21261ef468e81db03fa043c0868d130b22327a168c7b9071d068e0be8cc1197e140c16881a28a07080c5ed42d18a063c1c16881eb1cb1140e238847b1956207c62e42d1944628942258437183a0b4465540a982fa18cc3388f130be63bfc0f58203041e258429f8e5b0f5a26e42818cc1197e1fa43fc80a88a0711242228a4f149a301456b918b189a0b4606a890f01b607160dd90de83531f745d98b7f17122edc5da863302fe1fa43e091110ff219bc77f89610a7e1eb44dc80a990961e2c41140a587ca0fac1f89195002602945d98b7f1712178431981a701521eec3e08bb50cfa238434b909917262ea478f836f176e1a1c3f48471079a2444168896f12fe141403b8baf0baa29c2054cbb316fe05fc31980a914e21f0c4628bab175219b47bf896112d62554449897f035207142db85d50a4224245d741c58d2e20ac33e87dd111506a64628ba90a0a145c4598bae8153069c5d98b7f02fe18cc2f081a9175201dc0e288af1162224c4aa90750c0e17cc7bf866b0c8a2eac34b85b70b9a2ebc28289750b321fa407980a883532ecc5bf817f0c7a25043ee8bb51e6221bc10480a9976e236c5a440a587ca0fac1f89195002602940d4817d0406140c054863d12821f74798820f14f62b5c794886f15b102a6319817d0ce217cc4b588930406258448a8903034e0714107909114f63ca456c8e451572243c30f89410fba02a456b4903841e2aba281c3e507d60fc48ca8013035202941b485029117138c28f89ae8a0723143e1863302fa19c42f9820312c225542818ccd17c2333c2e18f2919ae14544598cd08a2b170c2a185051361140e46287c30c6605f433885f312d6224c101896112aa41d42f081a7038a01d4281888b17b62ff45fd851509c6170c8b289031213170c2a190c512cd222e3388f291982341c68785c3111634542a1850512ce165c3c39164911717548964503918a1f0c3d689150d0e1fa44a485030a2a222c0e98e45100211c465b897710a614142a08767197617542d6451597f601d428985050a2e1454481cc010baa2422445c0750f86240c28985050a2e1454445890982ca44dc78d488b8baa222c67349039206250434c87dd0bba3cc44378d049207187c31e890f19c506a605283e507d60fc48ca801319a6083c56a820318063ca468d81a9118a340a0d4c7c31a1632f40bd85c3035222ce2ea882b9e4e1a5a0d4c5c30c6a34442a18505105502961f283eb07e2465400981a9014a1f0c45940a587ca0fac1f89195002606a46698cbd1a160294459c20f15a9222e24584d4814b02942db85d50bba344468185430a0a18d44158d1b11b6080c601482b9a221a140d3817b108e1fa43b485970406255c4ac895b1806286c4b889c91c8a192c6b0885319d21e0c22b881f83b61c9608681fc814b069c34b86990cb6187c1018c031e52243c0fd8d1b19d2115c05241a987ca0fac1f89195002606a43928cbf04062f6c7948cc10ff2) (ReplayFast.packedGroup 6 0x449e35b84dd0d7a137c9084409815a018408e421d80aa449a10dc21b043a1022938c051248549be056811ca4db05bc1c8526b8d621afc3af5269a1864872933d0c922aa4872932d0251fd60aec7bc52638c6e003c8689206a4c314b44d684fca4bf1d1c1a880c71d1d191605e82a28ad3087c11182de8ac7158c3228568a19314ac86443b382de0ecc1c7525d82de107292dc5a10cd14966397875aa4af1b7438d92558d661d6a929c6ab0d761f6a923d2471979205e3d988170d564522005c87b0926002a928c6ab0d761f62927c3db0725493685080b10cd2203c150524b849a0ce2924c6e50dce1812923c6ad0d761d6a507c689141d4916397829ca4871ba411f52418162039a91fc293083d48f64028840a47704442d852398dda1f6a8eed1490fb60e1c20e428385061012663c9ad03992fae231845d198d2f8e8ee8be317d548de2658c0f104944fe3b68ffd13461e9a857c5c70eda3ff44d190d49ffb1db40d446478c8e20a27fac99b133a1eb44a6884d0c8f191c89f4fa7894e42ba4c3c877130d3b167a791a51f2137de6d58df70f2237f275fcecd1d7e0abc7624f979f2e3e9c7fe83fb20093e5e7fa8f9f07ee3e5a7fac3fd07f23fd284fc4dd0bca18b27ffc7470f4d3f4e35886b90e363ffa06ac0d501b600ba7e5c63b031e427a0bac38102e93ef630e862b0c8505d60d781749dfb06cc03944bd9dfa130425e8fbd1f8e17b477d4efda002130c7e98efd0bda3f2a800cf07200217b48044be388ba2f8a040c53d0a6e1b84869407f8bc219b44b9400180fe000404051598ed221444c681a8941f07548ac4a0d941a283c0175233924a18749195235893e416a8d5c1fd03fe196c8d55233900a12ac43252318c7a1744349522f83fe07f430f865b0d252e2e22f8459171539260de8e48a45b1754914922b8c361a4a914c1110ef616ca913c5d50d26186c30f85af0cca07e28ccc66d2331489635c822104461afc3be833a97c7116422f8be29f170d7c084808502b92ad655a8f8a8fd719cc3f5512590de44928edc46523b5270e3f489c2a44706dc0fc51a5854e46922a2c4d90a8906261068188a40b1fe49024b8f8cf62e3a8c6c735231946560589194a24306f4890422d842e08b2240c329090148860d8890ea40f18dc903521f8c7e25028d0c3c12341396e3b48e5b109d16a633480b90b5126462a189909333150c3398998a42f076c40586830cd1462e0ed81f8a0a310ac3f5503b90fa0dfa50bca13142e1d1c52246c98f821b242f94a138e861d1450946f58b761bd27ebc4db09be41424e7d217139e483c7eb887b2426280c81c8a4f1486136c81d918b1492487631b86791169462e35784db0d821f643ed86370cf217fc0ca918aa427137c35e84dd0d6e175490985aea0771d0c35b84db0d7a1df451f84e32076294c3b48a469407136c26f867b0bb6161a4f6c9ed0406280a81cc4db09ba18f42ee80990a6d3f5e35b86af06fe1f0c462871b149e290c3a18fd7147e138c5244fd789b640f481c87a106d23f5a90dc4e30e923aaa90cc4db0d821abc31d85ff116a06543ed49cf8d5e1af4907875d0eb6136c26f867b2432273c06f85db0b11486690c86af241e1af43ad867b09b618fc2ff8012a433483c35e86af0eb619ec26d86c1243218dc45a88ff0fb606544e75219803a00b40cd91bb242f277490ac205140141063188a48a07f40fc7ed878b2081484e088877f0b5948463bf85b4a41f19f443e8e0d231727ac1018a00939f273c4f0820913a1273e1018205139d46268c59188a41b089c8ab82c9230910462088668a35346a4170520b90162102445c88b1ea924263f98908a413202c3344909836a18b2290c5050cea18d4271817d1c6214844b08955121143562e390d4a40f19e42ff520590e21e72200c4a122110ffe200865107fd20b61a89204904b2094323882ca40b1d143d351c1816e1cd48e0520389fe161a900c01f01c543c602786e721e147fe3b48cf8a3fb33fc3b88cf885af02c416b508f844a088c21042198432423a8fdc22305421af401751f981620a6a8fbc40f079547d63d7837aa3e7156c5ac51f1912e23428f4c6d923d1288601c8a20a35f46bc1184abd97e6138c5f64a7f94fe117455e51d3a3a62fe28f7c477198547b60f38c0aa3d7103c11847238e460a228f4c03b0461479e3b48c94a3cb228449351e3990203cc54c51e18252016c03c51df8a4e473a8eec46b08ca117c5ee51afa35e03328edc47d08e22f928ecc1e70199475e0f980f8a3ab01748e451d388de337a124c05d049147463938288a39f017c18691c8a39b0f8412c51cb86461e0a8e4c6f9048d1d463a886c6a38f02b408f4a5994b229e41018a6aa38b02dc3c243cb8076221a1e4c3cb0c2a0f228e1c0b7064e0a7a8b5c7290e0e16948b551c1865e0a7a8dfc07b128622628dec4950e4946ee31f88fea3731dc442751b78f6a0e3a83cc043029641e28dac7290eb5202634188088a6314c4370804909fd45c640091709e3f01ac78f4c6798ce245c63a51b3837a12440ff511f8ed214543f4911e811718ec0458193039946b67448f4705963f0a8d4c29d054602c4174519d80921b8429884fca3371cbc37482d50ebd4656169804d01d5463618b829e9d273d441638e92a2fb1bb41de87de9e9b1cd48be4f379e6e3d8474f82bd1f81)) (q (ReplayFast.packedGroup 6 0x266c82fc9550f5a417c309c61310954a8e33d92a2a5e319dc22592f0a6ab187434a53538cb23832141c1d308660a0a9a8c7fb086a0a0a9a7c7fb086e074c20151078ff2441a9a5c1db26954d36720866722414d2e24f906ea693173497645a98b5221aa2d1c63f037a1fcc254912112d24c1418c86610d2618b42d18c5e97731fec1b7843117714ba68138f6905663e92924c9a92159446e33c89ad24c51a9e06c80e1005d135e26b86a6a1bb10a49744639a1ba061a2fed2490c0a17f42c1863922354d1e42f83370f05477e37084fe8a5714ac27c50d78c7e1a624bdc2c912f53d668ef822e9e0b435c25a4ee9856625ea76fc0e3015e07e21d2cedf268e4d241d283971e093b7e76f8ee91ece0e847aa4ee987320e9c7ac4edf9dbe3b841cd8ee8a6934d1c780839f1e254d1e1d483a3073a3fe28c2c429088630ca8abd157230a0b3415b8e5e9e43010401e8f2086f31ebc1bc51f1806e47c403d53458da208ba9a1c247000e0a229a0c87125e9265e2ee8996a67f21bc86a47e7892a1f9a99ec98d23714cee23e911ea673125c43c53378f5a25543b490ff03e6396a99ac9c50e121faa999c743069644fa998c061121918460a981d703f107963a185430cee1da43fc86870a0a145488b89570c22253438489730aca079441453078baa4c1a997c1b3020e07e28acc5bb22b14cb615987b6a6570f441c5418582d20612994c029003a039a993c38b114e05c40e648c382da07820d1c7c1034507d60fa8543118547c68f8822ca64b02dc151532380ca0962990c0b705354c7e2f485e303414c762ba82e4998f18ec0c98cc6a5b71ed41c6416581ba05920fac1d5035611bc0fa493d80b600cc094807a89cf1b3c10c84e7127a235a8d6d1ad25b545d62d49174982718ec60947378e6e0a8287fc9550f5a43fa98dc87b06fd4c6601c81ed01994c5e02f82f7048d46b698b91ad05760af475051ada62e3a3c16391aca62f0b2416582bf1d114b6e98b92db1cc20b348d652db85864b6a98bcf4f1cda0b047b153158062457a989c48909320fca988c8050cfa21dc41f530f8e6e0a72986c16d03314c2e0d890d726094c2627283f2a1ff16742cd861321fd4c1e08792270cae196c2d7862903f14c160d881fea607204443153018a3a139a97fc0a7050948ce205878487b70f6c49c52238302111472b43418c160d0239cc739053d466600983f29ffb21dc9194beb8b763ff25f1cbeb17c5414643a9050a15718c48cc464583ae488a192c7390c8903b61ed8325081603b485582a2a257170489550df8bc6437a798c02b1e61458643791608e5b4b6439645218b761482828c67320a11cee2a4873aa5fb12848a252fb8dda1f82223c44725e14b6e1628e648bf717ec96d52f9a34249c442152f7851e0d6c17252f58ff220a2979c5e90bce0e3a30ac84f10a2194430a861302f1396e42886131cb541ce3b48c928b9741cc19185caa5e31d1441452db851a163a2e9c5d325b5330e37482330ebd11ce2398cc2a2f717948bd52ef856a3e4a976c5470b614b163ac88429dfb1fec3a292c4849f093c77e44f789ee17fa2e5c5470b96450a434c4a10ee9124e3f9849310d12d961af8b64a5d70d7c081815c922718940d9891292ff0d6c4bf495986b630e2291c959128e148a87ec29121fa00ba974c43318714b9e3b48b9ca0bb006c0158198907702cc075464b8b8614543b485430a0a256488b864b12e10e261c4927d20ba20ea129c25300e54ae623192b8934b186c2d748b7916e2692868c5ff21a217f20c6c45d08d62e5a0bac18d02e94afe1ad92be97d711ac5f552b186fa4ac2972c4a125c724ac30e8986a5c30f8449c52df84760b7a96ec36502c54b6e2849228a5b3089411184188a4714142dc8522a5af3f2c01752d58dce1b9445a47a98eda1ea2969c04b03354b2e2de850501ee4b2a968c23306ca0ba2967c767226113b6119897e86170c2c1df84ec8d9319bc36452cd8d621d72965c4730eda05e2964c76d061d4b1e28287e2a58b10d441452838cde4a0a961c87f11894b06030802ea57f0a3c16f417583ba05d2897d12f0b114af62bb9136a577176c3b252b988ce318295bc6d104612dc61478b70a56b12840c152b38db608c2958c49903054abe4b580e4a55b157c94388228c8f22f44608951137e191a898c5b92261129e3bc84a6a55719ec954c87f1c194a9e06f858aa54b1f74815522b8cf6173491590cea547173434952a18bba1d9294fc63f0d254a762a08596972b13d490e49a388762e523d4c7a91346167294dc77b094d11462ff84510bf94a664cf89ba926b42a43164891912224d294bc45d08c632928f7c47d23dd4a563f9849d22894a4e37384f8981f303c26540818a12174c0405291a1ce22728adc63d0ba21a422b3d2870acd17162e2854322b54a3e3a18747151d003e31b800ea51b18f428485d10a6d142e26e850aa51718dc4b59262894f1fcc253886aa5131d1c2b248c392e6230a943c4e10f764872942c5d50ec94a0e0bf86c8a503056c0a7833ca4ff21fc1bf4cdf8ff21fec66f527d8dba1c6a93dc54300fd1f4e3e987cf0ef10936126835f067149e62a1895512ee49de307905ea2a71ac436187daa29b1aa48a94bb9a29a2ee293ac6af0d821f6a92ac6a924a9427e35b86c10fea427a939c6b10d721c6a908c6fd0e35) (ReplayFast.packedGroup 6 0x175488f8c4495233134548921f18724e8c106821316752a4652b8b3b15da083c5394a5794ae081456f4a8b88c611ac6144a89989a2a245454389900a0e22545ca8b189e2e049c48c38951725946274a8995122a2c5af8203041e2f049c08a8c95132a24545c3e915f12a26626939915124e4443e849123552a26544800b0b9216f49d88a8c951303bc608876b108e19f49c78501151230e443e84910d2e4d0c81b847518612a26005938f042a11a46188a8d10024c1c9c18c44950f19942c347ff8956043498247fd8ffa1ffc8764a858f5a25543b485c11cb5072e844867d258503ce191836a801730ec0e5800b01e630e45428213041a2cec60f831d26b214049bc8b6308ae03bc5a88c1106921fa48358b59271e270c3b5915913922d6c4cf923121aa19f45b04a8581e630e49c380f31782307c18e93590a02115c0778a85211219f45434a85a0d64e3c5448a91150a1fa48ac8a8b0ba248c455ad36f21ad2a1e60f92c283eb16ec3a187f926821da482f89b281e7488460d81f501e629ca0fad06b2442306c5de921f17861d0c9c781270b8e2cec07481f5156a21ec5df8a871789306e0798a8d040a2d7a55ad06b243e1d842e885092462435c7568657027a16bc8a18fdd238213444d7400b9876072c0059184951f03140f74a878ff22a1a005c00b16bd2a1e33987430b8e150c3b4935720be04f44e5c94b0ac9002e0058a8720d603cc074921f0ec24e3c4e58c35186630ac55a86770e861fe42e383e71d5a30842e887e90dea30b24e5c205243e41ac9c789cb0cf21d9491885b7151e31046218bbd187a06c41f3876922c2308c4d9847110a6430460d87bb18252a3e835921f0ec2387462649cb83a60814835921f0ec24e3c5478e010cea38746288c4718961a1c40085430bc20f9c3298c271396245a70ec0c50e8610dc7504e01a0d6310c61e83e70ed2308c238885307da306a547d06b243e1d842e8923121ae196c5478bbd099e4292547c0c50b8e3ab43a18bc30fce429460884d1069a3a2a543c0f31519283e8d887ea81e741ac2ee88c509a63872005d06b243e1d849c7887b1e524c6c84c88c521ae196433580e90ba2002c0798a89150e298c5458a8f251e29cc2a184371c02283c4d987ea81e707d40798b5283eb1d849c78205229e2f0a079cb5916c22cec5ae8b5b16a21fec34480f303aa17840fa51859876072c5af91850f931f2461c5185a11219f432d85dd20d638744628c390ec22d7c103918510fe2f040d881fb10be40be13c90208397072c57c4afb8a4e08620e5d39118762d7c9ce8f290c7a25049d693a518a22bec0e588c521121774983865b188e22048de85bb0ed2309c608878308f6133c81741cb8c7a25040e553a5a75a2d7c9ce8f2915f2313c9d793a527634c1c62253af8e8618f44a0906b0ec23ca42c985bb0ed24e9484485dd0cb6410c8de8782a75b41ac61f539da73a2d7a56fc20915bd4e8e9d18a62a75721b434c53a98cf638329d3c5d521ad4e769ce8af8a74b083c5464a5794c6080c52b5315a1364c529d1c20714e5391618a93208a7f17a429f48538fd2200472283b7876e214a9d0c66f2741412e056904aa60300dc98053a18c6217ca27dc05309f5072e1078a8e838f072c0e3862ca73f00a401681e122f54e761018bc0a7372a341078af8a7332f049cac20316bd4e3e9ca83f118724e3c9c69394910711644415397a636004a9cacaf91182004c9c8539386fe46629c8cc3904222d7a9c7c87518994e3633e938b90da38329c4cbc1270f081c5af538586fe004a180c30100be425c8fac0f9114a2372864c57721913fee0ad857701d101c628e80370e8e139a01fc03f00e1250e33f8ffa913305a48fa407d9286226403e4ae7864242b252dcae70186032c52d488d8bda00fc0b487af07422232573ca55018e2b9a9c1c50521c525464a890aa9ff701547fd510fa242199c8875381821a39229bfc1c50c594df628285bf0b39438e3b890e2a6f71e2c3cd8df8a6f3127c18e4e318d061d6490549bf82fa38c24a8c96112aa44c2460c86d06fd22f6086810112d626b40ae45a9925a128c408862b0b5207f2326c9531051159e45e88c112a226fc41488250c9a159a9bbc1db0cd11dde3bb84eaa6eb19ec2e68588a6e721f434b53718d0219a29b7c67d10fd2eee5dd81ee8c2306c4422861101051cce399854ea12315dc84853438b4a1e0a980c6cf26011c9e0ed88110946107a34fc6f90e4e0c0c9a14187a13a42fc84b869f030d3e1e8148fa506063e1a9b6c4ab023621ac33186670b6a18a4100536ba3460b7c61c5369842230e29b3c46308ba33129b2c2250446108a9b1c27703994d860d881f88f5303d43d4535f99761db462e52b9874e132a448c89109952f2e5e58bda97bb02e40904bcb980a1f046014bc9a5722f2c5ee845b17912f2e22c846117954ae622e92b8a35f0b2c36a91aea6bb0ae479a5251a4a20a32637c137212514a667e8cfb0f8232ca033c52900ce1442489cc6f179a11bc63141af835e244a2cfc7310b3e153a92dc1f724b5459e37385750ec2459c27c805306fe20d40075021a042415e82b90150f0e405a810d01920421e6481151a5a6ba469c8d28f88a6bb3d1c7b182ad1e714d6e2468878a47f00bc148923e849300d4124852720994d660d8918aa6af1da42e087f921aa))) (q (q (ReplayFast.packedGroup 6 0x10c8a34b0b961605f45c148af8db622bc11644b7895e02ac25b472385e2029c3914b6390be4d0a27bc67f09ed045e11188b315da47ec14d8023022e251257fc6690c4a07ea576c223002e00a405b894494a721f49c248f58c82024c0e6469b826a0d5447a90b121ce413434d9316949f0cbc8e24a4783ce43a2518c87508d2441a276c35709d928963bd936c9407176c91745fb8cfe17ea466c67d0d2d17fe30e90ac878322d41e085fe8c07136c00e802d033249d43014561919a18ac49641e3a43e2e0203fd13112ae253433a85430d0a138c4a8807f03c615824e7c4df0bca19f490445238ed221cc42843ed818e3ab20f2c1e50a460fb406f84db09be176c51243ed87da28c44e78a0b0a46137c2f281e5242e1af4357875d1405289633d8588939f28044e7820313d5285606f875925ed07960f289cf87da28c431f89cf141606c42808c1f213d273e5008207139e28e20f2ca470a4628044f58a4315fe28e481c85bb147e14845248b8106fe4c6c527886d03ca294a291c9dd0a4628944f5482b83b620aa291c9dd0a464854505452387da28c4014802326b24de409043ed948e2bb41f68a1514164ce45298769243e21f44a0837f13d618f45248a3f0a46290c3e189dd144b083c5004a1596c60fb65278aed07da21bc5298f290eef273c50543ed87da1ebc1f68a01149e136c00e802d240e066450a82a5072a17ac21b867703a62bb452384db0d7a1adc903921d26360f04529877d0ed237548098f65141e010436d877704612856527843715da291c35e86b70d5e28543ae87452636294c3be876920450fb65278a01086e00740168a4907da27ac0cd817d15da291c35e86b71e2a21ec529877d0ed23c421f6ca47149e280421b81d30cee29242f08a0f14862bb43fd906b147e41042a683ed1449026e32084db09ba026c29b4ae1a6722b825b1d20f15d92d867cd8f8d05763cf25adc21315a92bb651c8b5b140240e457649cb90e6272a5adca39148e2d8c5ad8b609703136c00e802d240e48745bac7d503312d8657f8a0096b7390c5ad87af1402293c524842903a619c42f08a0f16c2290a507c7fb0d0a150c5074b639472291c51f8a0114a621cc4e589c912b614545218aff16c346ec5764b5b90ea293a59dc10d26c12bfe10889ea95db084c4ee4ae1900a4e7a54bd20723424872545c1d525950cd619a812092c348348ab481b886e1faa2f7c94b12c2157c40d85ee9397117c4ba452389c618cc4a891310386148a4bac8010ed2213a4a3c80b128d25c6319843d2505252631d85fe928f076c8bd47bf8a0246623d7c67924311dbe90383bf24391c8624a81208d9b11d478b462f8e5e470a30bc96b228d151633e86908a4b1b3428e803e8a0f1414271899889b3026496e44978aee0392055c0ab092a125c8358c86892f12540558497190e327c31e8940892f125c24a8ca1191a2524248849516e621bc21b87eb13661eb448b8c6a84371a142a18977139502ae24a8497194202ac30b849510de086c54e8b75041e136210dd21f092a185c54d8971160502ae248849518d6252448b821b0a0e12544a48a8b0c2e115c54d80ab16e5141e4e290751292200454586310c2e1254283887d0cfa2bb434b85cd191a138c33689bf16e5141e0e0862f1539086e24a821b09b32c0c90f8c9e8437252448b8617092a2a6c5458949092a115c0558ae112922a2c33789c50e1245dc24a83ed18b902ae2e489c50e1219bc77e89c9133e256c4e389471436200434386310bc2074c21b934f2182086c4b987eb105210143d787bf09b21c84055828911ca23a485385450a0e1dbc388912b0a4925c61078b729293133c2458491092a318424b8c7d0fd2185c54b845706fe31dc4a489410d321a5463d8b690b6e19ac33d87f910de436c63989c50e8603144a686f50ac631d427185d118e1252631f8aff041e2da2429c0ad12ea2432317cb75041e2c1230bc491092a31ac983861710a6122c24a849708ae2dcc317886f194118be3178ca1225227143848c79190e10dc83587eb191918be0d386350c5e32842f086870fd244a44e389710a0a324a317cca119321d9495d85b719260794646461790a6125424b861719464c1c4a0887d192e18f431b87c319163274648852116ed185e59d886d0d0e214c2488495260e0dfc46287c30c2e31b464a8c9b1912323c0d387e90bc218cc336850509c6252483a89bf16e9185e43687c3118a0dfc9838853092212544a0862f0d0e31ac6438c8d192632640d387e90a0a14542f086169677122c24a8c79260e20044298aed892e12543c1849118d6327c6499073128221f4702862f0c7a44642828c8690a7125458183ed0916125463c8491092a31ac24a8c5d092e125422b93071926214c5b94a8b892a133c1bf8c9890a732843b4885295131a0c60447c99c9a45c2005cc4d15162a243e48b5f260e2bb459d863f0c6e002c6228c4915f2148461f87c310fa4da259dc00b1256250447f8c391862116459d4aed80164c1c83b8a9118222b7c61c846115da23fc59d4b519392256c8984b3ba71e313c622911f187d2bb656f8c390c7e30da3e4cc4d0f922d7a56fc9410c3e243a548c4a325c51f263e4921f27352a265448c2495172a246128c4d1522002c544867d271e2f049ca8af9243e390c31f91bb1872313c3498c3f1516) (ReplayFast.packedGroup 6 0x17a4032841f08420f441c7406580ca34bc0198d6b04e601146c880331ad624446cf879b1b3902fe2f186210c3214ec29e8577043901960198d6b00ca09c468f40659b2a03042f385e90722364c0198d6b0bc601941cd917d1b45019602280751b2a00cc6b585e30c4218640328013017e087445690b7263a14f205fcd9d008a364403a86210c32366429d851d098632b2032c03304e635aa022c03304d635aa01fc513115900ce01f8d53008a00ca01fc1471b3a00cc01e803f1a7602fc6c88413119242740248064817f09dc01940498dee4c5a01fc03f00660924113827705be0b842be9078807f02fc6cc803f1b46051c6ce80330cba188432a86191b3614d428c8049008634bc2c481e70ab22e9a024c1471b3a146411382490066012415285e70bc602741f788af0fbe155c3728d9e817f00cc01e82770066104c16d806584ca360a024c15102960b7a01fc0330caa18640c5803f02a61a4a01fc18b04920a9401e81471b3a1b441d4823111a2422c45080331a7607246c880491b3200fc28c8d9b02b22d8c697404980660924330865d0bca17a402482db1b06088403280d5017d07260c5812704920a9401e81471b3a1b441d4823111a2228401981571a5e02848ec418b84920a9401e81471b3a1b441d482310066062c6cc81c91b0609dc16dc1471b3a1bdc01980491192427412482270bc6364498b8d3b05b613fc29683358f46366a16dc6b10dce31b417141c984ca00ca0c5c249054a00f40a38d9d0da20ea411888d12116232484e8033044e178c2f6803f15aa144c13b82651b22360c37b93171a76062c04e804305bd062e2f1801304920a9401e81471b3a1b4411888cf115607041f7818b042632c20a3c27d006501162f185e9039201140cd40339a3e00d411380331b22104c4688897028e0b6c6ce8c5118f634ec13f8c75066a31ba63acd910492089c171916b18df1e446d04c518492089c63e8c5105c50b6e6c882db006a104c468889704ce360c02e814300f50b6e2898d9105b6368437d927d0492089c17042db806a104c464909d05b61e5e17c91d4828f00d420988d11142232484e8249054a19742f186551b36051c3d18d9d0f2e144c28d8d990dc2477c27c804f0aa21634697927d019e1bcc38086fb000e360c6d082f9048d1e5e0a380350826234444b807b00ba0b6e1338d828067347c01a824904f20d5c1b28261082636746c188d100ba225c3cb8d9b0a3e1e640198d9f05b634ba3cbc797006a104c46888970492089c6378d9f18ea31f41734c758cc2197c32e865500f61e1c0978da11a7616949a38aff02451e5e01a841311a2225c12486550c32369434887971b3e31be16d8d2f18a204dc03d4c518bc6144c28e8d990aea4a4a612c12f03e629ea209c249054a413444386d90da20e546d184131b392bee37d8c888493325c124803504ee347a124cdd518a2325c2f18afb04f23674124836b04ee09841758d1f1b06086446b88cb268a0e5463b8c6f1a5d09266128127192e375470282791b3a387462886d90c4a30e4826827704c20d7c4688d1f1b06304444b805d049201ec1e284610a3e365c6cd815518ea34ec1868da0984b325c6128d2f15f618641658d9f11fe1d8257dcc971032002c72d8d2f184a09dc68f827915f63672612c6550c32056c3494afb9baa314436c8c9706d6098461282eb1b062bec1174c7d8bc631f272dc2c71b29387637b82611b05381632a8e018c321a52273c51d09cd375664b86550c32134c34a4c5198a2368c2f186550c321a5464ec83524a1326e2f385e30fbd314664d8c511b29104e2f385e30825326e6d18c970cc2197c9c78da509a630e464d83b51b2a1084005842b08862d4a64dc5e319161f7264bcc971b2131de1ca83a918ee354a612c5e3072a0e7c1d48d931aa630949794c498f82312264bcd950576178c64ac013098630e2645c819001532262f385e50dba45b263ec5130a3a147c6cc92bd1b3531ee02d813100f531de025931e8d370bdc34d4c758642134442f8f0498e320846264c6d808617942f480ad258131866288d7b056e35aa628c2c9055e367a627c6190cd1312e46e88a501f5311e1548ea08573311c15c8e77056e3a2215cc2cd05723e22623ce8f1f220ad47e14c4398860af416282ab1e81310e6218e6d054e3a0a621c2ad057e397a620c6a90d561dfa61ec02300520472508c631142130ee43988751a392f5e37282e68b4f18842d3866896fb2ed43e08bb2911f2df4657820717ad1d2e65f88751965105e3bf8011082d104e36f87de8823223c3a5413b88261042019c033027601ea22ac45504610cd6056814f0b4a01ac19a4869902221a2489cbc912252f1601d91ae96c700e48f644e7806e139a570c34d178922be02088ae937f00cc8f0488d866e2d8a36bd35b15c1093e36b888c8113022412746338c6626fa61bc63722351b5636a932c8e470ab43914c3585aa43e244cc4cf27090e861d088989867053c8484409829610224bdc3a312f500fe36b803e985b0cb49194c2ba24e0792614d21303c91ce60879226817b02f439c4c279fae07921a2c349068a30e2612c3e90339192e343864a98471a1493c4c1b8b7644fa5e2c0f5215d2f0e3369180977f19bc8bb4b65810a2d925dec67925152e0e23591ee80df0964037909a811706c404581009703)) (q (ReplayFast.packedGroup 6 0xaac9c780a3050203041ca85e70bc617a41d882f11ae2360498c86a5113635cc85f83d1111a0e4c69b83f50c19019605f80450556028c14080c1072a178c113803b05ba01946ab83b505e2359436c82311192234485f88a1019a0a2c17783f90509019601d8227044a0aac051828101820e5432f85e30caa0ed40328afb1086313417880cf113a42c477482310db237fa178c34306a6004c9b540cfa632033c3a18dd280cb0ed4155803b01460e5403282eda56e08c436c8dfa85bb089c140834301820b7a145c0bf0556028c2f385e905160a141fa839305ba0f446e242dd87be4372145c0bf008a0bb4178828b03da155c6a8428b9b8a361c1ed8d3e828f00ec01c8d4e828302fc11280450282356c0a38afb0f4635720a3cd5b1aae030432a82ab05020d0c32e82e51abe16342ad81eb16b105060a3814103da372c3cf8dd282831954060865d028e1634140834305ca0aac5ac81411b96156c6e941418556030432a82810686051c172865d0b1a2d6405f839505160ec401c82ab01460cc40a0855b263235ec16e889c8663178c6f78df11aee2f142ae81391bd214c4692428b872a0aac060865505020d0c0a382e50cba16345ac80bf0cbe0ec41da8843189a0a2c6f888211be90a2e01c82ab014605042ad93191af6227485892b6828f02fc11280450556028c1ca8afb028e37bc1d880391aee019495b4147817e08940228afb028e07b43d18dce828f028c01c81410556033444e90b10f46089457d83950762221c6bc412587620b7a05fc045017e0aac1408343018235546d781ed024a36dc0a3833105be087c145433193e20a2e57d87a31b71051e6db80c10cba19546dd82e50b1a47ca092c0bf072a35540228daf0d4a36cc0f680390556028c1408343018204f498c889d113642fc0928dbb05ca1c8c9c78d3d111a3702092c93f216235541408395028e0a2c2ec85510aea36d42bf8dbf0dca04946dc86cf04620ef46b7428b85020d0c1458db915f6087c16f926a851742c41ca828b256e35ba145c7291985051e1a1853514c5011605f82ab014601146de81471aa901161d882ab014601146a78d7d028f00e40a3404585160e5405f8331072a0aac05185e70bd20f2c46483e1217e0e4c02283f51b1a0bb414243318556028c6de8d6f23ee0112145c331051602fc15580a3072a00e46d783b1076a375c6b88ddb008a1b648f5428b89860a2a198c0bf0556028c1ca8d551ac601141d883b511ca353c6b290b123d10a2e05f83310e020a2c6b187911ab90bce1d88d4e85170e54352828b07ea0bcc1cd87911b710bce2f385e907f50a2e0f680390556028c1ca844d1302248c490892705e642c485f88a105164c6434e8139046234a412f8d7c8663198405f8281072a197c1e9833107ea10841be898105d60bcc178825900d63522198c3950d4a179c2f4833105e60fee6de924f1bcd0cc60f683950d4a00e415580a305020d0c060839b1b7a36cc02288e911424c6460581391a7a34841988b4d04be0b7a1e9c2ab0146358c1798045217e23c41e980bf1aaa0aac14086610cbe107c1be83fb091209640358b4f1a690fee05f8d5505020d0c06083b126d50f4e05f8d550737179c2f483d3072502fe05f83fb0cc2197c140836d084214ec15580a3072a104c6a8839b0aaf0bcc1788d6325c234d229dc2ab05020d0c06081ed16a614d611982de8a5b47942264413872a0aac05f83fb01460bb41cdc28511ce0dee0cf8335898643aa05fc0bf1aad0b768588886817f02fc01d82ab01460e5416dc3cb00cb0194468424f8bce17948b740bf817e09746b842498f2235e205fc0bf1ae107263d08d80817f02fc1fe83f51aae371412483e10391092632a8619099e1a520e4cd8700720aac05181c9028f051c02241c99b8a087c14083430182179c2f28dd7039208f4172872915f61b1c6e786f30492217c3d08de084930bb405184b709620cdc0f88d3f025a0c020e4cdd705da371415586610c4a4e3c6f0885f096e12c419b81f8817f355c15580a3007202fc0b480390556028c1ca837b0d460a2c0a3c06511d102fe48080659142291a022c2f323a100ce0198d6b00ca0eec0a380651b2a00cc6b586610cbe178c6a980bf008a110421583b1077a10846d188211b3e0b748788c2f0bda3662022c0bf0316354c0a380651b2a01146c880331ad6198432f85e3046630e416184351b3e43c46cc83b1077a10846d185ed19b102fe0198d6b00ca01146c88d95017e367c16186550cbe0ef44218233189902fe0c58d53028e01946ca80331ad6198432f85e305ba43c46cc83b1077a09c41398d930842368c68f8d9d017e093c2f6851d21ba33820a3c1470317178c00941858f2e0be44e9414780ca00cc6b582390bc617a40a3819b1b2a34bc6a981ed0cc201940228d91006635ac32f85e307620ef46c984211b46062c6cc88ad030a14c429683351b3906162f180331ad636546a986611a5e07b403283b11b26197c21083bd1b46062c6cc821d0aa200e40228d9105820e5468f813901a6227445481c30309062e2f6824f172210ac5cf4147808a36446ca8d2f058201941ca80331ad6189430c81c1028e354c01c81ed0762364c0c288ab113e302c69d81cd007201146c880331ad6087c2f285e900c200bc04f8a46828f019401983bb1ad50196330865f0bce) (q (ReplayFast.packedGroup 6 0x19444388c9213a233c0cf88cb11e6072439782a3013e00fc0a3839501460b6c03241c9a71e179c2f482eb051e2d3c3d087931a9237e46eb8327065600e40f68d8d1bce1bcc226824507ee0f141c98dbc8317221c46588f311a22284467819f1bc2359c0f68c0b1a9a130c22683f5211a0bac50c414187c212ba09ec5e30aa215746f681258dc214aa066ce070f16380a032c03f000e35f4124803f019a001c03240cd807e001c6a780a3008a00cc6b881ed0199034641a87d8819b353c6be872f007203443808d6905f21b7411185e70bca1c5c066865f0bce178c2f48623024a1f641f0801307860e4c43f840b10d504966a785e70bc617a43ac883509f20f0c6bf8d7507c217b45b8839281a31b742f1938f04562d746c0875d106a1e546bf8d770bda15d46ba40a3814600fe0038045006618843118273007e0344092403f846619840608273000e011401983430c42188c312818b007e1c34317825f07de07e409e815d028229ca0c5c27302d3001c1a1937b1bed05866eb87911b9d05060ae8a56824b0b041628dd281a300fc12e870c819f357c6ff85ed1bd503363c98d8080cb35f43c58d7a8073088c2f385e5007100fe11185e70bca1cbc37486c680731cbc7104007808a00cc01c8147000e353c15e803f1a6a0e5444388c9119e234446588a3033e228447981611aa205041fa83351aad00fe01c80071a9e0af40a3804500660e5452783f500ca355a003c039028e0114019834301820e5401f91c1149e0a9417492e1019a361c6b880d109823714067840b0786079c2648de1106a001a068c2230686470406082e915f602dc0f383430bca17a40c5827f011a04f453540cd808a00cc01c803f2382293c97083f5054a0cbc0a385e303da033406884bb05ea004c5b540d1807201140198223068647040608a4f05d22bec15283f5072a034440c8453124642c41e58d791ae6102c1e188350391034609284b9098a0342092c0cf0d5200e402280332382293c15283f5072a179c2f1844d124642c41e58d7308161f641e140d1819e00e40a38045006647041528a4f07ea0d0c06082e925c203341ca80d1110e001c27440d19b021f2c6b940078de6221c003855124a9001e46888a11192427406880d3000e0d2412340cf808a00cc1118343238200e406082e915f60cbc05b824f21020f0c2d28c2d1bc61e8c6f240cd872a35a4032c88706f6233a01fc03f03da01941608039028e0114019873504460d0c06083950bce17940668c0b113a227c858819f079635a438380cf02821b1c17483f50dca11341e184bb01da35ca066c73504460d0c1ca85e70bca34dc69c88870e0e033c0a088cf0d8e0ba41fa819f0dca11341e184bb01da3502032c2c10072051c02280330e6a088c1a180c1072a197c32a8125110e232446888cb114622844798161019a2bec03282e91086351c6388d4a819b178c0098045006600e40a382c104461cd40928395110e233c0cf88cb11e6234445088c9213a228c0b08d450da20d0c06085e302d20ba411388190dee033419682310f423532118c65d0c42217c3c184170b5e173492a40cd8cc20b043128201019a12ec17a844d167e11bc1224227872a130c22a416985823252092c2c10686030469b8c0b113a439c09280491af1049632f865515f6019417488431af631c46bf403f8072051c01f81251ae20a941ca88871192234446588a3114223cc69f8161814204b417b805f181603e41038b4e824b00fc01c8147008a00cc1a180c10249050638383290f0a007c8e64125854a1cd411183950bce17946b88d8705d21c1c57d86c7049e373c17686e71bb623446e3908b0a4a0994691403f808a00cc01f8d87019f0f84240403f8072051c1ca85e31ae234fc02f82f7025a028415e88871192234400988a3114230e407c8207181500e602280330e6a088c09283b1077a0504196825d019e36bc6ed8d571b9e361c37b80391a7e4c5c46b90b907420fd40b440398072088c39a81251b9e17942f185e9016e4704527823b07ea00bc1d0805900c22404691908b112e04e4292807b007e371a067c141008a00cc160822702c208c41118735024a35741968d35019e04b417b82d515021e843d1919b1ace356c2e7823d90be1e0a0b0c2c1065a0ef41118735068617942f185e90c4218640f68231047a08cc9c78b4d16ba0a7c17b85ed003e35346a184cf043a22b41a2827102c2298a11ecd4b05ee08cc5a6423184664702113c2c1028209740228033065a0ef41d883951b1e35446c281ed044e470452782d507ea362c1d08821116d089e0f682c102d20fd401c8d8f1b0a34e41d08c0b114224020b4c233222105061de83b1008a00cc1118735024a0e54330865f0c46189420e8a4f02d20f740a082c1044e36246a88d851a7212ec01c81ed07ee14b460542278582197c330841d0462089c0678d5505aa0fdc1e38c20846335046f280cd25220122113c1ed044e34f41fb83c71709089e17a84bb03da00e41608c0b114223dc5a741419b5e376c6ab8dcf1b8a34fc0a08d8682d31cd411185e70bca1c1c19486c7047a44420a0c169078e012485d8378824b179c2f286fb0dc61b1a067cd5d0f36357a066cdc51ab228846a040bf83da1132051c2bd058235c2032c5e70bca45ca022c0bf05020d0c0608125017e01941798141008a) (ReplayFast.packedGroup 6 0x39412fc18102f62c7212ac14704e206740bb88051022034405180d3086e027c406880f0cb221b409280c104aa18dc47f9089049e097c151873706b60ba496a875a84e3005c87d426584624484586820f155508c652c820f040a2bba0a3c8051022034405180d3013e203433387f70cbe1964118837f10ae215442c90a5028e092212fcfa31e721f6c372825e84ab0a0412a83fd20121f6c91c86e51eba097e173920d187109567fc87db2472398c5eb8c3884932fd4115c2051589051e1bf886d0c761a4c0a3926d02ee10dc0e991bb21121754124824f045636c47f88dad1fee3d5412a840705020c14489825f25023a5a12fc28101820ac44ac936a84ab19dc48e8915117e194c4d981ef1052155467a424fa47249a2124c1b5048b4c541ee42318462201406880a301a610dc04f85290fba37746ec843703a619dc33387f70cb238344368859104e42944d989bd12ee384467d8bf5030217d410281250aa62b148dd8cf48463027c659422b99660dbc664422781ea3b3a069c09f1022336c068865903ce204458a8f2904062f9a068c0d301a2196443d8e0d15d503465bf88111726028c2188805044e1f740e08bb316fa0342113d31b01a7027c5d040bf82fe2e7a051c0bf01a6201404f80a319f9079e43d8e0c83931b8436f88b481a70724069887b09264c6c8cc41c983ce072404f880504062fda0f3cf290cce44841f941c9900a2cd2069c0d310ae027c40286590392383459041c98cb21fdc402876710ae034c7068f2915e6081434b837f2132297c2db85db0baa2ccc5938b2b00fe2cba069c09f100a20440698cdd1e52080c5f440d390ae0dfc069419f8d52197c32c89b1116a00840b584f122bd034e42b81c1033a034c217817b013e201407283e5272504f6107820314f903963ee85291e25028e43d9352813f028c04f80d3900a32fa04fc6670392027c06988592149027e0f3881101ca028c09e809f10b2034e9a981c8813f204425c80a3013e370c06981c90cb2067c33b820704262f4c5e38a7503a648b48dd8bd9141e223a069c1e70392039440880a3013e034c0cfc0a316fd034e31f8811033e034c3338659040e084c706869310b2401c8528a750eda17545ec41e7839219649c541c981ca22220cfc45b08c2329209ecbd1252e2f4a072c6672242028c5bf80a300df081c5ed4031806201ba068c5eb033a3c4c0c080a48147028c33391210cb2034444440a39022028c072813d040e10f433b865917ce074c108821315e229ec706863f237621b442c869317fa370c2ea8a0f180104f64088b93027a216432c8e0d1692062e1058aea827b0394051843d0cb2370c5a481d5041608345758a711c1a18fc8dd886d0d262eac2ea8673141e2eba072c66701ca4484408813d169211745c9413d840e199c0729121027a084457841698c6e11420b0c7050a21051e31d8450827b0fa407241258cee074c5dd90c081cb115c051843d10222034333838d01ca04944418889214a2f8209cc7c119a50496072812510222f9a092c4570972199c0fd81b107e503964089366814702fc0518207100a3012069c86110ae402a067c23705be0b843ab80e4814702fc40888050cce028c06781fb0362084458b40cf900a204432c88590422383458b40a3817e2044406866722420e3440280a30cb2033c1b7812510b207ec0d880d2824b3834069c2111621033e3339121100a196410880cf162203460d88e0d10b207ea067c80f100a20443fb865908b2106c7f8891910b2218425588eb1fee0f240678e0d1609033e18683031d964c947ca40cd922a24c205fc8051769028e21289a2813f110c2158b7880cb17342a3910320f901160e98a0e807f1d0c5ac40398baa467a003c09f007e011401980bf000e033c2f385e307861b9406840078072001c0328de70f223792032c0bf072a00fc0a380a300ca221c467819f000e011401980cd05d60bec17e8d631bae35240f684bb211a0fd422640cd807e028c04f80bf0072001c311865f10d604e409280cd078a1aa41ca814700ca221c467819f0bce178c2f4813d07860e4c1fa801310fe20640698160827b179c2f180d0819b178c12a825116ce31a41f7801315fa318c0be80cc827300e400386210c461c34092c0bf008a00cc39782230bca179c363809f01460fac43f88190eaa002a067c5e70bd2102c1e88392807302fc36e809f0bce178c06880450066179c05f80390e02027c1ca803f028e028c0328887119e067c464909d000e197c2f185e90c460f0c1f0827d00260e4c1fa840b10d621fc40c80cf01a6375c69187971b0d034e25d844e819f37142fb8d58819b355c25d8d58817f0e5401f81470146019444388d11142001c022803304460d0c06082e902d202fc06086550cba178c3c5879f1ac6375c6f981ed027a2d64069858f027214c469440bf8686030417481470bc6374c6af8dfd03da302c6a387951be202fc29881251a4e154409c80d2817f178c5ae865d0bce17942f486550b1e37ac0678b590db61b7c3ec84e310322d5c22a853306a60d2c02b8a6302062d3204fc03f0146001c1a180c1013e0ba49c780cc813f0e5401f814701460194022803303161324003809f0f26358a04fc395007e051c0518065110e233c0cf8007013e0fd405f87931bad027e1ca80450066001c051803f028e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cb40b5876b19264e04223424fa57619e4950903b072a169c127897f20764aec1ca824f0eca17541b092a10cf2169c1d58c4482d7069c95d92a10eca17542db837f10da17dc5968cd1230e339c0b5876b192641dc223cc0104062eba0b5c7650baa4a8495d837f10da16dc0d385f7165a33448c38ce71a1219cc3f487f9072a212c4e28709088e05ac62245f78ff21da42d68ccf1a022ca43f485050c6a17b688b8649223116b63b487f90ce61d0c2a1905f129626cc95641a78eca17541bf886d26364aec81d92a11a0a34746868d130b5a2cd431a83e519aa1fa40d345e588ee25d22d6d03b2636347495d8d0d0eca175468992a11a0a0e542e78c2906fe21b42d68c0526760f9c66a45d98bb2345c3b68ca28bb31dac8f343ab875623548d643ab977a46b20d3c1a70c9505ae1b4903b2576093c33c92a10b4e1d9431b85e3231e25fc06d8bbd02b2499c0cc827f004205ac1f2896e849f1d942ea86790c6e4a842f190c31efe093c903921d0d761ecc1d545cf8d62454c19845ad899e022a2d3c637248e4b54198425984b2176c2d3425984b210c440c83f5072a4c1c0f281c10b5a41740ce88a70c6e19e41bf8cd706de133c26988b3117a04047f882ed1efe25ac2369253248e46b48d48c148b5b09641fa8395038216b496d800f233116b612c843119ae0e540e0836f1e0246640e18c371c5d09662d685cf19da144c1ca930703ca07042809077103e20ac245890f15be041c0aa81530c3e176433c8f3105da04048a691551efe096413f45d98a0207041ca91988b9f0e540e087650f7e33b22d6c3950382341c84492a10cb622048cc45a7872a07043b2919886fb18fc1be457f80da188433485a717b9159690385771341158e1c7838b25e61ee49bb425f9892307205fc25f017e2b8a29dc08d02c5042e08585470a75120624090cc8abb196c210455b8ab6157415d82bd1d4915767498fc68ab73d9c7a882c11ce1155e2988fc7054e3e8a1d3cedd074e3d4227cc5e312d620ea278cb6109f20abc27844f989f23d7a2aac3eb122114ee00a801f01d514d671582af1c4514ce77d82a71de914c615782bb07463bca296c61b0c3a1c32295c80b084114967c78e8d056a3f02288c2ab05823e72281c5031f4a0b04743450385560aa475344f996c20aa47a544f19f360a9c7df44e989ba137c2d681e4898b469426284e905520b0c7a044e99e9e0adc79a44c5a34a469c1648ec487070e0c8cc44bb87021f1223cc0b108f112de05882a0895b19b450844938d0a49ea15cc2b9092612b41558c46895b124c7cf82c11d05124e16182c5055a39ea240c025003203aa23cc04301d511ce2f1937088df044c4a2445d8b86138c2b1445580862e0476f437998860de2229c29b264202ec0fc437986f2114c165935c88a739841598e76889f113c62a847118a5113e23a847b1949113600c8173130910d6012801901c5105e3768718875709c498683aa882717fc492440b8b9a1a5a203c1db083d0fee437833a87f30dfc0d043f78cce196c30343db93361e9a168c41905a2107a1e9c80b07971a0c96243c7a14a196c70643bd81ea438a1d0c87f0d2d0cee48b8437266901461f8863f07d2014425b8e4323760254256930707de4c9c63c8c83191a31ac64f8c5d19262dcc1a487fb20a219cc1b786850a86074c4d98dad12ed0a2e0e98bb880a301441f88bcf16e6081c641405185160fa404a863f143e06c4852930507e2073432d86610cce42247068693029e3f4c0808051067621fc78f827f0dfa49f48d682e918210cee852865b1c1a21b41f783e92376390c1d0833b19420fc41f48c7908be11c463143a198e632446328b6d0b22315a19dce43214a196c8448e0d10da4c1c1f483bc851718fc19d90a5260a196c145433b86ca30441b483e9237618fc19d8c79074219f44928e43191a4224349886d0baa0ef66508c6b190e447c64943a186d20d943b083a1200a1d1c3a28c8e8743109c21a8c848737171c3a180d286fb06c40e6437b815642921bccc431e9e3e441588e8e86930d2421d842517250d265bf842919550d169b38be108b22f9a0efc29f017a0a740ef866886772f24489833b08da11e45f2433b88e62f7a19ac62322e90cc690e9053001d0c163a1887510490bf619780610b4a054c179c0b7024103fe03c80ff23a90bc615882b51ae10a2e0aa869284ab19f491841478d061622069c64f0ca219342b240d18baa48ea051c9b10339027e04f814705160bc404f8f2904aa051c06880a301a62034402865902d20bcc5e5820316610bce32c81690fba10dc598817b1e250bc604f85eb00250bbe406880f0ef2247a12ac2ef028e199c12a42ef828e03442818b0885db18dc4d842dd8442088c19d42dba28e0054486428ba6360672142c015221509961078a7483cf083c53d419f81be16320a3c65903ce027e068809f0cce051c0cf8b0704062f5412ad1212611067e0a3880501a2028c0698437013e2034333865905b60a2c12a82650f7614a48448285243a0dfc3b286372576014c27e88550baa067a16dc14701a2028c0698437013e203440288110cb249b41424255828e201406880a301a610dc04f880d0cb20a2c12a828510b20b561bf819c85170f141f94255828e034405180d3086e027c40688050cce19641328285033a09541bf428582d2) (ReplayFast.packedGroup 6 0x21d45df86c9024a26cc4de863112ee384456585f520d6154c5664031888e0fa425c882100de0d2410384471c8646ec04b86710bd600c45f38bcb180a1f8c1a2828b17c100c625c882100de0d2410384471c8646ec04b85eb0fba18fc0d88643114e00c4436878b0992435c706865b03f205547dc8fc706de06b2018c06f088e1ffc25c88210692081c72191bb012e06041098671006209040e99307088e46ec721882100de0d2433885e1075e333c6688a0f19a90ebe22387ff00de1794410863f0362190c453834906de0d947dc424199d628b46628c790bca090204bc6710bc232ac5ed8cbf0e9632e40e99307141e32ea037c447183e1d5c2238c1f104219c42f581272376390c3ee806f030210ec10387e3179630145fe83050e8626cc4de89b9137625547088907133e17cc9d085f50c122fec27080970bba14e4946870f180216ec2a187ab1c9616641d7834f00b647c2037c447183e208403747e390ea30123c5c87519d51d5e10983028ea331e4672867b20d64a8c3498ce319ce16dc28280f50fc517961a58050887f10a42218cea8607081c53d40458eae1d42018c4470362114c3c5803115722a3456b85e5153500c622381b10f1610fc8dd93070ec2011401887470e8a3432018c63f200a409c6e98f9f10be2174811803100a20c0c7c140458ce217840058c31188a011461f482187de111a21fc43f0886002a406c683100a39e4420883f0e9a1f4c924478b901a33142308c788c0f0d2c1a98a9a888f084441082110c0e2c54223878b1606116c21487f3095206f4109912112d2443c9a681ff14ba19840879089165a2c9485485bd0c5a1a3c801478b90424e04407460784222084280844789720fcc108882104221e2c58a8607088e2cd443b867d0ce2084c20990990d2e29743b38b250b6e17542ed8823165a2ca44ab895109c6240a411c8770cfa4c1c84487c308262cb459292cf1651111e581834b161e116421481d30ce2178443a844715f2084c52e9307165a1db45078b2920d61f0c2ed8b250b7a400c42f83651fbd181e108878b162a12ac3038ffd1669181e21481d30ce2178443a880f260e181c5968a0f16511e2e108878b1043081c57844318b7a10c23c5c78b166a21d44108b030696203c25193070e0214345968b2901de1d0c60d4821a0ee203e1098a5c8f17128c40881db26ca0cd44e7878a901b116c22c8c6a8fe312ac3dc88b303ca11ba3dcc4ab144a046c31581fe8ef3187430f88d88e83140c7e4473fa15a1d3c4d444238946076c21146b58d6a1ee226bc77b03ca1de21e7d0b30da90eb625585b486e3196c0fc42418f8211842659237126224cc3a187410e7e242c4829075075a0ebc2f993a10bea0dc402083cf0482135a3dcc6bb0f011ea62ed90648d9f18fc2548a932242443c98290890cc242a448446a58d4a004c67d87a919321ee43678d1b10e611a45ad91bb260e342c688864919d214049ac8cd30f7f03bc3f491588c93150c2dd86750ed61a1c0e9917110021922367c1b10c7e33ec496892b19d21b3c68c87bf16b51f6e3b687cb81ea4df23dfc7fb0cee074c8dd93071a161b6468847b999f6081c60147a98d4a004c67d87a918064de467487b91a3621cc22f8b5b036246ec9c09307021a342c6698d1103f2447c32d90891a051ee60098cfb0d4a1ea460187ff16b51ea61038cfa8f4f2b549c08c028f17128443b90690fa6238a3c2c09506be06c4086837d03f205741f781d721991c8e08380728e33169462f46d98b76206c3b686d8866b076c405867d10ee128c4c3833520d2187431187f1171e432a38bc67d0e1721dc34b46dfa13a0862352c6a50dbd1c06496861f11fd1bf62dd81a88ddb12842ea877b2452189c8a246df802633ea36ec7a7133626744aa870920b2166a36ccc2313651b3e67d88751a311a961088b308807141420146a3895206f43f985d72242443c0ff86610cce42a4720868f0c591a763208663812e020232ac177151d194e7fa90d48c8f191c0f74651897e45c2327c6630cca4642326c34d0ed611ec7fa87a68c97174434c4495892a046c8d54649938a27244b9895b24ed18be35c86bf0f0118a633186650839183606592888c0f043450145ffa5e24a6441645f781564c122f2c1d30cee111a201c34d0f51033622c842506de132c06684028b6b22cc08981fe890f1afc01744479dfa452c9a8443181ee4b1a1b3c367138510162da81e4879b038496f43c181ae38f21d5c62918190cd60ed84a3221a0cd483443618cb64aa212cc67d26e5093e12782591ec20b34735425985920b2c74f424f9d623dcc163901e834f0ba416f92d524b105ae0b584e4834b430c1e0416b82d60f9498d92a1034e0fc459b8259180e080c5db41798ff21fa40d5847d0e1627144e3870911d6208c1e6882882d70fc40d387f90eca16dc1bf886d25764a840b5824f0b5a3404594850506c23394218817917fa4e048d98c8d01de11d487141798a0a1da40d2847703aa2a2c2f28179191a2714077848f14361014140824c86c3093c95d837f10da1d942db81a70b5a05ac2808bfd1652080c5d5424f82d6069c95d8679254240ec1ca85a70eca17541bf886d263634243a183610756339c2438501049e30043c18c9308fe40ca1d5c7f908621fac4d987ad109e45c423b8c93270230021b0c7650baa)) (q (ReplayFast.packedGroup 6 0xd9c1bf8765040e084410986790c86289c5148ccf155e329c5878be1260e4a8421d808b0c2206c46688fcb198e2114017810726b21c3c43b83ad10be169c66a8c6b0e86181e3b6902286cf0dfc4368207042618dc32192bb01062abc53d8aa7085206c421d80cd12562b642c88367157248d454d40cd8c86084c041820714f606c44ec8aaf13ba0dfc43684b915ae21fc60f83ad1572181c066478b89560bba208c41111a51dd6596911f16491dc66728ce719c6447c676475788b220ec676470f999e33446668cd70e1e33122d4c1db0b5105d608681751179176633c86370c8629ec5f09285211230044958bfb075e176238cc81109421072321c0310c861c6410982070f4d1c6e0e4871a832f065c27b47198cf2190c38c81bd094a4e0410980831c9222cc66389d913ba044a307cacd15722b445698ad90cea074c40085bb0a861da44e589c5139225cc4ad860f0b2d1c6610882070ead1c3e72c89ca8c8700c435286790c6e1a5434982070422190c25c8757037a21fc3f99121221e12a484381d903fe1c3c38c475787d22bc2387c4a9037a422488790a903fd190e01886a50cfa18dc1f48211040e020c34a892b16062bc447f87390a0221b459b8b29165a192458a41b5836a12942da45e58ee21f2a21fc543087d17661038c068b5f137426f84048b3b06c4321453b8aea409a177c2ef0ee9110e21d8443197d132e1bf8ad4860b1d0c4a687090abe4a1c18240cd83a61fec06641fd821a12ac1af81fd0cb622f2243c6790bc642249429314887f16e48774429832613da054c4190152107a1d5c49f02360eac2d743af88ca447a19dc77116a246e2087c1b1108a076c405810f265e19a4243854e839716bc0f241758442088c19c407fa1b21d72018c07f0062084404bc87310da2cdc7138c3a81070844407407f8396020c19d882300fe10ec109809715362ae430387c8812f0cec0ba863f010601fc1ca8207039646ec04b8bcf17ce1f8c5fe86490cfa30042ea8692812f05d403f81cb01060cec41180970876060401884b9260e0ebc33e90892376208c2f284cb126224cc3d69075085242ac6719171190d10a6672917119190ebe3c1887f0bb240a219dc175010601fc10981cb0bd60cec3c28ab90b220fa45574175810601fc0c08395040e084c10881cb006217ac52e819d15e22c5498381d31002117c2c88b2d012e2c3c59a93810cfa2c0c844878304821dc45928b290b7a176c792408380fe10ec103821303960ebc0418a7b153614041b38aae810701fc0e58083075e1c3c04b863f087606041ca8207237610a40ba87e288534d640778501260e46ec38784290cfa422421f853b19a20d9c649453b8ed225448ac87e9199910fe6468367199d10a664f836710590ebe04193790677081c1098a7b237618fc03f843b072a072c01886710f1630140bac67d21121a4c2ea8820810701fc10382130422072c424806f107e2cd203fc207042608440e585eb00fe2a9c5ed8b0923761e149838cb918ba32ec23480831956074c4008240810732e428093590f7e329a03fc08307de05d433e8207042608440e5803114ba2bc458a9307211210a4400845f165a2c944ba87690b7a14144e4807f12b62ca42ce85db11fe03bc30f884503f2075c19d878320310cee4f589e706be14ea0bac2070426072c0188671087e0ebc3ab833b075e00c425c887f1c1a196c0ba90a486770ebc21f82070426072c018867106761d5e53d875718090cee1d78213039600c425c887f1c1a196c33d8b3b024a2b3456b8aaf06762ae21d7c43f040e084c10881cb006219c452e8af1260e2152041c207042608440e5808307de01be405867d14ba2bc442493070a0242240ed8b03165a2c3c0378b250ed6447c4e185bd0a0a2ca44e488ff12b64a746274083840e084c42b80830f562b5a041c4431096081c10981cb006219c425c887f01061d5c53d4083a1ae16dc706867b0cb2110c10981cb0ce214049ac80ef075e26cc9a0874301062b321d7c7f90f5a44941d7879d274e3342387c457063a1c3a42bc207042608440e580310ce229745788b35260e110c42acb2d166a12e40fa887f0f862ca2425c207042608440e580310ce221249bc8a7b180a110c3c5484994ba41dc578483f83961fe44b8809708d22c0a41dc46508be3312416cc050a023352412c7ad21b5208e234845f18f120865ed8bfd17f630040c0876912a11f8e5ed8c050e1e025a0bac3e3095d020e0ba935903b6041c84780828f5705d46028a4d26b2041c041410383ca040a041c1b1108a4c1c0f280828f17206425c887f0eae383408681b106e11d5e40c91bb17fa12e443f81f5274e30020e5c031097208441098207166e2b6460383ef0bd633040c08785039632823a5c1911365072e9838d152376343c3b689510396341a0c8c6852275020e041802f03220df2387c46908d62f3a364c1d103a62f9a087c10f26b10d9e234887306960d9a304c7951cfd17ce34188c680cb19ec03245998b821da454283da86cf0d9c26544478b9a433a1d7d20514622a521a2c76d26f90d0608d92ec8517076c24f906c848346e424989c4835b176c9534125894a212204bc871088619c43e0834122fd01be234846515f900c60378821088e390c2f587dd04260d2433885e100622a9c56b8ab9212606043fd81d31bba) (ReplayFast.packedGroup 6 0x19c46418cdb1966074c8b883dd0302271467c8375260e4a8c0f78ac5018a33d2247c36106b218fc33e86930362487c0188cc71906336c0e99171138a0dd41ee8cf9260e09549518ac519ea498c33a865487bb45c44e4895b0062192467a91bb0bae2b142f28cf286c318fc33e86930b6e389c90f803110160c740ed93590a0203bc4468359190633243b589c31bae2724334925b12b615042cd8cf886b3487c2a5434594a6148a0d3c0f509f504e609c8af900620fc461c4139834e04e2113c7fb0a9906d625281b11526331c0da41a7868a089c1b0859d00260116724811b03ca123c4598a9307ce06f41ac86371e620bb42da914d214625ac7bf82df034e0ba419380450fde0f721b0c03117ea12941b085228737171c1cd8646844f089c1a2459d87ce2bc21a2c3450ac60fc405c4563806249fc244c52910fe4a92227c59119910cce33b8332868b0d141f8803126f22fd21a2c28f0a46193c24489af08322bc440f8562827304e41138345089e0f9c2a7c0311965113e1f3803119fa152c0188c8319b611d4227927f19f5113e8bf8bbf0c1620944d9436195264aa21a2c2270a462bc4440865b03ae2cdc59a8677162a2c0c8b889c50e120ccc3dd82ed0025089e11383e70a0200c45fa42278a022bc209cc22706c2153c1a2844f19aa329c31f8677198a31ac8b889c513921c244ad8333103604e4667816b20d64a8c5578ccd0bca3342227c3450b3a32fc22786770ff244a44e289c90e12256c414863f18ba1d0c65c91bb20d64a8c5538cb70bca32ea2cec63f0b2233ac2c8801302d62ae463c834d0ed6270c4e4895b133e4cfc3a8434599ae330468e863f002619dc0b58ad919da32840e987fb08da106c5dc891b123a24543dd895b117e26cc007881b02ee343c0f7906b254604ac68383451a29153e11380b981722c3a1b0c0310a9e0d845ef8be517f216445ea4361895e0d84852454f80622c4c5838b0d0b222c8a113c54f0b3e48846038c0517c22f3c33b87f90fd211ec42689c50e120ccc5e5816b044e30145f08bcf14f62ff43f4859c844f18fc9518bcf14f6048c60087830ed6089a2cfc54f15e2122c0ed882b121e207c168859f0b4705ac8cc459f8376187c17992a3166e2cd45948a5d16062c3c88e859d8e86171c062864c8a9f00c45fa85230062152c9558cfd063a115c01886770ff2153c4e287091052159e3a18cf48a9f1fe4894884f0ed6318a2a5c03119fd148e0188b1e89f74cf45f5449781d219fc86f4429802e10a2243c7f925e1110e33886751a1501966208064887f1194291443ba1ca13ec1be44298a9644ba1b8c3711c19019e2f186b30d7e1aec3fa862d00da019c96b43ab8b9a151c1d542078b76081a211c04f092d07d633981f483fb19740fe44138d9e168a1ffc81108450f2643b8412875b00d4350436782962e02182c6710c650c0e0098b9e860318ec2144245809e4322109c6730acd084696c90fc840f21d499941f590e207d20fec6570b3d06e60538300819b19e431b82e905c202c4957408b8cf218dc2f1800f02d213dc3f787b503720912041c5770edd01be85b8a9680a31d0c551403180621a94028837f10da1d9410886370c8601bc04580cd125618040418b0f16522cdc95085d50eae1dd2066c08b00a21d9410382110cf218dc18180cd0362304c0ca81cd0fae498490340cd8422081c1bf805100de022c18184b910fe1d942db863701062cd44f389eb162a2ca42ea867720a21fec0e98b2d1366308c3b681fd1605022e02892bb07de020a037c2070422084c321808b25760c1403780cc860b022c95d805106fe081c10886790bc612e443f85a906070fbc578408b80a20dfc10382130972020c53d8601183e21fa028c37f10da081c10882130cf218dc3218367075a014449580cd00de1d5c181808b0e722a9c2c88ad881170dfc436863700a224ac1d68643042608441038367019a01bc3ab860f2542022c65c8cbb1982447c65b408b84220dfc43683ad0c6e014449586430426081c1b380cd00de02e425c860f0b3a063c0bb81b1108a4a843ab830303a619e4663909f06921d941b7859114a2341c6878d150116184433a84af25d6030400681ef054a22e4485891512aa0f2420d83ff226210fc40186f90c710c0e1bf886d15724c1c950877081732c545848591166d01be31b892b06fe21b43b286790bc6202c4a381db0cd201bc18e937903624d6466380b924b6153c35986bb0fea18b42bf80671f96043a037c06f166d03361bf886d040e084c2ec8bfc80a30d9c3b285b706fe084c32184b910fe110c1828303111210ec0e98051197e2a9c65c867720a21fec3ff89b3260e32ec9af8c2280a3084c1b384b906fe21fc22183050606190c1d68889087619e40d88cc70f5e18dc066836f254216743ff88450b9e063c453802f0202041c42f885d00a23b2c7fb8487061a3e0221dc7af06fe19e46758ab9145e33943a1930725421ffc0458ce70b4e31e442f860686070c1422183670eca081c109867906061b246028be717fa4a842ea86770e8641443fd85a7180237443a54305888612e41bf887f06ce1d942db82070422084c33c85e30c8616a41818c0515e228245058bfd2542175433b8bfb1802150c1828957226210fc3b3876d01de2f3c97e862b0c4e1fb47de8cc7209e1c640448290875b))) (q (q (ReplayFast.packedGroup 6 0x21fc0b58181038205ec43f816b054a01bc3b2810f04e2440415082a500de068a150c1c1054a09c48809253051a17ec8d6896106ba02f2142c16b054a01bc33c8491037a1404459831902320bb43b080e924a60a844b040e5833a05ec01880e483b33b8478782cb1cad068e90e857502f106063b080e902f3134c8d641198eca05ac152806f0c6e4a8c087828504e2440492982a1051a258208bc6370c0619e479886eb00de076c245882b103e243c08c8419083a0bb40dd8aed12fa452401781c9135a09fa087c637240e15d47708f0f09ee0afc16582b31df6395c8418ef48117080c5fa4067866601140878a5300ce0d64045811700260a940b580e90ec208145548aa30e8a032c7504117811646ec1028aa68117004c04582a502d603a43b08205022e2b3c06587471d41045e33b874502f20f9c557408ba376154c31f867b0d2616dc95191bb0ff24bc44d98205266e2b42033ca5300ce022a05cc7450fba4092033c0130cf20dfc152806f02d6019c07487610172060453e8bff0e8e045a0c0c74514f6045e0618ea081730a940d89221198e46b44b084d1022d019e05c8cbf017218fc95187650b6e05ac033818114e9019e3fc92f1136618fc95187650b6e05ac0d8916100ce2a9205cc0b9180a48841f383dc817305ac3b285b70c7e4a8c05c8a7b03031fe42ff8769180102e63fc92f1136618fc95187650b6e05ac0d8922107ce45840338aad0b222ada033c7650b6e1fe497889b3036245843d783e724421eb43a283010c7e4a8c0b582a5018617fc3b5837b0bee319c0ec81d7228e019c08992cd1d41022e009816b054a022c3b080b9054a03a40378343235902e60b5808b054a1d8452d80e915e20a9403780b912c23a242488501037a39140ff408b82d6297415286370c0619e4798816b01860d4483592a315e20a1492980b90922140444088170cca076424b85fb011502e637580b902d618dc33c848b023220ac30b8e88821f0ccc022810f034619f4018848109121a94291863f08a642246598cf319ea1a4c0c087470b862f0c2ea854319f1122633e803109124a148448cf519e633e43a386750196170c2a1898b0a2912260da82a501d218dc33e8031124a081456087471d4220d496a912306623a8c12a876915851206018845323762c7a229c0310455068e15280310a46114c8dd8cb319fa33d493f80cb0a521f7467d8ea50902068a229c031091249fc29487dd08a5122643f93a90a4511563a2874719ed043e0188bf5008a0ccc2918455021e18fc24486a50cfa1a4c15280310b4617742ea8785087613ec3c190130a9e060478884810b3e032c67a45a38d4a19f470682a5006203a40da8cb3158a33d491183510e8e3a24750836b131220d4938937924da114c732839f1d2d167e27d87831d45153e65784e3195906d601881b488ab043c152803123762fd40d8854f086a1154866837c8a9f46ec31f92a300622b1406182a519f21da41a88ea31d1203cc3c183212609122608780310911114e152803101d23a940dac0c301962b02087c63f054a00c42f1867900de49fc2a791bb18524a149508bf5036206d44228cc709f61e0c07590d1031e043c229859d9eca3a8c1588fa08a9f00c42a78bf5054a03a431f927f00de19e40da836b235a468c96a90bc8a9f18fc93f82a500624a8c5fa8ac506a206d41b584fb0f063f120dad3790369152e86c875e84271d2410943338a960fc459b40d381a64312022c04504060cca126c28f09320932199c0450666294c2a783e90a45153e291863f0a9619f40188693040a332456291bb0bba175467a8cf9267633ca199c04506660fc42a74553840a2b5a2a7c33306b30814009816b14b90cce2a780310a9621fc67e87f90cee0744344803106fe14a43ee86a5066638240c0917f136626f44bb8631117e384467981ef0bea419c1ac454d86fe1a921acc55319e904e63b486fc808b011452980311966011409c803117ea16ac1ac80310b5614042cd8cff0a9a336a1acc1c1033a19f40bd80310d4a166c983908927021e0c2a584fb19f20d64679459b80620d122a6c031260e4e0495d8cf91906192467a44fb8ed61da4640435992a216f479285db19e9011609c804506b109963b5876918b1079e0b58264808b004c022816b03cd0a160b58679001e0bb413882850c8a1c844594045808a083c009816b154d0116022817b0382083c2a684910a02347427d819d15ae33ac98393811a261e0c64f87690d9915360e0919909f705ac56b448f9562164455d43dd99aa16446754045808a083c1ee84fb09222a4c8448ad887bb41ac009867902d648c456683dd15a101161078045151a0dd60b58012808b19dc0e083750922140454988b3091e004c0b5804505da2ae454d87bb0ca2209a247c48f00250dd627d87f9002619e40b5876515962abc2db859115720dd40ed882b15a217343f385a5159a169c54d87430ed6408a27dc1c10b462b62247c16b15b1113e2de83758c6a1fa41ba433b88ea0cea1eec5bb0b590dd63b485050bd90d6609c8031038249fc352819d0a521f740be8f12868b083c5624139827200c41a2921f06b22fd490f8819001600c49a58cdb19fe32cc2c8836187d233220dad21f006228e466d8a3719fe32cc0da844e86b3487c0188bf5243e18fc33e80310d260d841ac848f0d4a) (ReplayFast.packedGroup 6 0xc9c2b1458f8cf2169a226c0250899100e2e48402884b109444141698cf205a2089c11b03ca044a239c81522d10a76582834d14bd02ee34190a1248a0a7414d91f90176163c355801708e613fa3abc0f525911d561af895c88e32d2c0188bf8850711c43f488010ed60a0a3a8cb930a022d221ffc22504460ffc51546d983a61fec33b86d88e9719cc50746cd84062972290c03115de1b345f885210d911d1e550820f160d1cfe3678bf48e732d24538820d174119b6271866d0e710dee255837b0ef21a521dbc7fb03a625da0c4c86f031108c60188230875f21cc1d74283876e0a0a04bc097163d1ce628289908e43177c34b471999fe21bc67e470f976a00c467e465197c61942382c20b16910d161a28b1e8dfb2e84367c203163d184e3098ac6849309245d046cd97e600c45a346c997da00c45a046bb957e00c453646a1a51a33e2104ca7104122d2219dc80106751a7e355896c897f12fc97a4689962611c458646518ca2474c6654687959211de23b8a788ca32e0c32846718b822e7232ed1c10a1919561078b1288df22cc2374197832e177a0b2c5db02c919468ed8bde8c9f05dc069464da376062a307c0310c1e29c2325c76d0a0d0a162358284800b172403b800506d638b2323c9530abd06263a181888b6304442ea85b08c8700c425c9089007d0fb62e3874707d918e631e853688ef11dc5594635841e2e82319cbf504062e82316c46b167918ae1028bf48c2f2b143038ba08c272e8c1028bf68c23083c591460f841a2d222d9c03114e2085457545b18b6216ca303c20f163d16c62d8861b129d173e8fe8c82848f274c1234027804e173a2a7c54f0c0d0ac676182b11d7917fe2ff8e0a82f307cc0bc453d8e0a14f2305c14b2661181e80a8e350a3a40322ffce250562386a2fdce751d3e382c2738e9a8bef0aac74e41cb89ba137c0e545ed8e5e17b492245f59ae236a415e8d328bdb202c0ef4007800e36a22ecc2ab1d85173e01581e085e300cc1788d328b6b3d8474f82b11f3916b67ae8f9905623a622d5c7550e7d16a63d8923880231c1c19480108b47005490042d381620b4c85a459f900a1ef22cdc6fb0b4a42022cbca990062299216dc15b0646169416d406380c626aa2c8c2a501c515be32d8a86825704ac72a812f1c15135e37d9080880b1b0426f84d7080901a69bf80688ac701ac17945539eca0acc7d0454f8a9e403c28f8e328a9f146428d8e368a7714ec80f454b9c3638e41598e248a2b145480b412b825604dc707453b9ec20acc7ce45239d7a0acc76145159f360acc7af44fb9fe63d7c1ce8f0a89ef0cbc57a44d185a63d32248c1c50401122e311865f10c5001e0038d32891342fc34f41498292405a240c2f92391101626e840488cb016c09980fa830f061c464822c88c30284024805f1895114e2d2913c883b043425591aa87bb4b9c5d2439b87362e2c5cb846517090e6e5c68ba508e22e1a1bdc65b0cb212ac4b1435986f60d645b4845916cd0dee5c68b6b08da2e1a1b8c37108b611a45cb437196d2117c5bb435988b611845c243338b8e170c53643258c7a192a176c2ed0ed21dac5b7431983620dc2078c31923c603c407b8ac2863329e45f880f517990c063b48bae85db2ddc3b68bb085430ac4753418d831a2e3423b8ba484130824575428588be29da0c4c67325e900fe01f8b3f14c2085456e403f831229ac1058a54801700fc0058747175900fe3a2803e849f0c9487b4213a43a15d43b241e78d5a1aec3ae41d9806219d433b8cf6834700c467a8cf30a4233e20c0d11f19f105e655e8bee822f140466440678a861da42dd806681a719dc3a180c50735019e343897312ae27143098596808b019c0e0804505aa034c02280671e2a05f41bf8031002632c2069c04500ce0704069404580a20114018887d19650326152906310861cdc2624045808a019c02880c902f103960cc930d24b903260e082a50cfa21f4064819d04e2045c072818125762352072c1c1033a03940ad876481cb0a940e0819d00de09c407282a512c2463475181a31d4103960e0819d0062032c07241a384f21e1c12740e5a57633d2064c87d02f6070401880c91df60d1c64183f304064e045fa40c990fa19f4093817b054a00c407286a50346488c06480cb106233d42ed874d1e16076485b826f04da3c2429c8e130a3633ca0eccd57054a3b841588ef506be077a0d1c17b0062056c0ab90891e16384c13c8f0d0a3e33ca064c2a52446076406480cb216e09bc136825b1e123c347098eeb0a3a4c0402e91be81cb0a94037920701ca3fec3b2417980ce05e40284181854a0ae48d692f910161cda0bcc87d0b35045e31b85e30cfa20c441a92d5243a0bb40b6856f0a950396007883503b10146072856300ce0144009804502d6070408b4119808643cc0714117854a26840378f69023209c48808ea705960ac408b90271f4a4874397828c82330a940378f691342481c08b8ea70aca03a208bc0c301960b2c29d8aa2821f124426a40e580ce070402880d382f60b5478a4051808a019c43f837510fe004c43f80e5021e05dc08b87650b6e083c5548aa300a219dc065821301a5045e15281c101ca21fc08781770406079c14281170231043e152806f0c6e19e4007845124a61ecc14690df02f10396087801303820394087c2a500de)) (q (ReplayFast.packedGroup 6 0x10b40dd823f04b6398c7aa82b31f2e09c6935857d04b1096e11f8a2300a206dc216821f0056006c1fe8f5d09a60e741fc8f06847f288c02881b7085a088c10f802b003608947ca8f39073a3bd426983f88377288c02881b7085a088c10f8225098a08fc7ca8f39073e06ec7d1423f8446087c11f83fd1e920a9c7ae423f843e089444541e587a606da0f1c4a30e59072e32c88da82d7202c98740e9858e3cfa073ccb3013700c45bf402d8aa2031c3a4876101d23a82014cb891726245c5db4023888a011200ec60300a200b401184db003a1af401486af02d62a5c07185a90a0500b630181e30047008c0188a008047026c0f284db0d7a1abc0738a3b149601440db802d0ec62914011887b142e30a44ef9329018e0fb475585d109c62902016c09b0d7a1abc11f40238136039c0f2801d005a00a401181cb260e4e9c4f68a0c8397039c04d89df147601440db86bd0d5e1d746138a45265209c4135925e81cf039c51c81cb00a206dc3a286bd0d5e026c3ae81e504b64c1c3bb425b984e290c02881b72652277412d80c7103a3a820e5c0510d7a1abc04d875d184e290c0db81e510f630a499489dd03960fb42e88a3e81cf039c04d86bd0d5e28e45218051047f1d7461340e794721abc04d85510d7a1d6c36087d903ca007426f84dd005201440db8a13204a08fc14f8fb305520ad47f58eb31f9e039a11fc6af0136154435e875b0d8a08fc2028c28847f01442a886af003a4ca411f827084b701440db86bd00523ad481382b505823ed48cb8fec8397136c5248a4313ba031c90d409b9402072c0f2809b0b9a178c61485af13ae21f42e341cb840a096c505409b8bc630a412d87ab0816072c274832f0646125404d8a07006227ba04dc5e31852096c3d581cb09d20c8c0f284df09ba120c2bf8031013628122bfc40b0bc630a4274825b0f56072c19783231472125600e802900a206dc43e80e305c9026e25c803108d616bc2bf820b1f9a27842e4809b13f1096e3018051036e178c20581e5003a1af401680290d6e1abc011867d10fa487c8898adf0d2e12540cd80e323f6173450f877f05ca1d7c08e825b1f0e1dd450042e585ca1d022f1ca010bc619f436b46298cfa456a205c62910da19f40f2840b148518a643685c70c0728042f1c0311471171e0f2867d0aa2007435e86c100521abc02891130ebe039c41e917d04e116be4e8803113a908fe1f5823e8a071d8c13842e58a064bbc74a4271836e1af4014825f235a09c414f42b985720b940db45a983ca136c26f93748aff27dc1a989d085cf07cc0dc425f85ce25840dbcb5f271e15fc6458c4d0b5e322c2d4857f16be00c461c931b006230e443d8c4d271e1f7412f902b040a080c0f58449086e2a0c57b8eb7182e06dc0ad90d68b5315fc5af80311872322c2d48c4d271e16be0128c1c8aff15fc5af45a99e522f022bfc03107d630e21e2c343078a11ea08ed2e9023a3dec15b8f44823b0abc1648fb4816b15fc05a806d023913d601889fc83931a043e881c909ea1bc2272ccdb00622e4a26aca3d0ed228d21ebc3d907ae1062246c48d083d123e222842d08722e32246c3d10a5511fe23f8fdb1fca1e247f3447f88fe1e643c78fe888ff1de47ee447ba07e1e543cf9046878b1e443d1904286c72dac5d2847f167d0bce15b8eba853b040c19e42958f822dfa125d1ad04961312149c67f25a909c618b83150b5d040e0888102849f1f5400942378e86171c23d834d0ed61fa43294209849e0a8a066c0cd15b107f64088291083d03364378ad680a30dd4009903b00261d9444c83f109ca0fac1f28237041203340fe8cc5085e23040284237802640ec009876511320fc427283eb041203340fe8237085e23040224237878a2c541bf886d00a2083c247420984120f945c44209802640ec009876511320fc427283eb019a2e4c57581fd1182461c5db41fd8c6e19e479886030bc63ca443d809f10ca219c3b88271118619a439881fd0ad626a42b68237231d06ee41a84d4836f123443d84d4827b06ac23e88f9138100962248050803f00a400f8017004a1e9a066c0130c6e250444c80130eca05ac09e83f107d60f9410486eb08320a3c14a85a90c5218dc301816b0cf20d8c0ed882b15fe243c40f8813037606dc4f4934305e608d465e922b019904f6009903b11320d8c45892d90f620d8c1f884e507d60f9400986eb0eca10641478293052a16a402884490c6e180c0b58679053a083c0f5813d121e143456d8a9d156207149a1876b08f625ac754429d95e62ce45888b05053a20ac3b5847b26863f422d4c6370c0619e496c8363102221ec3d78867221245343c085a90f6626a23d8ca5311320d8c45887b08f6719e40b58b8f25aa03323d8c3f109ca0fac0098203040a4e5c028844902d6297a3d7c9e50f8a26c23d5cc3d18551e9e96c923e89774b64408840509760842202c1e502221abc202479d854a03a23c2c42f19651de63c38fde891f123c5548437153d123e224848e8eeb07a40f58e5c891f123c56d47718c3a1fb422841b7a5b2076c0db81c505260b423abc5cf1e4919b60188cdb086e1c3a32ec65b11f9169e25185610cba1c9a23bc34d0ead0ede33b83b6850b0a1423b4461825a11822cdc5b90cd9121e197859a86e300c41b8425390de121a0dfc1bf04a5042e08585a28ac7) (ReplayFast.packedGroup 6 0x145628a8591056e0b2479e45919f5a0abc7b8453b9c2e0adc70f42f385e63afa158c2b10f7901fe3ce85910b0a02bc059883100fd03a62da80e9056a14ea3e2c6e50ec51efe02883750f391ab67d89023055e3dda0b4c7dd23ba1ab40b447bd9ca2393c1578e548a770abc735416b8cfa05aa14dc0bd02760a6a1f6c3ed0a7517e61548e8c853702f43a485f905351eee04d8b7a81d303a474047b78afa1e720b5c16b10811ece5ea820516f51ec624c924a887f1fa421f4755908a191404644958d5612520f1c81103c51236405848c86c711c41b144bb894212ea2a4c1090ea907263a981c888c30bdc230437980824aca110c2210a910b8e1bc82e28f5f468c16f444d8bd2113232cd293043a44dc17443bd88d20ef2174d1ad05d1157632c855c80ef33c403b8b1a8f5714d470c42ad80660ab415482b71b550ab66d482ad1ba51e6e0cd83c28e4700c4225844519691c366798031175100961ca80248d6712dc35786ab240518b63168d6d1af60b0c6b8462d8c5a0aec1648daa8c5b374c15f8da8856731840198dd3056635c22d3c205174112e60188a7088e300c4238862d16ed11c625c846708d211c22c4cfdd05923d2a2bcc3ef007d15a61f4803e8463014401fc231007d1526056806b005d140e02e82290f2d0a461488420882f123c20b8433084e2dea23fc579136d11be0c7802e882f2de40188ca887770714391802e820f176c33d8106808f011c3e141b78dd206da0d6c6d30f6d0596295841f093646da083c58b0b121ba42a48602808f0dd402340858a060142023c085008e09ac0b2408590fe1a0c844847b0d06087c2ed86930202186430d861f108a06b420b8831020e313c237921703ee02145b281bf095d041e36b861f108a087c33281f9020e0eea20bc1ad0bb61a0c349861f043e162c2c381cb0ad2199420b86b1077207e44498107078106b62f181ac88f74aec45643c588fe0f143cd847a892b1acc2a484948a7f1c341fc446f8a7e087c01783c100aa16221ddc02f07760ec444942a5894a11ba071c2a501c515fe152857e896f0a9425b435d854a0d720b5c2a502d50dce15285a6805b0a9401641b7854a0dca0cfc19f036d092e152824a835b06b40db4183830606da00ec01d036d007e00f81b680a301440db47a7854a44523c5d2d1036d02ee15280ba82330a9408c4789854a316a002c2a5000911e615284788b470a942d145ed854a17b216dc2a505b5167e2cf81b683cf0a940f3477f854a4402005c2a5001513e615284f8892f0a9424b424d849a06da03fc2a500fd0a2e14581b689b7136c0db410b854a042a1e6c3cd036d1de650a81b684870a941214777854a2a5a20bc2a5082d1dd615290b483bf0a940ef4367854a0d9a21ac2a508691136152844c8ee70a9445d40cf819e06da3b8c2a51939136626c81b68ec70a948914761854a3fea3afc2a5216d03ce15280f28ebb38c40db4759854a459a3a8c2a524a11d3e9a581b68e6f0a9439b4749854a4c3a05ec2a501790a36152828c8e834bdc0db473192fe06da396d2bf036d1bc695a81b689db13b40db46eba56206da36bc2a524851b1e15292408d8b0a9492640d581aa06da361c2a51e991b06152912c8d7b0a948e046b7854a451a358c2a523410036152800c850f0a9414346af854a4282353d06f036d1a0683881b68ca71d3c0db4235846a06da11dc23b036d0b6616c81b681c303840db42cf859e06da06cc0d9036d08ce11981b685370a9414d436b854a0daa1adc35b036d1816152876081d70a94075429f854a0a7a174c2e9036d0b8e17181b685bf0b7c0db4603854a1d721b2c365036d0d5e1ab81b6851f0a3c0db40db81b606da1e5c3cb036d178e3ac81b681bf037c0db45c78086012c71c85af83863c3a071c5a301c60a44058841e8b571a945d945a9806616a415482a71ae116a66d482af1ad915fe0ab8c5a8ad319f4421450387d6004c037c2a500dd0dbe533836f14d113d606e81008913427424444e9a02e3d7c15f8fbe803b00743534115803a0452237c01d08dd01a600e80688923007424844df803a1e2a0bac01d02e9137600e880c89b700742d543c1803a0f02177c01d05dd023600e808c838b00740e241af803a06ba266c01d10d1084600e8210894f007425344c5803a1f4a06ac01d01a9125600e8808852300741484101803a0402241c01d1289102e00e8772880b00744d443fd803a41ea1fcc01d0d8d00be00e802e85430a847d28e87058e3d121fbc75117110fb61f68f73055e3eba1f6c2c9056e3cfa0fec01d03f90f4e1548e16874f3d9c7bc82c31ea10e7e1d38f4680470e54011435d836e097c8c691ac865f2fbc0188b4285ff19fc65e860485c33d0c1638e8485430b8415782a085c33da415a8e7285bb0fdc0db41bb837609c627a8a3684b7088c10f8569234606da11fc2e1098a06da0ddc6c3043e00ac00d86b1044a288c0dd823f06fe0fe43f083a4847f06ec2698051036e1afc111821f0d621d7426241bb8376133402881b70446087c8d18271098906ee11182250832288c02881b7037608fc22289f2847f088c112841910f228cc35f86b904b61dfc50e823f0ed63e8212dc22310f208841ae922506720b742d28258847f088c112841914661afc11086b90efe28743b5900705fe3e120ddca2300a206dc111821f044a)))) (q (q (q (ReplayFast.packedGroup 6 0x15140da86e50cfe1edc43b88850cfa06d41b582d50dca1514018825b018e179c3e4848b1936001c27b840b01e234d40f68d2a818f0dac43b867d036a221437280310c4217b43148b8f05ca0e2406387630bed19fe25092d909991886018836b01e2048c2f6839d051a030c1a385968c070dcc01f45f98a6a1e8c7a34535a2ca14d415d82c11cd10b5641c8835077e383416a44fb8b52090a057c0b1015e16a44c14073829a055c0394397872e13ea2d3c5a706b6183a2d3c35b00a22b145fa80510b4d164645983928b0b147c35d4383870e0e0a273ce151e363c8c2738eec80ff040403f410f838a462a056c043015a043a17dc2fb03e613045e645559e5a3cbc3c38f2a80e33c247758f0d00e23c3a2a5c577009e1b1a292c6e50a231cbc30144d380124e12213c4270eca17743ac44cf8f060b842e7803105d912562ee85db09f9109e31b849706d61eba20ac4e50866109c5d04375896e1b0417442c58a962b12042cfc7058a3a92004c3750011004e3e687d107f10026009800909a6021417480b100a21dfc00484d3010a0ba4310805087e31cd436543eb9f860f4e80f87912045004e1ba801300a2134c00482b9047e1e743b285770eed00260048012851b0e7476082b51d8d00261e9805100121cbc43e8603051a2e52004c05107a6002426987af0eca15d43bb43e78bf2144429243b9878606ea03fc6b7090500261e9857d0b0a1a4c30c805106ea00242c8804d0dd201fa004c3d30afa16142c1800900a21f1c2aa83b907ce0dd490386930ee2187c1e183a5121e464a1f3c3d30afa161494f43b9816201441ba877e80d701ac93743a7843a41ac45642ff975226d45d7400980120ec4028800907a60bfc36b894300250bfe35887b5077220d497d875f05fd002626983a7001205a41744009874e00240b4c835076a3582004c3a70f6a08942698051047e18b405883b50f7e05a435784b70e6e00241f54169874e0ed402887b502d20e3c1ba843482d3134c11f8415074e133c1da83e7134e21f40b443eb8d5619a424a867f0fb10ea60a28a5c874f0e9c1e9821300250e9e1f583f0857f0afc93242c987523bea15fc3a705920afc7e343f189a60ba41f8805109a60ba41ba86218496013c90380128a7f18842f3853e8deb216c49a46df9c9a00a203dc05d0a3a00dc03d83470dbe22521d9c3b307d2269a237c19308dd1b365d9803119f51b1694f8b1e873333d40188baa872f0e5c78183a31ead0e5e1cc83971dc51ab604b804481cb1e7c3ca902305763dda04fc19d0162003433f804b261a4c7c04f86c50cd2039425080bc87e305bc1f8898e88eb320c66d847519fd1a1e5808b1308ea2c8a171c0b7015a0b8a32ec6e5106a0bbc2028ae68a9b237445291d68037089400d802b0f3502ae3e181a2812f197404b85f5006233fc055865d012e17d4018854d19f24c1c045454d90da1f0c2c9865d012e17d4018886d0e3219f44cb81a30a9902ae10780aa8cbb17d4018938d0e3117d65d08873176d17be83390550b9a268489a45b58cfa16b62be86968b3b16d42d6458986a20d3c562421f843e088c11f45538afa1812274cb1b0b762c62005c4550062002a161c4e90b120b0c15d8f708a6b14d4745454b8b821724678453b8896181480b4521a0d22194394840487cb1fa437a41b590ee48f2063c1b5018d0ade35683e5056e0b247a14285850a29fc34342af8a9614ec16482af1c51031e53580c717350f7e387844107bd132e0d881f9063e42921f2c5530d590f7e387844b17410e767298e5505523942127c24f073a35541d18d6e873b0e641cb8d4e865f026c3a387ba858f16742fa82c1058e35b2181c521065d0a0e5cc8b9b17460c0c2838b9c84b31cd4394823e849f36bc6b8839d1aad05ee4f1820f13e9043e030802e819b19cc2f740ab815621cc56240ab908e0334538886d0996211c1f283d30fa629740558aa702f60144222886d0bd606741278a7b15be096455c85cd23062b4455787692366043c8e58f10849f1f4c36640ab87ca0f4c34187d300a221b452e824f0cba238455c820314f60f7c4a08aaf0c3e0a0c05543e590da0f94127883c815702ac0fd43e590da1f4c5388aa70cfa29749058ab923060f9455747d3908e487c06644218cc2197c2f385e9083e108424d838e8f970c8410047c980661f2469982a91a611f2615a82ab1b511ef60098b1d00622ba23a8c2af1a5916d63a88f3b058e16d22cec59d0be91d462d682b50b691cae3958e848bf33a042fc8e9e8e571cac748426584ca2c2a395c2a91d4517de2fb8e8d0f1a3a422fbc5f705523a7c3c88ea28bef3a143c88e808b6b16b473e82af1ccd167669882bb1a5914d67df82c71e950f4e1e993848a673e6c2fb8fbe85c3167417082b5055e39ba1e9c05110fa1812153c2a70e5616d40e183d31c310a9e3a882a7038614ca153c535054e38923a8cee10386386a395c2bb055e259a2dacedd05523b6a2c8c37509a601443d785910b6a20d43028583051a1cac3a485a90486481c3a845b587d6014426987af06ea10d42c887490f7a263c2da47bd86ea014426985910f5e1e742be929f0e9320dc2c286048b6b1ebc2fe80128b23134c11f40e39016038a032c5cd24561d94032452390d645143a4407d8a3a4c0401b807c80e7186c30f807285e73afc29182c905e5) (ReplayFast.packedGroup 6 0x140c0618f5911ae144c0e083950d3e4c4c46584b70459004606380018022000412e8f82802300047c187071f86087c02e8ecd047e0ba412c83290162004414380db05460144087803705f64c8c24e9004806f00047c1823f0a5e01742ea816280033f0c02e8ecd000200dc0248f63047e0ba406f804d0d3600d40208e39233a4042026c4c90982409c802832d07e101261398000806f000401b827d1c7100de00086fb00ba3b347e182f700be049c03a816302ba09148088037009a01e40e081c31e1e09cc7b1823f04b20dd436d86c307ea0cb480284c103e60124464822f072a027c01c877c8093228c4948048809b000402e807502ba1bec7668fc305ee017c0938895114624a4139823f04b20dd436183f5065a401426081f30093121407e88470b261df2000c05d1d9a3f0c17b805f203e012446e88a5024e02047cf80a701f6164c37b81b9057208fc026909d11e2225c46b90c705ce401405481591c721e84813885f00f6037c1aa828904161c74000877d0d52022203dc1591c7201347e1901f024e01ec80886ef092902a605a8fc281033f0c80f80811c7202a40ac80b58f46405a054cfc300ba3b3402488dd114a0bdc02f81271d42028423080f90b2607cc802832d0f06217c3d09026810301d439a8fc300ba3b3402488d7119605740b180b101021304802832d053e13441d68f62810302c402e8ecd0092427447882f7024e0d5403d90110aee02a202ec127016a3f0c0408153029e38e415c80bd0192114c44686bd0b4a14bc37990051f06130402e82f5048d0326040814f016a0ba4063c27307d5030e02e82f901fd02f604080b5029e0ae47e19027017a1e4c81140bda04e121c3d0901e810302d47e180bd0012030c3b283a7047e0ba4027814b018e41ac31e808121a61aa4370913d07a5031e3b283a705d2013c171823f0cb213fc89a85810ae223fc0cf86ab0c3a1af406486b3053e4bf41d040c3a02e02d480880bd0012031c01880c320d603942ac85bb1d42052c35040e5806202d405e800919e9030e80b80b5202202f400480c30e19031e05a80bd202e3f0c3ca9023018e40440618ba8818f002405a8fc3211219f443f800910be40142608ba0818702d428d85191c72407c0a5827505d102f680b8fc30f4a409a05ac0b502aa0d9435e902e817309847c140b582aa405c0a88e39016a147c13c901e816b053412f815102aa02e405a826f0a7102d60a6825f02aa02d40aa814d20d602e612f80b9202211ec86140b99d42405c27085590b162e9c01884d319dd02d63b2821c8153013c07540898a26147427e9010810b00c439f406f8f8619f444287c50369002e0058727006201ba005c00b001a187430c86c30a464c0c345829a801b001c0189077001a01be31f873e801b003400390770942002c03783430062204404285db0aa61a342ee814f19fa465422a84f90cb2112c7b58ecd02f24042042c00b0686001c04292fd0d7a058c47f8478810b003414c800b0446101442d80850e921a4a042c343078a1b8c07282c2801b001c83b86ed001601bc05883430062100430e87a90c0a465423c80eb001a115402792070d4a021416190d709d205f478782bb1dc9021601885dd22721b3c181406f8446204433e8877110a06d437284cd05ad002e1a180071022096c005867d10ee22140da89970dca13340378e010bd901be33e887706860b941c487a107cd002e1a1800700160b04154806f010a1ebc30281b70bb61824395408580de001c61a872f068618143b985db1e6e1e8c29a406f80161c8c2258343000e00c4174834701123212005c3430062021415c82e900de02a405a800b1d4102d61a182e90196001c018834718fe022611c80888153001c33d85db020e163402a80bd01133e2c25d40858686001c0188811010a032c15e82ab011202a43d786050bb606dc7cd87951f4102a63978c35058e077c33d8cf48113204425086050112176c3978c350ee617e47b040858686001c4088085094218142ed8e9d01121cbc61a87730f463cda044c60504b61ebc20f81b7020e077402a829c810b0d0c00380850f5e18142ed81b70a661e5475140859a66204439781df0cf61812003c0a90112031c0038031016a0ba40f6806f80de14a43ee8085204902d60188603000e0dcc0638089015202d431f8c350c0a149428882930ab60fbc29440b584b6204415c87af0dd202d425081e7083e106425381dd07620e3a05ac7af057202d409180f1073a176414640b58c0a06dc33d8447016a4d22054c373000e00c405440898c060fbc04440a98896184a044c0070e4600c438780c30152088c301836b052e0c5c18a92fd0c4e1fb404482ad0a5202e2156c63f08de19e422842118a521f748128ea505963d9a061c0a9018e001c01881ed0e4618142928511172a14a475280c3158902a60638603000e2044135825f06d6079c25083e907de02a20f6c3ef0c05031e3ce867b0c06204494f87b703da031c1698775055a02ca0f6c6030c7e204424b879d20d619ec94f92bd0b460dcc95191c70d4a10d4003803106d6128410883ef0122012c39185290fba40047688c251c75031e301879d0cf64a7c3db856d20d618fc9518811092e001c018824b0c5a08fc021804b027644e48a2852f04fe43d41f78529057d001e30188110c7e307c33e8877110a)) (q (ReplayFast.packedGroup 6 0x7942f1825f0376007402491b70a56016c320914080b71d740f280e10bc644cc2b7868f228101662f1825f03ca0124026868300b2016c4a4405981be08c2026c80b03b60592024c04900be178c12f823f009a06ec00e805901c2263c0d080e1263e1a0c94f856d242e18ec06c81bb038a072483592110aee178c0088043038209dc1f485e30022014404b855106ae1e0c02084af0b9e11d471f902d00fa40c202fc049009a178c12f80e1047e014400883bf03ca391c02f819b0ede15dc3b2405f87c6429426584ae80b715dc94f40498bc6097c026805b03ca01241df90cc8093178c12f80e1009a016c0f280490c021f34008823f00a20d5c1d983e9096a106202dc5e3047e0d5c2f1825f009a037c11f805f0246016c1f083e9131d01863b2929f25a5017e2f1805d8022010a026c5e3047e004402185e302da05bc295802104be037c11f804b238e01341ab805b8bc6004402886510962025c12f80df047e1e0c02085cf01e23b52026c5e304be08fc06f804b00a215a2025c0210c8a2434322831f116501265ba819a808741ac2e6854724564a8c03283231349010606f8819006241ac02883430aa21c3453885b313fe2edc4fd85c90c7e4a8c5d7850506ae2dcc2348403077a166438887130ff900ee12f80df0bb60fb415b878f0a2900d685586cc802319f40da40018002134c008805a8013002443f4011806a3f0c0248041006a3f0c00890230086169401d40438096010c0208035043e00448118001009a3b3403080ad20f2182c8e381d70bae0cdc852809c809b00d409a8fc28097010401a8fc30022408c75082b9025a0bf47664049828638e2020c03502923f0a01dc1351d9900de1919342806b00d401b8e38806b00d409b8ea0806f00dc76680350022408c01d82fd04da097a01dc0351d4204fc80b4035806a3b3401bc12f007500d601a801120460b6c80b814506ce38e201ac03b05b23d8c00890230002051409790171d9a012419185a511a2422c61988532022154445793010a263c9c80f4011806a00443b380c6806b09ac008c03705d208fc7e1821f006a00440008dd300be01047c1806b009a02b41108e390096171c0a1837d14b901362b185a100d622cc076805d112615ec825404180be010401b82e9002201d471c804d081101d601b82e91f8600d47b187970a4e0122026c0370082017c008821f1f860ba4026900505c608fc01a80011ba6182c2d0805d0af6145a026c4570982013471c80ad1166102202fc041006e08fc008832706563e0c8028fc30982013471c876704fa0faa026c1430309010601b8fc300021e4c81380090b1100de01b80410099017605b81f702760822026c2771c7201440268ea1000204dc02dc4b91589013601b82771c7200d47b1804100920b3c4648f9f091202e2020c00109a60daa01bcf6305d609dc71c801106363e0c8ea88d71196000401a831504be012401b88df125e1be48088279203e1b4428e8714806f15dc02787a6806b01e47e1827920ad004601b8fc300f23b3401b8fc3008238e40988f63006a00440e080c300b63e0a008cecd006e3f0c0208e3902623d8c01a8011047e02c40008a5d009a152c80886db00b63e0c7ac877f00023c3c0bf920715a9016e01b8fc30f22099c80f404d9f86016c3b3804911924274240804d1f0501261d6822d203e09148084041806e3f0c03c8011008600dc11f80b11f863b347b1800100823e0c02f848111ae232c024822d08464042024c0370002092a020c0370ece09a41f54037807600447668f630002134c020879d0aa2012413c8761203e404498080371275012676687670002405c97681330b2a2b0c0188a6e80830b3c7cf80a7060e0f5447288e9216222941d6901f045a404412290170b2a1192008cecd1d420ba412f8011008238e42698129000201241318f83061a165a024c05b025202841758313062240140248f8280830ba413d80118022404480f8f631d42097c1748001008238e4094805b0a3a24f48f88895213a134c8e78f8306220daa020c27705d1004680f82e9002200ee13b8e3880230ba40088895006f42748e780b880233a844df85af1ec63a844df81c10252016c01d800113b61b44050821700a600447c191cf1eb2235c1ca897902ce0662008c26105d1000600080b91ba600041b2807b1c7201d4008803704be049c02e8ecd1d420284020901f0112401414d815f0d1a0202044c05b061207cc8fa8218810300041b2836900ba004403d815f1c7201d401b8f630082407c368825f1d423b34813816b010200c443a8bb4810300ec12f886d02d617542ed85dd06fe33d410880cb072a3d64141407b84ee000203ac05d1d9a004401b825f00020c447c1805f0626401418b902305d63a840508127009315348ea404184f2000201bc26b00010046000826b1ec600040ab8e39006a0174766805b02b6405c093835f06ca09e481082610d86407c7c18f9f0dee147c11490968003017476681271f860004811803700ea3e0c8e788d7119601040088f63047e012471c827f006a140c28980b10f2a405c12290110d3e0a7c11640798f2a405a03ac001009b099c1f540499f8600048118795202e0564020c01105d100de0088f6300020fac17490231f861e5480b824520221b6c0ac8e39006a0174766823f024e099c7c1833f239e) (ReplayFast.packedGroup 6 0x10d401e882f01660fbc2bf82af00ee04bc17980f3056e0f743b48610807700fc0088249047e09e401d835f0f0500fe11f825f00261a0c018803f0092056c8dd90890a2a2bac10586c90b7a2d12024c60f007f004411f825f20d600fc020c0dd029a056c95d88ff1406187c02681f90076477c2b7403f801e0fbc2d9403d8d06210c7239063100e0494265839307864b4c0418060803b004c341923d012e0472007c01d09a6025c01f8041003a004c011800f2376004c02084d303760fcc02587af047e16a406e88351062260c01e930d078201241d2834f068e0f442a48b6a8097004c269800f2376176c020801d037609e41af82610096053447f92bb0c3601cc0ce908507821e0c01d8835106211341d2404b87e6097c26788350eca4c1c0ce8363074a0f442ce403f8f86003e007804b0d063064269801d007e004a025c4d30026003c020801d1016201c04b811d054220cc47d84350721003e02084d300261a0c02588351062003c02c858900930e7c2ab85310591003e2698013003a0104436804900960d0c13b8279001e160c02883e9004614e402d8ac517320014571405b8a7210e42a78a6d042a2b92028c683253e0fca007c05b09a6004c13c8277009620c441a87530e9a01244368041003a06ec341800f00460144074918906d61e3c170832101e61674031912f09fe10a402f86650872107c248854f031a1b22031c5cb0c7a14f43be4051803a004c43680410046016c269827901d201248c4827700ae13bc3c782e101e6017c21c85ff00a2161202fcac50b922e6202dc4d3002609e40748049231200cc13b804b06d620c441a801d0f1e0b8419080f30b3a017c02d816d20c2107c142841700a1017e341801500a6051c29c86650a8e058483f8703243a071c0ce405b8426068202cc4fb0f5d01462ff81330561012e009823f009609e41f6404b847e004c269836b00921454020804b0b961e640008439088a19c4562404b8026134c024851504be01040dd86830096151c2c3804f047e0dac12f878f0f320adc0008321087210b422280e31719012e3cc800108720b12024c86d0082134c00e801300461ce4024825f0aee15b400982b309a6010c1b585d70b9a1a3c020801d0d06012c90b80510362132c9b186670485014612f836b05d621b4011848f0232263c157920704f2098403880a50b55012600984d300860dac175801d10da010401185d70d1e06ec34185510ea620d4418857d0ad615d445a803308fe1ce490b81d7091e012405182772332015c1524049806606c49b19211034202442ff83e904c2229c2fd8e63026e0dba021c7af0afa08fa019c03305e20ad43a8404189a6039a01fc0970b5a0a8200ed397003900f6226816d0749007600e823f0f5e15f4341870a803b00740dd801300224c443a6865d06d646ec1f9401d803a004c4028877006f01bc1e4401d80263e9c1b54013802621dc00e4021844a0ee2009c03d0796201c2f18e4700260084024825f01be0144020803f0bc6097c0248021002600f41e5880701c2036401b83c307c2164201bc5e31c8e06ec01b404180a20fbc020809b154242943d94041874a0fa41c6403d8092178c12f80d901be08fc1ab803d008218fc0219141024101062f1823f06ae007443680130042012412f80df00a2010456280430f06173c31a868715c6401c0f48f16807b00f42f1801304be037c028803f01c201441388482807b178c12f801d047e01241f7882f01c21a0c0dd81af00b50076028859f012e007201bc1c503f500762f1883d04be17bc40c85510bc60124009803d0d06210432f883d05ba167c010825f01c2036406f823f0aca419c89a81cb00b208c40318201006e007402f806506ae0dc2032c05106ae173a031c051037a07141cd86b9006241fc26a805f003901663418e0c807b3c647b68fa92016016481a40138d06004c70685e30026167c12f883d0bde419c0248565226a01440108551012e08fc0268819003a017c0318f2100ca00f400086d5132a42c45aa406590323cb42aa86d504c6264c2448ef080c720647b78f7b035a1e1c4c98f7504c61224799403d80a200f41d18059207a1b6c1bc88c911a242fc84583d509d63b6418f814104c9017e8148f7d20920164797401d9f4a00747db404d86421e0a00ecf451df23eac7da897b0da61c7c208401390ee004c01085e307c2014411f8357095d004e01085e3047e004c2f180510022169c2594013837601242f1825f01be08fc02888770086012c00e805f065e178c12f823f01be012401088770086012c0dd801d00be0134436801300a221dc0dd80e101be178c021804b022612bc00e806d00be013483580d9038a21b499583d9049e421c0348041017e1a3c16287568027178c12f81bb047e037c021804b003a41ac06c80e1038a0084024805103f2199c723873b21460fcc020835704ee09840df82c50b9e143c1cb80130aee02fc78e8eb91dde3b9c0c38ef680bf18fc8a04021804207941da852b03b6178c12f80df00a215e202cc3cf12f50136190823c8043202c02485e304be03840dd804d00420a440b88059047e016e31f936280b3202c02681dd0bc6097c34185e91812037c11f8051009600fa026c1e50bc6097c06f8051009a00fc2f1825f0376007402480590c7e12340d98661039a0f5c031405980b2))) (q (q (ReplayFast.packedGroup 6 0x2d24000843d07be026c0d2876f09c226642af876d12962dcc4aa87310b8a12e2001c4d3000a2e842698003000a33f4269802703a6001401f8677086e00dc35285e10c6201440168227163e32cc0be820f158a4c1c67c81a30d0a19ec2ed8057136626f41db88bf1c2215040f791790609015e3fd88291dfa1cf406f878a805b134c01b86a5000a014458f886d0059014626980370d4a009c21b86770ff6074c0028003007e18fc02b886d2756383418c867b08760144271804d0ace33e400085a524ae404c3c6900e80af134c01f80370d4a18c40138227000a01261f78cb2806f134c01384370ff60014001803f0c6e19e402481b1006e3834663886d00ae2b1402e92a319f209c466487f119061f6c23689571436106c1f780e680bb134c21b926302ee034c67a405789a619e40d88cc72376498c0ca858f0ace0002024c4d3000a0d142698057000a33d4983805706fe21b433c8637004e10dc00280030e860004302858f25aa1d6c35f804900b7134c67c86d91905015e269800525760d12028c4d319e901362dc85430bc218c42718191019900de25481bd0c7e0f1c01b910e80930dfc33c8637000612ac02d8048807b08d43d7403783fe00f40fd402d841e2b1498380aa8007438498880110dca21dc33e880500064c1c01b841d0f864b8c49583c90ca6454430c861b0c3e18bc35a8781108a1f7c38387330cd2075c0fb8755108a0eec06d823b077e015a001c4d3000a21dc71390e1262200443728965100a009c1fa8ac500a2137c026805d009602ec001802d22f9017643b867d0e410146269817a809b4c4400886e510ee389c4b2802d08160f22016c7cf2331009e00284d3004e2b142728a910059009e26983ff004e0134251831d00ba134c0288b2080bb083c2698ba300a3004c19a404d89a633745c6867d10ee383432a402789a61394013800509a6307c30b4027804e2064016c4a325b21c9c983870120ee0dcc28685610202036c89e86b524aa1e2c0f1402789a61392002c4d3009a00c40288005175e009c02e84e4804f21d401887b916e6116c2d9863f254601045d5400589a600c40288a71009a00fc02e84e508560d4c43a800516e6116c44887da800b134c026805100ba1394018802d14e212ac00286a31712085457588b307de009a002c4d3009a21d40188a7106a610ac01f85bf203a01647df845917120d5c1f48aeb04ee0012016c875006229c41a9842b007e16fc2c988191756177c570802d1f7e0d5c5b9405d983e16ca028c4d3009a00c49838baf00a2139425190770a1a1c045b980ef040e2eaa028c03100ba01445c4405d809a10ac0189307175e00fc0de9381095244849a6910f16e607fc33085bd08b61bd4347805880a300c4026842b260e2ebc40c803f08b2014443685bd00b21a342ed868f175601043a1805316e600045d984ab0c0a016e1b2817480b3400c255885f16e61db480c40538cde16f4271854320a21d0c3234051807e4c1c5d787c3083a0dfc5d58b730c962eca026c031007e2ed443b80111c4e1cf4575821514e21f0c98383c906fe2eac5d787670b362eca015c745088200aa025c8770b3d012626986370eca21fc3dc81970fe1004e250887700224c443728012808310ac828834b181d00fe269870c807b198437a403ba6aa1002019c34b22b900be33d83a0805712fc902402789a61eec1c584248043253422e401d86ba0d9200dc2510671004e4088520801f000c01980d701ba00742c185730afa00840138831106a1d4c3a6800f00261a0c8dd9311243a006c3498c4f005600bc030810b078600ec0f0807f07a22d94257403b87060fe45b282570f0614b2019c01d004e20c441a8003001e004c3418033007600f400b80190bb64c4426785f3260e2a2402981e1078610342ce836308e2022c362403d8076004c00e8027106200f4213801d004e20d490e403d802600ec835801d004e000c3a984ff0be621dc267403b8f5e0d7c001402184f200740138831106a000c00780130d061ebc2d48043015e160c06e8983004200ac1e0803b24fa023412b86ff07760fbc0f0803d0eca066a01ec7af0bfa0f0c20682a7163e12f43de403b906a0374010883100560f042c1850b010e18e2015c16d089a0f0a010c02b24e6008418583ef0335009e3e18003803a1d4c0078013000600ec01e87af054200cc1b5803f012e201433f84dd004e11fa01fc003119900f600185b5003900ee34180030d2e000c00e87530026010c2be836b0542025c13884de80070074007801310ee00ec00180430afa17342b5836b0066485c13b83ef07c200f417080f3064216741cd8031158a04ac1078433162500f62d98ac50c0e0f72001c01300061ebc1b5918910ee0074418803b0e9a003c13c827707c203a43c782e10642018c2ce8407073600c401f8ac4800721dc0098683003a20c401d8589106a1d4c3a6873d001e15cc2c1843500c20f0c01e80b3242e1e241be800309e21eac15383a880070df4436855106d609e413083e105d601041a085b30a72162456282c50006139c03b81c316461a242cc404186d603cc190922e807f1724386403d8c4a188c33085a906d600f407987ca807b008413c82610a7d00ee2bc800e803b08fc02e803f0076004411f825f20d60104009906b00220074159823f04be003c341836b158a) (ReplayFast.packedGroup 6 0x117c61d900b094a00a426989c50e1200c4387800709ca10ac0098a7118761fac10a800b25562baa009c4d300622edc3879307175e21fc0fa800d8f86002e2698398800f134c00980391742001c269886d012e1284013800b001a26bc34a400789a6004c01c8ba1000e005c5fa8203040a006458f8ac50cfa4e9c376887e802f134c00b8007002600e400f8cc917420d0c13881db0f7241dc1d5811b20c2303467f8ac50b1233d430f87e9018a0a3c353828b00361a044d782d10e1e21fc1fe876709da159c882915b25aa271401f802119f5008e33d8018802f004c01c849f000e005c33e801989a62fd45d08203040a1b142ea8ac4802f134c0098039093e2fd42508007174221fc1018205002b2c7c9d38ac4800f134c0098039003e33245d08cf9002a2b1483b8bf5000e128467f8203163e46ec67a804b267619f4961803e800f134c00980391742005c67f800709a6004c01c801719fe0d0c1388015007a2b1200bc4d3002600e400a8ac520ee2fd467c801f19922e843f4847d0ed221444e28203129a2c7c8dd8cf50cea16ec0258543135e1834147401589a6004c01c8ba106860d441478017002a0cf400d820517ea076c39384730ef9005e269849f0c550056269801306a200e45d0801510260a2c315401589a6004c1a88183024e00e400f8ba10686005431584d3051e004c01c8ba104e21c9c3a781130e1e0e040128cb2802b134c1478cf91992005400b8019046a047c1c782df047e1c9c3a7828b079a030439e8cff0fee33d40ec83e4803f134c0098039068609c424c8023158a0d4414781830f620e1c015881125361c9c253801f023e0054067402b89a6004c01c8023158a0d441f08cb317421ab4224802c8047134c24c801300722e841f08cb30056008c0c1838504e20934084810301aa08d4396402b89a6004c01c8ba1068609c4003803c8027134c009803100562b14102804317e900b601b8cfc8057134c00980310056014c67a402b89a6004c018802b19fe00b43b48cf90baa017a016c4d300ba0d6c009803120ee00ac04b8061005a33fc1388fef1fbe1a34028804b199101762698013006241dc030802b19fe017c02e85d523fd01862db805e805f134c017405f89a600b40098031005633fc02180530eca2fd467a8cfb03a208141018ac5163e1b1486b86570cfa21b4068870f004a33e43fc8cb309260f8c4e289c1199100b6269802b002600c43b3802d00a633d40218bf504062c7c02e85b7156a1b1202ec4d300622fd41028ac5040633fc04b8fff1336267499b870919f2094c2ea8cfd0cfa1b12029c4d30cf6004c018804317ea08141018ac50bb61b12021c4d30062127c18e9077068900ee26985b70cf600c48338691007e186c2e485bd158a425467c402d89a61d9c0098031005633fc04b802d19ea010c56280530e1e4cfc4cd899d0f5a1c2488281890fd2112401d405389a600c401b404389a6004c018802d19ea00ac04b828f0ece33fc1fa827100861d3c0288cc90cfa012a028c4d3093209340c180ef022204241c28cf901aa04e42dd874112aa1cf41ed404b89a600c45fa847d04064224362803f0baa0602021c4d306b600c467a809705d61c3c43f87431f923e4c7f6844924aa46d4394877d0dd21b9c0888f531fb23b241bc840f25fd00b62698013006200b48dd90770e7d00ee65986eb199100b6269835700560a3c0098031158a00b401bc74f0c5500b6269809700621c3c43f802520ce32cc01f85c91fc608cc021402b802600ac003c4d3000e00c497290770e1e0f7c5fa87450406000458f91bb0c0900ae2698811002600c4138828b17ea0814562835b0079009e250828f135e21b401d401389a609c45d0803700962d24015828f005a2e242318051176e128400989af09a62ed45a48ba10c1e082c844922d06b62bac7ea91bb004d01462698ba100962d240168b8908c600ac147803704162bac30780570cfa15745da836d027900b62698ba10096183c2698ba100561bac04d849900962d2401b827106b601445db881100264a5494d802d176a1d9c5d78bab0e8619cc21e85bb0dba07cc7dd405189a600ac1ad84991742012c5a48037108e11ac7ea887f0ef209345d580ef02222ebc18085bb0272263430a402b89a62e840258b49006e01445db805300562e241f4818a8057134c5d0846b04162bac02b866b0cfa00ac5da4057a3762eac31f90890d2600fc2ea911f175d014e2698ba10096183a028c4d317422d2430784d3174209c400983df176a1d14000864d0c0900e61a7803100962d241a1803713fa0d4c538803d176e11ac10584c315d646ec1f4809517562e2401c8baf03ea447c5da8f5b007d00f614788110942060c2a4841f02e607f406a803c809741dc9bc85b2806f134c01889fd10ea025c0098bb4805b00c4016839523762bac3e192bb10ee2ecc0ce87dd176a05fc14a8f12805b00c421e843900962ed2013c4d30062000c5a48baf007e2eac3a1802709ca10ac105805300022bac36683ef0b1d009e0188bab0ce61d0c5d78543007e16f40018b49004e2ecc2f0863109c6141c2af87670eda252c94a8b7317124bf40d587e505fd009e0188bab007e141431b8679004e18142c792d50ede0cc4270816913321bc43b68b72804f134c33c863700622eac33987430a8600fc2de85050006)) (q (ReplayFast.packedGroup 6 0x64009800f002a2fd42ee85db007e000c0058cff0b9e025c898864912b613944e48501002d0056269800f0b6e0064009800d158a001c6418ba103a2080c2ee8b1f007e1db41bb8360801f134c00380190036173c00a8013001a2b145d082710cfa007c5fa90890eca4a7c3498783007e1b3458f86190b7a068c80c804703d6003c75780df053613d200fc4d3002a19f45d084d304061b1200dc717002b007c2698015001a2b145d08b1f0036002404589692112000a00dc4d30042005458f870f001a2b145d089a10d9a080c5fa87c30d2e006c005402189a6005458f886d012e134c5d0934d0115006e26980190026001c6418ba10a0225a42728cdf19fe11d40e98240802b134c00f802117ea008c00d8015005d008e26983f28037134c0068ac50e1e1d94366800b0036231443f84d3001a2b14387801f00422fd43b286cd0016006c04c88c510da00640098ba1000e159c2dd805b0a7613941b284d90e4e08cc2b0893909ae09fa010c4d30df9007e269870f0032004c0068ac517421d948dd86cd00160fbc65985bb0041006e26980190026001c641864b007d0066269800d158a2e8400c801f0baa006c58f929f0cfa1c3c02480218bd60e5422487c10fba406a00fc4d30d9a00349428ac48033007c00c80230015006600c85c3007d006e269801f0c65006600d84d30b6e007c0068ac50032007631e8509011e14dc02a804f09de13cc08286570cfa450c8da801d05d1006e269801b001a2b1400f8bf51742008433d869d0d9d008600f80188037006c00fc4d3001a4c1c562401b8cf2006200bc9c3199100362698ba1040a083c5fa8b1f0c7e0034436869506fe1a64713866b0cf61b342db870f0016178406280970ace307c00184e50ba2074c3fd821b002500362698ba1040a2fd41078b1f001a005c2698c1f1c8619b200bc4d3002e004c00f800b174200340f4820f163e001c6418cff004213943369171003609544e28601007e41d401a402189a6001c641876b002e004c00f800b069a2e8400681eb040a2fd41078b1f036218fc280905b2316332422b80ef046e270c67e89c90cfa202c476869324b60c3c1f782810841005e269801f00162e841078b1f040a2fd40038c8315c203d45f58cfd12b6390c4e4801719fd007e2698ba1041e2c7c31f820517ea001c641906b254600fc001801319fe17944ad89c9002f45c44e1811709c900362698ba1041e2c7c0068cfd1c860fbc022400d89a62e841028bf5041e2c7c40c800d09a64aac00ad06b00050036269800719060d345d0820517ea083c58f81b10c7e049c00580c501a62b840bb801306fa458c28b93631d11001e2698271001a005c5d08007002a2b1400f870f004221b40138bf50006083c3f8906b163e024c005864f06f9009e26980171742001c00a822a8043134c00b8007002a2b145d0862b06f6003200fc4d3002e001c00a8ac517420034138802b095618aa003c4d3002e2e84006800709ca09c43368415085e4c44008887709b61314659401589a6005c006801f17ea2e8400a8cfd0cfa21dc70686ce802b134c00384e5002e2e840e988190ff619dc0168b1f2376002c2b38021000200fc92a860524fa170c1ad8029004e206c2ea89b30026064400a8c22805346ec005886d00524e9c009402d89a6005c5d0800d003e022a015d311002221dc37282ee8053134c00b8ba10cee001c27287fb03a621b4026837f0d99009e26987650d9a003400b870f000e2e843368021007e13943fd801f0be2002c8dd80848043134c00384e5002e2e840e9800d0c7a17742e992a120d64eac00986cd001617843a5401f800612ac08685dd245d005e0068031002e007c0108b490cb612ac3924017802e16ca010c031001a007c5a490890009007e018818b002f003400b80130ef616c400687b90c1d005e018800d002e21d47218bb4802f134c006800709ca09c400b81b1000a12ac7fe87f120d6429438788f50016073c21581930e961784366401780622d2430784d3000e13940ea863f001a46ec005892b0b761c3c3fd842b002e19cc3a190510e9600044d985e11b9249543028c230d9a1774346835b0e3600566d387911b990036269800709ca003433e8097002a007c0188bb708be0084575805707d22e22010c4d3000e139400f8031176e200400a8097001a19f4013801304162d249c0908900422e22013c01f00620054012d3070e09007e2698015012e003433e800709ca2e8467f81d30036200400f8b1f004a004c9838018804b134c400820317ea4e048448cc90043113c01f401f89a619f48dd86010016110c94f86cd0baa17840338012802b134c00384e5002a00c4562801b041e0fbc58f401b89a600c43c286ac802b134c5d08a7106a616cc2698ba1000e13945db845f012e0fbc1a483e90dbd004e2698baf006233e2006c4d310fe134c04b84d3002a002c009800d0e1e2e8400384e50cda377c269804503a633fc3a583fb19f2332498383e306890056269800d17424aac3e183448027134c003800d174219b43878bf5012e21fc009800b007640742ed822a8027134c6ef800709ca2e840e9874b040a080c00a8cf8801b134c3878031187600240098b4900620834538800d002f134c00384e503aa10ac6ef80310e96082c5d793a715d5004e26980310e1e001c272842b176e) (q (ReplayFast.packedGroup 5 0x40018013001218fc951800b000a24ac387800d000e00c45b9834b0baa4a1494f86cd001e00fc2e183ef06ca0a543ee8fe0801f4a142ea863f003a198a000c4d30006004c004863f2546002c002892b0e1e1d0c30283df000100260018013001a00c457580250b6500162698097001a00c45db80030026001c5b980050cfa4a7c2ea8a710c1e0834004917113860fda004c4d30006004c0d880050cfa095401f863f2546002c003800d00622dcc5db8469012e0d2c13889c5139a41d449b83ef0f7600243668cc724c6063c1f481152615002685592b9095900162698003002618fc951800b000e00340188b73176e1dac04b834b0e1e21fc5188743064a4e9c4e483331dfd000e2698009000a001c006803116e6000c07b81f10c1e082c2ed8aeb0016390c00b4009800a16dc003800d00622dcc001846701ee07c42c982ed176e21cc30a860f139217744ad8431007d0016003800d00622dcc00180f703e2164c00282ed0c1e082c5758015237616ec0054005800a003401880030416435c575400589a60014003800d00622dcc00180f703e221dc42f870f0696081c005867b0012001c006803116e6000c23380f703e2164c76990031f9a048c2208364800b134c003800d00622dcc00180f703e2164c3b6800510ee1c3c103800b001e3b5c3268122801f0034003803116e6000c07b8207001619ec0f880098b8216f4538803f2376190a002c00d000e00c45b9876d000a17042dd85bd14e2002c01f867b132d001680c84c72089000e003800d00622dcc3b6800d00622d2400280030b7616f4007400389a6004400680070062164c00c80ef245e000c2fa8783208a4064004867d0d26187c8c58f0507c20d22001c4d308ae00340188003094618f446284e512560164215870e8033134c0088007001a00c45b98015000618f4835892b0016005e103870e802b134c006800700622dcc1a585930bea1e0c5db90191fbe3b5c87f814d13363abc01982cd06c90046006803114e2170400a80110cf64a7c2d94015801a00c453885c1000e2dcc07a937d0352003e01f906b001500160068031000e2dcc2db8005001e29c407a937d035200fc2eb800a800b134c4ad89c90b6e00340188b49000e2dcc00780110bae00142fa8bb722e210fc1fb4011800e00340188b7314e203d40058207176a19f4008886d1c1a16ca008c4d3001a00c40038b7301ea081c5da895b139225544cd895f11de00cc39e8011176e11a48b8843f034e11dc2728b890fee0a040ed849b083d003e269800d00622d240038b730bba176c01f8005001617d45db83af06760fda006c4d3000e2e84641800d158a) (ReplayFast.packedGroup 1 0x134c0018013000e00340188b73001218fc00292a31256002c38788750002183c2098c1f06b20104272400189a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32356 : (runProg 6 (evenMask 217) (s32356,get4 s32356 0) p32356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 54] [40] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h56 h60 h78 h84 h92 h94 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3121 45),(R Z7769 u94 94),(R u1 Z3 1)⟩,⟨(R Z776 u111 111),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1488,(R (R Z5295 u60 60) u124 124),Z1488,Z1488⟩,⟨Z2204,Z6697,Z2204,Z2204⟩⟩,⟨⟨(R Z167 u20 20),Z3318,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1042,Z4799,Z1042,Z1042⟩,⟨Z1593,Z5544,Z1593,Z1593⟩,⟨(R u109 Z2361 109),Z6966,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z328,Z3560,Z328,Z328⟩,⟨Z1160,Z4969,Z1160,Z1160⟩,⟨Z1782,(R (R Z5793 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R Z7239 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z478,Z3763,Z478,Z478⟩,⟨Z1286,(R Z5125 u78 78),Z1286,Z1286⟩,⟨Z1987,Z6346,Z1987,Z1987⟩,⟨(R Z2836 u120 120),(R Z7513 u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3176,(R Z7788 u94 94),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4440,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1517 u94 94),Z5443,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2232 107),Z6800,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3378,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1093,Z4828,Z1093,Z1093⟩,⟨Z1613,(R (R Z5585 u60 60) u124 124),Z1613,Z1613⟩,⟨(R u49 Z2496 49),(R Z7005 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z349,Z3598,Z349,Z349⟩,⟨Z1183,Z5019,Z1183,Z1183⟩,⟨Z1858,Z5986,Z1858,Z1858⟩,⟨(R u49 Z2687 49),Z7277,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3830,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1317,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1317,Z1317⟩,⟨Z2026,Z6438,Z2026,Z2026⟩,⟨(R u56 Z2858 56),(R Z7602 u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3208 u94 94),Z7834,(R u1 Z45 1)⟩,⟨Z954,Z4616,Z954,Z954⟩,⟨Z1534,Z5486,Z1534,Z1534⟩,⟨(R u107 Z2277 107),Z6863,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z247,Z3458,Z247,Z247⟩,⟨Z1109,Z4860,Z1109,Z1109⟩,⟨(R u16 Z1633 16),(R (R Z5651 u60 60) u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2518 113),Z7095,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z369,Z3639,Z369,Z369⟩,⟨Z1200,(R Z5064 u78 78),Z1200,Z1200⟩,⟨Z1890,Z6138,Z1890,Z1890⟩,⟨(R u56 Z2745 56),Z7419,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,⟨Z1353,(R (R Z5219 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u56 Z2059 56),Z6530,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2965,(R Z7655 u94 94),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3252,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R Z4751 u78 78),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1577,Z5521,Z1577,Z1577⟩,⟨(R u109 Z2324 109),Z6934,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z292,Z3517,Z292,Z292⟩,⟨(R Z1143 u94 94),(R Z4907 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1731,Z5719,Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z7193 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z402,Z3707,Z402,Z402⟩,⟨Z1235,(R Z5100 u78 78),Z1235,Z1235⟩,⟨Z1965,Z6221,Z1965,Z1965⟩,⟨(R Z2784 u120 120),(R Z7456 u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4052 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (R Z5255 u60 60) u124 124),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6598 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2997,Z7676,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3139 109),(R Z7774 u94 94),(R u1 Z9 1)⟩,⟨(R u16 Z782 16),(R (R Z4242 u60 60) u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1492,Z5418,Z1492,Z1492⟩,⟨(R u43 Z2212 43),Z6709,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u84 Z175 84),Z3324,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1065,Z4805,Z1065,Z1065⟩,⟨Z1600,Z5557,Z1600,Z1600⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6973 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z332,Z3569,Z332,Z332⟩,⟨Z1165,(R (R Z4988 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u107 Z1815 107),(R (R Z5820 u60 60) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),(R Z7258 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z484,Z3771,Z484,Z484⟩,⟨Z1299,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1299,Z1299⟩,⟨Z1991,Z6370,Z1991,Z1991⟩,⟨(R u56 Z2843 56),(R Z7569 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3182,(R Z7795 u94 94),(R u65 Z30 65)⟩,⟨(R Z904 u20 20),(R (R Z4504 u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1522,Z5453,Z1522,Z1522⟩,⟨(R u107 Z2239 107),Z6814,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u1 Z207 1),Z3415,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1097,Z4836,Z1097,Z1097⟩,⟨Z1617,Z5598,Z1617,Z1617⟩,⟨(R u113 Z2506 113),Z7013,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z354,Z3606,Z354,Z354⟩,⟨Z1187,(R (R Z5033 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1870,Z6018,Z1870,Z1870⟩,⟨(R u113 Z2708 113),Z7285,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3848,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1327,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1327,Z1327⟩,⟨Z2038,(R Z6458 u94 94),Z2038,Z2038⟩,⟨(R u56 Z2865 56),Z7611,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3220,Z7850,(R u65 Z65 65)⟩,⟨(R Z960 u20 20),(R (R Z4684 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1538,(R (R Z5496 u60 60) u124 124),Z1538,Z1538⟩,⟨(R u45 Z2306 45),Z6871,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z264,Z3488,Z264,Z264⟩,⟨Z1113,Z4867,Z1113,Z1113⟩,⟨(R u16 Z1645 16),(R (R Z5669 u60 60) u124 124),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2522,Z7117,Z2522,Z2522⟩⟩,⟨⟨(R u16 Z373 16),Z3668,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1209,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1209,Z1209⟩,⟨(R u109 Z1924 109),Z6158,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2754,Z7426,Z2754,Z2754⟩⟩,⟨⟨(R u92 Z605 92),Z3884,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1381 u28 28),Z5223,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u56 Z2068 56),(R Z6577 u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2970 u60 60),(R Z7659 u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3262 u111 111),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1025 84),(R Z4757 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1581,Z5526,Z1581,Z1581⟩,⟨(R (R u109 Z2328 109) u111 111),Z6940,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R Z297 u78 78),Z3524,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1147 u94 94),(R Z4915 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1755,(R (R Z5740 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z7200,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3713,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1244 84),(R Z5104 u78 78),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1969,Z6294,Z1969,Z1969⟩,⟨(R u56 Z2795 56),(R Z7460 u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4111 u60 60) u124 124),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u92 (R u84 Z1447 84) 92),Z5266,(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6630,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3018 43),Z7682,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 Z3147 109),(R Z7778 u94 94),(R u1 Z16 1)⟩,⟨(R u16 Z789 16),Z4338,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1506,(R (R Z5428 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u43 Z2217 43),Z6742,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨(R u84 Z181 84),Z3337,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1071,Z4812,Z1071,Z1071⟩,⟨Z1604,Z5565,Z1604,Z1604⟩,⟨(R u112 (R Z2482 u111 111) 112),Z6979,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z336,Z3578,Z336,Z336⟩,⟨Z1175,Z5000,Z1175,Z1175⟩,⟨Z1833,(R (R Z5840 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u56 Z2634 56),(R Z7262 u94 94),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z499,Z3800,Z499,Z499⟩,⟨Z1305,(R Z5142 u78 78),Z1305,Z1305⟩,⟨Z1995,Z6402,Z1995,Z1995⟩,⟨(R u56 Z2847 56),Z7574,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨Z35,Z3186,Z7809,Z35⟩,⟨Z908,(R (R Z4544 u60 60) u124 124),Z908,Z908⟩,⟨Z1526,(R (R Z5461 u60 60) u124 124),Z1526,Z1526⟩,⟨(R u43 Z2244 43),Z6833,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3433,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1101,Z4847,Z1101,Z1101⟩,⟨Z1621,Z5611,Z1621,Z1621⟩,⟨(R u113 Z2510 113),Z7027,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z359,Z3614,Z359,Z359⟩,⟨Z1191,(R (R Z5044 u60 60) u124 124),Z1191,Z1191⟩,⟨Z1879,Z6054,Z1879,Z1879⟩,⟨(R u113 Z2718 113),Z7292,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3868,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1335 92),(R Z5177 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2046 u111 111),(R Z6499 u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u113 Z2921 113),Z7627,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3236,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z969 84),(R (R Z4726 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1543,Z5508,Z1543,Z1543⟩,⟨(R u45 Z2311 45),Z6888,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z272,Z3495,Z272,Z272⟩,⟨Z1125,(R (R Z4886 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1660,(R (R Z5690 u60 60) u124 124),Z1660,Z1660⟩,⟨(R u49 Z2526 49),(R Z7143 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z385,Z3675,Z385,Z385⟩,⟨(R u56 Z1217 56),(R Z5090 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1943,Z6178,Z1943,Z1943⟩,⟨Z2770,Z7432,Z2770,Z2770⟩⟩,⟨⟨(R u45 Z622 45),(R Z3980 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1387 92),Z5235,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u112 Z2080 112),(R Z6585 u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2989,Z7664,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3268,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1585,Z5533,Z1585,Z1585⟩,⟨(R u45 Z2336 45),Z6944,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z308,Z3545,Z308,Z308⟩,⟨Z1151,(R (R Z4934 u60 60) u124 124),Z1151,Z1151⟩,⟨Z1771,Z5754,Z1771,Z1771⟩,⟨Z2574,Z7214,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z3719,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1258,(R Z5109 u78 78),Z1258,Z1258⟩,⟨Z1976,(R Z6314 u94 94),Z1976,Z1976⟩,⟨Z2807,Z7475,Z2807,Z2807⟩⟩,⟨⟨Z724,(R Z4130 u78 78),Z724,Z724⟩,⟨(R u92 (R u84 Z1456 84) 92),Z5270,(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨Z2177,Z6658,Z2177,Z2177⟩,⟨(R u107 Z3042 107),(R Z7697 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R Z7784 u94 94),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4371,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1513 u94 94),Z5433,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2226 107),Z6781,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u84 Z186 84),Z3359,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1083,Z4816,Z1083,Z1083⟩,⟨Z1609,(R (R Z5574 u60 60) u124 124),Z1609,Z1609⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z7001 u94 94),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z344,Z3593,Z344,Z344⟩,⟨Z1179,Z5013,Z1179,Z1179⟩,⟨Z1849,(R (R Z5860 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u84 Z2670 84),Z7271,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z506 u78 78),Z3823,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1313,(R Z5148 u78 78),Z1313,Z1313⟩,⟨Z2018,Z6422,Z2018,Z2018⟩,⟨(R u56 Z2852 56),(R Z7597 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3201,Z7823,(R u1 Z40 1)⟩,⟨(R u84 Z923 84),(R (R Z4580 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1530,(R (R Z5470 u60 60) u124 124),Z1530,Z1530⟩,⟨(R u107 Z2270 107),(R Z6852 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3451,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,(R (R Z4856 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1625,(R (R Z5629 u60 60) u124 124),Z1625,Z1625⟩,⟨(R u113 Z2514 113),Z7050,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z365,Z3620,Z365,Z365⟩,⟨Z1195,Z5056,Z1195,Z1195⟩,⟨Z1886,Z6114,Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R Z7414 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3876,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1342,Z5208,Z1342,Z1342⟩,⟨Z2050,Z6514,Z2050,Z2050⟩,⟨(R u113 Z2937 113),(R Z7634 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z88,Z3241,Z88,Z88⟩,⟨Z988,Z4741,Z988,Z988⟩,⟨Z1573,Z5514,Z1573,Z1573⟩,⟨(R u109 Z2316 109),Z6909,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z283,Z3501,Z283,Z283⟩,⟨Z1133,(R (R Z4902 u60 60) u124 124),Z1133,Z1133⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5711,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2531 49),Z7169,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z392,Z3683,Z392,Z392⟩,⟨Z1229,(R Z5094 u78 78),Z1229,Z1229⟩,⟨Z1956,Z6202,Z1956,Z1956⟩,⟨Z2780,Z7442,Z2780,Z2780⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4038 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1393 92),Z5240,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2088,(R Z6593 u94 94),Z2088,Z2088⟩,⟨(R Z2993 u124 124),Z7672,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3294,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1033 84) 92),Z4774,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1589,(R (R Z5539 u60 60) u124 124),Z1589,Z1589⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6960,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨Z321,Z3553,Z321,Z321⟩,⟨Z1155,(R (R Z4963 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1778,(R (R Z5771 u60 60) u124 124),Z1778,Z1778⟩,⟨(R u49 Z2588 49),Z7226,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z469,Z3733,Z469,Z469⟩,⟨Z1278,(R Z5116 u78 78),Z1278,Z1278⟩,⟨Z1983,Z6330,Z1983,Z1983⟩,⟨Z2831,Z7484,Z2831,Z2831⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4156 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1468,Z5276,Z1468,Z1468⟩,⟨Z2199,Z6678,Z2199,Z2199⟩,⟨(R u45 Z3108 45),(R Z7703 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3125 45),(R Z7770 u94 94),(R u1 Z4 1)⟩,⟨(R u16 Z778 16),(R Z4184 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1489,(R (R Z5300 u60 60) u124 124),Z1489,Z1489⟩,⟨Z2205,Z6698,Z2205,Z2205⟩⟩,⟨⟨Z172,Z3319,Z172,Z172⟩,⟨Z1044,Z4800,Z1044,Z1044⟩,⟨Z1594,(R (R Z5548 u60 60) u124 124),Z1594,Z1594⟩,⟨(R u109 Z2363 109),Z6967,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z329,Z3563,Z329,Z329⟩,⟨Z1161,(R (R Z4976 u60 60) u124 124),Z1161,Z1161⟩,⟨Z1784,(R (R Z5804 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2612 113),Z7242,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z479,Z3765,Z479,Z479⟩,⟨Z1287,(R Z5126 u78 78),Z1287,Z1287⟩,⟨Z1988,Z6350,Z1988,Z1988⟩,⟨(R Z2837 u120 120),(R Z7535 u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3179,(R Z7791 u94 94),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4458 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1518,Z5446,Z1518,Z1518⟩,⟨(R u107 Z2233 107),Z6806,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3382,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1094,Z4830,Z1094,Z1094⟩,⟨Z1614,Z5586,Z1614,Z1614⟩,⟨(R u49 Z2499 49),(R Z7006 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z350,Z3601,Z350,Z350⟩,⟨Z1184,Z5020,Z1184,Z1184⟩,⟨Z1859,(R Z5994 u94 94),Z1859,Z1859⟩,⟨(R u49 Z2688 49),Z7278,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3831,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1324,(R Z5155 u78 78),Z1324,Z1324⟩,⟨Z2029,Z6442,Z2029,Z2029⟩,⟨(R u56 Z2859 56),(R Z7603 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3209 u94 94),Z7837,(R u65 Z62 65)⟩,⟨(R Z957 u20 20),(R (R Z4640 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1535,Z5487,Z1535,Z1535⟩,⟨(R u45 Z2297 45),Z6867,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z261,Z3462,Z261,Z261⟩,⟨Z1110,Z4861,Z1110,Z1110⟩,⟨(R u16 Z1639 16),Z5653,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2519 113),(R Z7098 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3641,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1201,(R Z5065 u78 78),Z1201,Z1201⟩,⟨(R u45 Z1892 45),Z6142,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2748 56),Z7420,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u16 Z576 16),Z3881,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1358 u94 94),Z5220,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u56 Z2061 56),(R Z6569 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2966,(R Z7656 u94 94),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3258 u111 111),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1022 84),(R Z4753 u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1578,Z5522,Z1578,Z1578⟩,⟨(R u109 Z2325 109),Z6935,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3519,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1144,(R Z4911 u78 78),Z1144,Z1144⟩,⟨Z1742,(R (R Z5722 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z7196,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3708,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u84 Z1238 84),(R Z5101 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1966,Z6222,Z1966,Z1966⟩,⟨Z2785,(R Z7457 u94 94),Z2785,Z2785⟩⟩,⟨⟨Z676,Z4082,Z676,Z676⟩,⟨(R u92 Z1442 92),Z5257,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6606,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2998 u124 124),Z7677,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3141 109),(R Z7775 u94 94),(R u1 Z11 1)⟩,⟨(R u16 Z783 16),(R (R Z4244 u60 60) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1503,Z5420,Z1503,Z1503⟩,⟨(R u43 Z2213 43),(R Z6722 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z178,Z3325,Z178,Z178⟩,⟨Z1067,Z4806,Z1067,Z1067⟩,⟨Z1601,Z5558,Z1601,Z1601⟩,⟨(R u112 Z2473 112),Z6976,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z333,Z3572,Z333,Z333⟩,⟨Z1166,Z4990,Z1166,Z1166⟩,⟨(R u107 Z1819 107),(R (R Z5825 u60 60) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R Z7259 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z485,Z3773,Z485,Z485⟩,⟨Z1301,(R Z5137 u78 78),Z1301,Z1301⟩,⟨Z1992,Z6386,Z1992,Z1992⟩,⟨(R u56 Z2844 56),Z7570,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3183,(R Z7796 u94 94),(R u65 Z31 65)⟩,⟨(R Z905 u20 20),Z4514,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1523,Z5456,Z1523,Z1523⟩,⟨(R u107 Z2240 107),(R Z6820 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u1 Z213 1),Z3417,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1098,Z4839,Z1098,Z1098⟩,⟨Z1618,(R (R Z5605 u60 60) u124 124),Z1618,Z1618⟩,⟨(R u113 Z2507 113),Z7018,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3608,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1188,Z5034,Z1188,Z1188⟩,⟨Z1875,Z6030,Z1875,Z1875⟩,⟨(R u113 Z2712 113),Z7286,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3854,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1329 u28 28),(R (R (R Z5169 u60 60) u78 78) u124 124),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2041,Z6478,Z2041,Z2041⟩,⟨(R u56 Z2866 56),Z7617,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3232,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,Z4688,Z962,Z962⟩,⟨Z1539,Z5497,Z1539,Z1539⟩,⟨(R u45 Z2307 45),Z6872,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z267,Z3489,Z267,Z267⟩,⟨Z1114,(R (R Z4873 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1647 u28 28),Z5671,(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u49 Z2523 49),(R Z7119 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z380,Z3671,Z380,Z380⟩,⟨(R u56 Z1210 56),(R Z5072 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z1925 109),Z6162,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2759,Z7428,Z2759,Z2759⟩⟩,⟨⟨(R u92 Z607 92),Z3885,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1382 u28 28),Z5224,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2076,(R Z6578 u94 94),Z2076,Z2076⟩,⟨Z2971,Z7660,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3263 u111 111),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R Z4758 u78 78),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1582,(R (R Z5529 u60 60) u124 124),Z1582,Z1582⟩,⟨Z2329,Z6941,Z2329,Z2329⟩⟩,⟨⟨(R Z298 u78 78),Z3525,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1148,(R (R (R Z4918 u60 60) u78 78) u124 124),Z1148,Z1148⟩,⟨Z1756,(R (R Z5750 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z7206 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3715,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1251 u120 120),(R Z5105 u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1972,Z6298,Z1972,Z1972⟩,⟨(R u56 Z2796 56),Z7464,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4112 u60 60) u124 124),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u92 (R u84 Z1450 84) 92),Z5267,(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨Z2155,Z6638,Z2155,Z2155⟩,⟨(R u43 Z3019 43),Z7683,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3150 109),(R Z7779 u94 94),(R u1 Z18 1)⟩,⟨(R u16 Z791 16),Z4340,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1507,Z5429,Z1507,Z1507⟩,⟨(R u43 Z2222 43),(R Z6755 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z182,Z3339,Z182,Z182⟩,⟨Z1076,Z4813,Z1076,Z1076⟩,⟨Z1605,(R (R Z5569 u60 60) u124 124),Z1605,Z1605⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z6980,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z340,Z3579,Z340,Z340⟩,⟨Z1176,Z5002,Z1176,Z1176⟩,⟨Z1837,(R (R Z5850 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u56 Z2640 56),(R Z7263 u94 94),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z500,Z3810,Z500,Z500⟩,⟨Z1306,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1306,Z1306⟩,⟨Z1996,Z6406,Z1996,Z1996⟩,⟨(R u56 Z2849 56),Z7577,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3189,Z7812,(R u1 Z36 1)⟩,⟨(R u84 Z920 84),Z4550,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1527,Z5462,Z1527,Z1527⟩,⟨(R u43 Z2246 43),(R Z6849 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3434,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1102,Z4849,Z1102,Z1102⟩,⟨Z1622,(R (R Z5614 u60 60) u124 124),Z1622,Z1622⟩,⟨(R u113 Z2511 113),Z7032,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z360,Z3615,Z360,Z360⟩,⟨Z1192,Z5045,Z1192,Z1192⟩,⟨Z1882,(R Z6066 u94 94),Z1882,Z1882⟩,⟨(R u113 Z2719 113),Z7410,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3873,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1336 92),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2047 u111 111),Z6502,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u113 Z2924 113),Z7628,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3237,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z970 84),(R (R Z4728 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1544,Z5509,Z1544,Z1544⟩,⟨(R u45 Z2312 45),Z6889,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z273,Z3496,Z273,Z273⟩,⟨Z1127,Z4888,Z1127,Z1127⟩,⟨(R u92 Z1669 92),(R (R Z5695 u60 60) u124 124),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u49 Z2528 49),Z7146,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z386,Z3677,Z386,Z386⟩,⟨(R u56 Z1221 56),(R Z5091 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1950,Z6182,Z1950,Z1950⟩,⟨Z2777,Z7433,Z2777,Z2777⟩⟩,⟨⟨(R u45 Z628 45),Z3991,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1388 92),Z5236,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2082,(R Z6586 u94 94),Z2082,Z2082⟩,⟨Z2990,Z7665,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z139,(R u56 Z3273 56),Z139,Z139⟩,⟨(R u92 (R u84 Z1030 84) 92),Z4769,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1586,Z5534,Z1586,Z1586⟩,⟨(R u45 Z2337 45),Z6945,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z309,Z3546,Z309,Z309⟩,⟨Z1152,Z4935,Z1152,Z1152⟩,⟨Z1773,(R (R Z5758 u60 60) u124 124),Z1773,Z1773⟩,⟨Z2575,Z7215,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z449 65),Z3721,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1261,(R (R (R Z5112 u60 60) u78 78) u124 124),Z1261,Z1261⟩,⟨Z1979,Z6318,Z1979,Z1979⟩,⟨Z2827,Z7479,Z2827,Z2827⟩⟩,⟨⟨(R u16 Z732 16),(R Z4146 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R u92 Z1462 92) u124 124),Z5271,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2178,Z6662,Z2178,Z2178⟩,⟨(R u107 Z3044 107),(R Z7699 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3169,(R Z7785 u94 94),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4372,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1514 u94 94),Z5435,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2228 107),(R Z6784 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u84 Z187 84),Z3372,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1089,(R (R Z4823 u60 60) u124 124),Z1089,Z1089⟩,⟨Z1610,Z5575,Z1610,Z1610⟩,⟨(R u49 Z2490 49),(R Z7002 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z346,Z3594,Z346,Z346⟩,⟨Z1180,Z5014,Z1180,Z1180⟩,⟨Z1850,(R (R Z5861 u60 60) u124 124),Z1850,Z1850⟩,⟨(R (R Z2675 u120 120) u124 124),Z7272,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z507 u78 78),Z3826,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1314,(R Z5149 u78 78),Z1314,Z1314⟩,⟨Z2020,Z6426,Z2020,Z2020⟩,⟨(R u56 Z2853 56),(R Z7599 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3205,Z7827,(R u1 Z41 1)⟩,⟨Z926,Z4584,Z926,Z926⟩,⟨Z1531,(R (R Z5478 u60 60) u124 124),Z1531,Z1531⟩,⟨(R u107 Z2272 107),(R Z6854 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3452,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1106,Z4857,Z1106,Z1106⟩,⟨Z1627,(R (R Z5635 u60 60) u124 124),Z1627,Z1627⟩,⟨(R u113 Z2515 113),Z7069,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z366,Z3632,Z366,Z366⟩,⟨Z1196,(R Z5058 u78 78),Z1196,Z1196⟩,⟨Z1887,Z6118,Z1887,Z1887⟩,⟨Z2731,Z7415,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z556 107),Z3877,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1347 92),Z5209,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u56 Z2052 56),Z6518,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2946,(R Z7652 u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3242,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1016 84),Z4743,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1574,Z5515,Z1574,Z1574⟩,⟨(R u109 Z2317 109),Z6915,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z285,Z3503,Z285,Z285⟩,⟨Z1137,Z4903,Z1137,Z1137⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5714 u60 60) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z7189,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z395,Z3684,Z395,Z395⟩,⟨Z1230,(R Z5095 u78 78),Z1230,Z1230⟩,⟨Z1959,Z6210,Z1959,Z1959⟩,⟨(R Z2781 u120 120),Z7443,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4039 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1397,(R (R Z5244 u60 60) u124 124),Z1397,Z1397⟩,⟨(R u112 Z2090 112),(R Z6594 u94 94),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R Z2994 u124 124),Z7673,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u112 Z3300 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1034 84),(R (R Z4781 u60 60) u124 124),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1590,Z5540,Z1590,Z1590⟩,⟨(R u112 (R u109 Z2357 109) 112),(R Z6962 u94 94),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩⟩,⟨⟨Z323,Z3555,Z323,Z323⟩,⟨Z1156,Z4964,Z1156,Z1156⟩,⟨Z1779,(R (R Z5776 u60 60) u124 124),Z1779,Z1779⟩,⟨(R u113 Z2602 113),(R Z7229 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z471,Z3735,Z471,Z471⟩,⟨Z1279,(R Z5117 u78 78),Z1279,Z1279⟩,⟨Z1984,Z6334,Z1984,Z1984⟩,⟨Z2833,Z7485,Z2833,Z2833⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (R Z4177 u60 60) u78 78) u124 124),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1471,(R (R Z5282 u60 60) u124 124),Z1471,Z1471⟩,⟨Z2201,Z6682,Z2201,Z2201⟩,⟨(R u45 Z3115 45),(R Z7704 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 Z3134 109),(R Z7772 u94 94),(R u1 Z7 1)⟩,⟨(R u16 Z779 16),(R Z4188 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1490,(R (R Z5310 u60 60) u124 124),Z1490,Z1490⟩,⟨Z2206,Z6705,Z2206,Z2206⟩⟩,⟨⟨(R u84 Z173 84),Z3320,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1063,Z4801,Z1063,Z1063⟩,⟨Z1596,Z5549,Z1596,Z1596⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6968,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z330,Z3564,Z330,Z330⟩,⟨Z1163,Z4977,Z1163,Z1163⟩,⟨(R u43 Z1789 43),(R (R Z5814 u60 60) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z7246,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z480,Z3767,Z480,Z480⟩,⟨Z1292,(R Z5127 u78 78),Z1292,Z1292⟩,⟨Z1989,Z6358,Z1989,Z1989⟩,⟨(R Z2838 u120 120),(R Z7536 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3180,(R Z7792 u94 94),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4460 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1520,(R (R Z5451 u60 60) u124 124),Z1520,Z1520⟩,⟨(R u107 Z2234 107),(R Z6809 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u1 Z201 1),Z3388,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1095,Z4831,Z1095,Z1095⟩,⟨Z1615,Z5587,Z1615,Z1615⟩,⟨(R u49 Z2500 49),(R Z7007 u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z351,Z3602,Z351,Z351⟩,⟨Z1185,(R (R Z5026 u60 60) u124 124),Z1185,Z1185⟩,⟨Z1862,Z6006,Z1862,Z1862⟩,⟨(R u49 Z2693 49),Z7280,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3842,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1325,(R Z5156 u78 78),Z1325,Z1325⟩,⟨Z2032,Z6446,Z2032,Z2032⟩,⟨(R u56 Z2860 56),(R Z7604 u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3210 u94 94),Z7841,(R u65 Z63 65)⟩,⟨(R Z958 u20 20),Z4644,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1536,(R (R Z5491 u60 60) u124 124),Z1536,Z1536⟩,⟨(R u45 Z2299 45),Z6869,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z262,Z3464,Z262,Z262⟩,⟨Z1111,(R (R Z4865 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1640,(R (R Z5660 u60 60) u124 124),Z1640,Z1640⟩,⟨(R u113 Z2520 113),Z7103,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3653,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1204,(R Z5066 u78 78),Z1204,Z1204⟩,⟨Z1913,Z6150,Z1913,Z1913⟩,⟨(R u56 Z2749 56),Z7422,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z589 u28 28),Z3882,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1360,Z5221,Z1360,Z1360⟩,⟨Z2062,(R Z6570 u94 94),Z2062,Z2062⟩,⟨(R Z2967 u60 60),(R Z7657 u94 94),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3260 u111 111),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R Z4754 u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1579,Z5524,Z1579,Z1579⟩,⟨(R u109 Z2326 109),(R Z6937 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3521,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1145 u94 94),(R Z4912 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1746,(R (R Z5729 u60 60) u124 124),Z1746,Z1746⟩,⟨(R u113 Z2553 113),Z7198,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3710,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1239 84),(R Z5102 u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1967,Z6226,Z1967,Z1967⟩,⟨(R Z2786 u120 120),(R Z7458 u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z679,(R (R Z4109 u60 60) u124 124),Z679,Z679⟩,⟨(R u92 (R u84 Z1444 84) 92),Z5258,(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6610,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,Z7678,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3143 109),(R Z7776 u94 94),(R u1 Z12 1)⟩,⟨(R u16 Z785 16),Z4246,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1504,Z5421,Z1504,Z1504⟩,⟨(R u43 Z2214 43),Z6725,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u84 Z179 84),Z3326,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1068,(R (R Z4810 u60 60) u124 124),Z1068,Z1068⟩,⟨Z1602,(R (R Z5563 u60 60) u124 124),Z1602,Z1602⟩,⟨(R u112 Z2475 112),Z6977,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z334,Z3574,Z334,Z334⟩,⟨Z1167,Z4992,Z1167,Z1167⟩,⟨(R u107 Z1828 107),(R (R Z5835 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R Z7260 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z488,Z3774,Z488,Z488⟩,⟨Z1302,(R Z5138 u78 78),Z1302,Z1302⟩,⟨Z1993,Z6390,Z1993,Z1993⟩,⟨(R u56 Z2845 56),Z7572,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3184,Z7800,(R u65 Z32 65)⟩,⟨(R Z906 u20 20),(R (R Z4541 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1524,Z5457,Z1524,Z1524⟩,⟨(R (R u107 Z2241 107) u111 111),Z6823,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R u65 Z221 65),Z3418,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1099,Z4842,Z1099,Z1099⟩,⟨Z1619,Z5608,Z1619,Z1619⟩,⟨(R u113 Z2508 113),Z7023,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z356,Z3609,Z356,Z356⟩,⟨Z1189,(R (R Z5039 u60 60) u124 124),Z1189,Z1189⟩,⟨Z1876,Z6042,Z1876,Z1876⟩,⟨(R u113 Z2713 113),Z7289,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3861,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1330 u28 28),(R Z5170 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2043 u111 111),(R Z6497 u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2893,Z7619,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3234,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z967 84),(R (R Z4722 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1540,(R (R Z5506 u60 60) u124 124),Z1540,Z1540⟩,⟨(R u45 Z2309 45),Z6873,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z268,Z3491,Z268,Z268⟩,⟨Z1115,(R (R Z4880 u60 60) u124 124),Z1115,Z1115⟩,⟨(R u92 Z1656 92),(R (R Z5677 u60 60) u124 124),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2524 49),(R Z7141 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z382,Z3672,Z382,Z382⟩,⟨(R u56 Z1211 56),(R Z5088 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z1931 109),Z6166,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2768,Z7429,Z2768,Z2768⟩⟩,⟨⟨(R Z613 u80 80),Z3886,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1383 u28 28),Z5225,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u112 Z2077 112),(R Z6581 u94 94),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2978,Z7661,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3264,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1027 84),(R Z4759 u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1583,Z5530,Z1583,Z1583⟩,⟨(R u45 Z2334 45),Z6942,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3540,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1149,Z4922,Z1149,Z1149⟩,⟨Z1768,(R (R Z5751 u60 60) u124 124),Z1768,Z1768⟩,⟨(R u113 Z2557 113),Z7209,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3716,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1254,(R Z5107 u78 78),Z1254,Z1254⟩,⟨Z1973,Z6302,Z1973,Z1973⟩,⟨(R u56 Z2797 56),Z7467,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z688,Z4116,Z688,Z688⟩,⟨(R u92 Z1451 92),Z5268,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2175,Z6642,Z2175,Z2175⟩,⟨(R u107 Z3037 107),Z7684,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3151 109),(R Z7782 u94 94),(R u65 Z19 65)⟩,⟨(R u16 Z794 16),(R (R Z4360 u60 60) u124 124),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1509,Z5430,Z1509,Z1509⟩,⟨(R u43 Z2224 43),Z6758,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u84 Z184 84),Z3351,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1077,Z4814,Z1077,Z1077⟩,⟨Z1606,Z5570,Z1606,Z1606⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z6981,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z341,Z3589,Z341,Z341⟩,⟨Z1177,(R (R Z5009 u60 60) u124 124),Z1177,Z1177⟩,⟨Z1841,(R (R Z5851 u60 60) u124 124),Z1841,Z1841⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7264 u94 94),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z501,Z3813,Z501,Z501⟩,⟨Z1307,(R Z5146 u78 78),Z1307,Z1307⟩,⟨Z2006,(R Z6414 u94 94),Z2006,Z2006⟩,⟨(R u56 Z2850 56),(R Z7579 u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3195,Z7814,(R u1 Z38 1)⟩,⟨(R u84 Z921 84),Z4562,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1528,Z5463,Z1528,Z1528⟩,⟨(R u43 Z2251 43),(R Z6850 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3437,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1103,Z4851,Z1103,Z1103⟩,⟨Z1623,Z5615,Z1623,Z1623⟩,⟨(R u113 Z2512 113),Z7033,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3618,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1193,(R (R Z5054 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1884,Z6102,Z1884,Z1884⟩,⟨(R u113 Z2720 113),Z7411,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3874,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1337 92),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2048 u111 111),Z6506,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u113 Z2928 113),Z7629,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3238,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z971 84),(R Z4733 u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1545,Z5510,Z1545,Z1545⟩,⟨(R u109 Z2314 109),(R Z6892 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z276,Z3498,Z276,Z276⟩,⟨Z1128,(R (R Z4891 u60 60) u124 124),Z1128,Z1128⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z5705 u60 60) u124 124),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2529 49),Z7149,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z389,Z3680,Z389,Z389⟩,⟨(R Z1222 u20 20),(R Z5092 u78 78),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1953,Z6190,Z1953,Z1953⟩,⟨Z2778,(R Z7435 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u45 Z634 45),Z4012,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1389 92),Z5237,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u112 Z2084 112),(R Z6589 u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2991,Z7666,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z141,(R u56 Z3279 56),Z141,Z141⟩,⟨(R u84 Z1031 84),Z4771,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1587,Z5535,Z1587,Z1587⟩,⟨(R u45 Z2338 45),(R Z6950 u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z310,Z3547,Z310,Z310⟩,⟨Z1153,Z4952,Z1153,Z1153⟩,⟨Z1774,(R (R Z5765 u60 60) u124 124),Z1774,Z1774⟩,⟨(R u49 Z2576 49),(R Z7218 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z455,Z3722,Z455,Z455⟩,⟨Z1275,(R Z5113 u78 78),Z1275,Z1275⟩,⟨Z1981,Z6322,Z1981,Z1981⟩,⟨Z2828,Z7482,Z2828,Z2828⟩⟩,⟨⟨Z750,(R Z4150 u78 78),Z750,Z750⟩,⟨Z1466,(R (R Z5274 u60 60) u124 124),Z1466,Z1466⟩,⟨Z2180,Z6666,Z2180,Z2180⟩,⟨(R Z3047 u124 124),(R Z7701 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3171,(R Z7786 u94 94),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4378,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1515 u94 94),(R (R Z5440 u60 60) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2229 107),Z6787,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z189,Z3375,Z189,Z189⟩,⟨Z1090,Z4824,Z1090,Z1090⟩,⟨Z1611,Z5576,Z1611,Z1611⟩,⟨(R u49 Z2491 49),(R Z7003 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z347,Z3595,Z347,Z347⟩,⟨Z1181,Z5015,Z1181,Z1181⟩,⟨Z1853,(R (R Z5872 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2681,Z7275,Z2681,Z2681⟩⟩,⟨⟨(R Z508 u78 78),Z3827,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1315,(R Z5150 u78 78),Z1315,Z1315⟩,⟨Z2021,Z6430,Z2021,Z2021⟩,⟨(R u56 Z2855 56),(R Z7600 u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3206 u94 94),Z7829,(R u1 Z43 1)⟩,⟨Z927,Z4586,Z927,Z927⟩,⟨Z1532,Z5481,Z1532,Z1532⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6857,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3455,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1107,Z4858,Z1107,Z1107⟩,⟨(R u16 Z1628 16),(R (R Z5640 u60 60) u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2516 113),(R Z7073 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3633,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1198,(R Z5059 u78 78),Z1198,Z1198⟩,⟨Z1888,Z6126,Z1888,Z1888⟩,⟨Z2734,Z7417,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z557 107),Z3878,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1348 92),Z5214,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u56 Z2055 56),Z6522,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2956,(R Z7653 u94 94),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3244,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R Z4748 u60 60) u124 124),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1575,(R (R Z5518 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2322 109),Z6916,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z286,Z3505,Z286,Z286⟩,⟨Z1140,(R Z4904 u78 78),Z1140,Z1140⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5715,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z7190,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3686,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1232 84),(R Z5096 u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1962,Z6214,Z1962,Z1962⟩,⟨(R Z2782 u120 120),(R Z7453 u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4040 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1412,Z5247,Z1412,Z1412⟩,⟨(R u112 Z2093 112),(R Z6595 u94 94),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R Z2995 u124 124),Z7674,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u112 Z3306 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u92 (R u84 Z1035 84) 92),Z4782,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1591,Z5541,Z1591,Z1591⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6963,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩⟩,⟨⟨Z325,Z3557,Z325,Z325⟩,⟨Z1157,Z4967,Z1157,Z1157⟩,⟨Z1780,(R (R Z5786 u60 60) u124 124),Z1780,Z1780⟩,⟨(R u113 Z2603 113),Z7230,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z472,Z3739,Z472,Z472⟩,⟨Z1281,(R Z5119 u78 78),Z1281,Z1281⟩,⟨Z1985,Z6338,Z1985,Z1985⟩,⟨(R Z2834 u120 120),Z7487,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (R Z4178 u60 60) u78 78) u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1477,(R (R Z5289 u60 60) u124 124),Z1477,Z1477⟩,⟨Z2202,Z6690,Z2202,Z2202⟩,⟨(R u45 Z3117 45),Z7708,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3137 109),(R Z7773 u94 94),(R u1 Z8 1)⟩,⟨(R u16 Z780 16),Z4216,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1491,(R (R Z5311 u60 60) u124 124),Z1491,Z1491⟩,⟨(R u43 Z2211 43),Z6706,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z174,Z3322,Z174,Z174⟩,⟨Z1064,Z4802,Z1064,Z1064⟩,⟨Z1599,(R (R Z5556 u60 60) u124 124),Z1599,Z1599⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6970,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z331,Z3566,Z331,Z331⟩,⟨Z1164,Z4981,Z1164,Z1164⟩,⟨(R u43 Z1792 43),(R (R Z5815 u60 60) u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2614 113),(R Z7257 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z483,Z3769,Z483,Z483⟩,⟨Z1293,(R Z5128 u78 78),Z1293,Z1293⟩,⟨Z1990,(R Z6366 u94 94),Z1990,Z1990⟩,⟨(R u56 Z2841 56),(R Z7538 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3181,(R Z7793 u94 94),(R u65 Z29 65)⟩,⟨Z883,(R (R Z4502 u60 60) u124 124),Z883,Z883⟩,⟨Z1521,Z5452,Z1521,Z1521⟩,⟨(R u107 Z2238 107),Z6812,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3412,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1096,(R (R Z4835 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1616,(R (R Z5595 u60 60) u124 124),Z1616,Z1616⟩,⟨(R u49 Z2505 49),(R Z7008 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z353,Z3603,Z353,Z353⟩,⟨Z1186,Z5027,Z1186,Z1186⟩,⟨Z1866,Z6014,Z1866,Z1866⟩,⟨(R u49 Z2694 49),Z7281,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3847,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1326,(R Z5157 u78 78),Z1326,Z1326⟩,⟨Z2035,(R Z6457 u94 94),Z2035,Z2035⟩,⟨(R u56 Z2864 56),Z7608,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3211,Z7843,(R u65 Z64 65)⟩,⟨(R Z959 u20 20),(R (R Z4664 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1537,Z5492,Z1537,Z1537⟩,⟨(R u45 Z2300 45),Z6870,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z263,Z3465,Z263,Z263⟩,⟨Z1112,Z4866,Z1112,Z1112⟩,⟨(R u16 Z1641 16),Z5662,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2521 113),(R Z7109 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z372,Z3654,Z372,Z372⟩,⟨(R u56 Z1205 56),(R Z5067 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z1918 109),Z6154,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2750 56),(R Z7425 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u92 Z594 92),Z3883,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1371,Z5222,Z1371,Z1371⟩,⟨(R u56 Z2065 56),(R Z6574 u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z2968 u60 60),(R Z7658 u94 94),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3261 u111 111),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R Z4756 u78 78),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1580,Z5525,Z1580,Z1580⟩,⟨(R u109 Z2327 109),Z6938,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z296,Z3522,Z296,Z296⟩,⟨(R Z1146 u94 94),(R Z4913 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1754,(R (R Z5735 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z7199,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z406,Z3712,Z406,Z406⟩,⟨Z1241,(R Z5103 u78 78),Z1241,Z1241⟩,⟨Z1968,Z6230,Z1968,Z1968⟩,⟨Z2787,(R Z7459 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4110 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u92 Z1445 92),(R (R Z5265 u60 60) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6618,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3015 43),Z7679,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 Z3145 109),(R Z7777 u94 94),(R u1 Z14 1)⟩,⟨(R u16 Z788 16),Z4248,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1505,Z5423,Z1505,Z1505⟩,⟨(R u43 Z2216 43),(R Z6739 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z180,Z3328,Z180,Z180⟩,⟨Z1070,Z4811,Z1070,Z1070⟩,⟨Z1603,Z5564,Z1603,Z1603⟩,⟨(R u112 Z2478 112),Z6978,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z335,Z3575,Z335,Z335⟩,⟨Z1172,(R (R Z4999 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u107 Z1830 107),(R (R Z5836 u60 60) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,(R Z7261 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z489,Z3794,Z489,Z489⟩,⟨Z1304,(R Z5140 u78 78),Z1304,Z1304⟩,⟨Z1994,Z6394,Z1994,Z1994⟩,⟨(R u56 Z2846 56),Z7573,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3185,Z7805,(R u65 Z34 65)⟩,⟨(R Z907 u20 20),(R (R Z4542 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1525,Z5458,Z1525,Z1525⟩,⟨Z2242,(R Z6830 u94 94),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z225 65),Z3432,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1100,(R (R Z4846 u60 60) u124 124),Z1100,Z1100⟩,⟨Z1620,Z5609,Z1620,Z1620⟩,⟨(R u113 Z2509 113),Z7024,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3613,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1190,Z5040,Z1190,Z1190⟩,⟨Z1877,Z6050,Z1877,Z1877⟩,⟨(R u113 Z2714 113),Z7291,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3866,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1333 u28 28),(R (R (R Z5175 u60 60) u78 78) u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2044 u111 111),(R Z6498 u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u49 Z2902 49),Z7623,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3235,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z968 84),(R (R Z4724 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1541,(R (R Z5507 u60 60) u124 124),Z1541,Z1541⟩,⟨(R u45 Z2310 45),Z6886,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z270,Z3493,Z270,Z270⟩,⟨Z1124,Z4881,Z1124,Z1124⟩,⟨(R u92 Z1658 92),(R (R Z5684 u60 60) u124 124),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u49 Z2525 49),(R Z7142 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z383,Z3674,Z383,Z383⟩,⟨(R u56 Z1216 56),(R Z5089 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1939,Z6174,Z1939,Z1939⟩,⟨Z2769,Z7430,Z2769,Z2769⟩⟩,⟨⟨Z618,Z3976,Z618,Z618⟩,⟨(R Z1385 u28 28),(R (R Z5232 u60 60) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2079,(R Z6582 u94 94),Z2079,Z2079⟩,⟨Z2979,Z7663,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u56 Z3266 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1028 84),(R Z4761 u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1584,Z5532,Z1584,Z1584⟩,⟨(R u45 Z2335 45),Z6943,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z300,Z3543,Z300,Z300⟩,⟨Z1150,Z4927,Z1150,Z1150⟩,⟨Z1770,Z5753,Z1770,Z1770⟩,⟨(R u113 Z2558 113),Z7212,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3718,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1255,(R Z5108 u78 78),Z1255,Z1255⟩,⟨Z1975,Z6306,Z1975,Z1975⟩,⟨Z2804,Z7473,Z2804,Z2804⟩⟩,⟨⟨Z696,(R Z4124 u78 78),Z696,Z696⟩,⟨(R u92 (R u84 Z1453 84) 92),Z5269,(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨Z2176,Z6654,Z2176,Z2176⟩,⟨(R u107 Z3041 107),Z7686,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3153,(R Z7783 u94 94),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4364,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1510,Z5432,Z1510,Z1510⟩,⟨(R u43 Z2225 43),Z6780,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z185,Z3357,Z185,Z185⟩,⟨Z1082,Z4815,Z1082,Z1082⟩,⟨Z1608,Z5571,Z1608,Z1608⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R Z6983 u94 94),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z343,Z3591,Z343,Z343⟩,⟨Z1178,Z5010,Z1178,Z1178⟩,⟨Z1844,Z5852,Z1844,Z1844⟩,⟨(R u84 Z2664 84),Z7269,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z505,Z3817,Z505,Z505⟩,⟨Z1312,(R Z5147 u78 78),Z1312,Z1312⟩,⟨Z2017,Z6418,Z2017,Z2017⟩,⟨(R u56 Z2851 56),Z7584,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3198,Z7816,(R u1 Z39 1)⟩,⟨(R u84 Z922 84),(R (R Z4578 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1529,Z5465,Z1529,Z1529⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6851 u94 94),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨(R u65 Z232 65),Z3439,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1104,Z4852,Z1104,Z1104⟩,⟨Z1624,(R (R Z5622 u60 60) u124 124),Z1624,Z1624⟩,⟨(R u113 Z2513 113),Z7036,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3619,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1194,(R (R Z5055 u60 60) u124 124),Z1194,Z1194⟩,⟨Z1885,Z6110,Z1885,Z1885⟩,⟨(R u113 Z2725 113),Z7412,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3875,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1341,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1341,Z1341⟩,⟨Z2049,Z6510,Z2049,Z2049⟩,⟨(R u113 Z2934 113),Z7631,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z87,Z3239,Z87,Z87⟩,⟨(R u84 Z972 84),Z4736,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1572,Z5513,Z1572,Z1572⟩,⟨(R u109 Z2315 109),(R Z6908 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z277,Z3500,Z277,Z277⟩,⟨Z1131,(R (R Z4901 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5706 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z7160,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z391,Z3682,Z391,Z391⟩,⟨(R u84 Z1228 84),(R Z5093 u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1955,(R Z6198 u94 94),Z1955,Z1955⟩,⟨Z2779,Z7438,Z2779,Z2779⟩⟩,⟨⟨(R u109 Z657 109),Z4020,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1390 92),Z5239,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u112 Z2086 112),(R Z6590 u94 94),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2992,Z7669,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z159,(R u112 Z3293 112),Z159,Z159⟩,⟨(R u92 (R u84 Z1032 84) 92),Z4773,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1588,Z5536,Z1588,Z1588⟩,⟨(R u45 Z2339 45),Z6959,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z320,Z3550,Z320,Z320⟩,⟨Z1154,Z4953,Z1154,Z1154⟩,⟨Z1775,Z5766,Z1775,Z1775⟩,⟨(R u49 Z2579 49),Z7224,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,Z3724,Z459,Z459⟩,⟨Z1276,(R Z5114 u78 78),Z1276,Z1276⟩,⟨Z1982,Z6326,Z1982,Z1982⟩,⟨Z2830,Z7483,Z2830,Z2830⟩⟩,⟨⟨Z764,(R Z4152 u78 78),Z764,Z764⟩,⟨Z1467,Z5275,Z1467,Z1467⟩,⟨Z2196,Z6674,Z2196,Z2196⟩,⟨Z3105,(R Z7702 u94 94),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3173,(R Z7787 u94 94),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4412 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1516 u94 94),Z5441,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2230 107),Z6789,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z194,Z3376,Z194,Z194⟩,⟨Z1091,Z4827,Z1091,Z1091⟩,⟨Z1612,(R (R Z5584 u60 60) u124 124),Z1612,Z1612⟩,⟨(R u49 Z2495 49),(R Z7004 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z348,Z3596,Z348,Z348⟩,⟨Z1182,(R (R Z5018 u60 60) u124 124),Z1182,Z1182⟩,⟨Z1856,Z5978,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z7276,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z509,Z3829,Z509,Z509⟩,⟨Z1316,(R Z5151 u78 78),Z1316,Z1316⟩,⟨Z2025,Z6434,Z2025,Z2025⟩,⟨(R u56 Z2856 56),(R Z7601 u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3207 u94 94),Z7833,(R u1 Z44 1)⟩,⟨Z934,(R (R Z4612 u60 60) u124 124),Z934,Z934⟩,⟨Z1533,(R (R Z5485 u60 60) u124 124),Z1533,Z1533⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6860,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z244,Z3456,Z244,Z244⟩,⟨Z1108,Z4859,Z1108,Z1108⟩,⟨Z1629,(R (R Z5650 u60 60) u124 124),Z1629,Z1629⟩,⟨(R u113 Z2517 113),Z7078,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3635,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1199,(R Z5063 u78 78),Z1199,Z1199⟩,⟨Z1889,(R Z6134 u94 94),Z1889,Z1889⟩,⟨(R u56 Z2736 56),Z7418,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u107 Z558 107),Z3879,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1349 92),Z5215,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2056,Z6526,Z2056,Z2056⟩,⟨Z2963,(R Z7654 u94 94),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3246,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1018 84),Z4749,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1576,Z5519,Z1576,Z1576⟩,⟨(R u109 Z2323 109),Z6933,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z289,Z3506,Z289,Z289⟩,⟨(R Z1142 u94 94),(R Z4906 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5716,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z7191,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3688,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u84 Z1233 84),(R (R (R Z5099 u60 60) u78 78) u124 124),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1964,Z6218,Z1964,Z1964⟩,⟨(R Z2783 u120 120),(R Z7455 u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u109 Z664 109),Z4044,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1440 92),Z5248,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2098 u120 120),(R Z6597 u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2996 u124 124),Z7675,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z3312 u120 120) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1038 84),Z4783,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1592,Z5543,Z1592,Z1592⟩,⟨(R u109 Z2360 109),Z6965,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z326,Z3559,Z326,Z326⟩,⟨Z1159,Z4968,Z1159,Z1159⟩,⟨Z1781,(R (R Z5787 u60 60) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2604 113),Z7236,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z475,Z3756,Z475,Z475⟩,⟨Z1283,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1283,Z1283⟩,⟨Z1986,Z6342,Z1986,Z1986⟩,⟨(R Z2835 u120 120),Z7488,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (R Z4179 u60 60) u78 78) u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1487,Z5290,Z1487,Z1487⟩,⟨Z2203,Z6694,Z2203,Z2203⟩,⟨(R u45 Z3119 45),Z7732,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32356 ok32356)
