import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s33537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 1153022668266995760) (lf 57349)) (node (lf 26940786663433) (lf 864793393975787578) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015642808479) (lf 7527091324072197799966) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990885) (lf 1062924286097981448) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3359055) (lf 8707908142365311565886) (lf 110511187370117)) (node (lf 59926672416781) (lf 927825095786348568) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 9150449844055423057960) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016041) (lf 90163980304396) (lf 16712016041) (lf 16712016041))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 1116998270368809024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858300559) (lf 9371765740242601426990) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753327947984) (lf 78069352497166) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1802388) (lf 819744752982736926) (lf 1802388) (lf 1802388)) (node (lf 16711622809) (lf 7822239225953552613400) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002143725928598) (lf 954868682440998976) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816755) (lf 1153012772662280230) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1597587) (lf 3326245) (lf 1062977062656868400) (lf 1597587)) (node (lf 101716168335525) (lf 927848738507571264) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362575929) (lf 864777998195752990) (lf 4362575929) (lf 4362575929)) (node (lf 7047258181) (lf 8560036922513145774088) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 86871083286558) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311039013001) (lf 9150368781461153497132) (lf 119311039013001) (lf 119311039013001)) (node (lf 15772246187) (lf 828755793682972684) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220741) (lf 102264245608506) (lf 1220741) (lf 1220741)) (node (lf 1499191) (lf 116557897236564) (lf 1499191) (lf 1499191)) (node (lf 114912858316945) (lf 9150512897748741242926) (lf 114912858316945) (lf 114912858316945)) (node (lf 136905641320661) (lf 81367887380500) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 303139) (lf 819747502097350696) (lf 303139) (lf 303139)) (node (lf 102816351084699) (lf 864774699660869656) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 9150512914241415659596) (lf 14564270233) (lf 14564270233)) (node (lf 14093889002893577470014) (lf 1098969576328626214) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 13221666949) (lf 3244337) (lf 1153022668267028536) (lf 13221666949)) (node (lf 32438747504683) (lf 927853686511222860) (lf 32438747504683) (lf 32438747504683)) (node (lf 565315) (lf 954849990743326750) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1044909887320358920) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 3228009) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 900814493138354220) (lf 131403384971431) (lf 131403384971431)) (node (lf 8634004080183119200394) (lf 837764097012875308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438094895) (lf 129749620228108) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1253401) (lf 13087408252) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 6346436649659320827928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 9371900852629469298742) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 828752495148138532) (lf 17114783975) (lf 17114783975))) (node (node (lf 11342749829) (lf 900827139401121836) (lf 11342749829) (lf 11342749829)) (node (lf 35738356211759) (lf 9150539907251877609496) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056415) (lf 14965768204) (lf 2056415) (lf 2056415)) (node (lf 70927023841401) (lf 93462515286058) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1122313) (lf 3375425) (lf 1153029265336860732) (lf 1122313)) (node (lf 1417261) (lf 1144030864524427348) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 6715398561528040243240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1071931485487333384) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737416605737) (lf 918834389206007862) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306960662733) (lf 918828890305691692) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203773255855) (lf 140746078781452) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1269787) (lf 900827138058944536) (lf 1269787) (lf 1269787)) (node (lf 11511308769138242404392) (lf 7822194189957278826520) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 974919) (lf 9372062984415078187066) (lf 974919) (lf 974919)) (node (lf 136905641238745) (lf 8707718976887310499876) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 127004935774343) (lf 954870335063883822) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115691405495) (lf 7084324430306089467934) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 936849883133509688) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 1098971775351881770) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 127550328635440) (lf 1106053)) (node (lf 57727112241161) (lf 927848738104918074) (lf 57727112241161) (lf 57727112241161)) (node (lf 7084410014100092207262) (lf 9371765731446508404766) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887))) (node (node (lf 110512261243017) (lf 3539279) (lf 9003074065242245660740) (lf 110512261243017)) (node (lf 59927477723149) (lf 1143997877900525592) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135164195684672269221896) (lf 9150503887250951602216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 1044925280483049484) (lf 1925227) (lf 1925227))) (node (node (lf 1243039678052057092) (lf 107212585435160) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12013838485) (lf 927851484065415240) (lf 12013838485) (lf 12013838485)) (node (lf 8191291231262545068174) (lf 9371783754641110941742) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 936826793187835918) (lf 16577896691) (lf 16577896691))) (node (node (lf 4228112399) (lf 878307491057238046) (lf 4228112399) (lf 4228112399)) (node (lf 136901614182553) (lf 7084387477402337886232) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120901717) (lf 1144019866925105216) (lf 8120901717) (lf 8120901717)) (node (lf 16846250171) (lf 7010591501604692099110) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 1153051255569743920) (lf 1409359877)) (node (lf 128105521160359) (lf 1116999922857476160) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362543153) (lf 9150485867354883948574) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 765686706665242632) (lf 7315693605) (lf 7315693605))) (node (node (lf 1206988890263601156) (lf 3375457) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61027123601455) (lf 864783497096069160) (lf 61027123601455) (lf 61027123601455)) (node (lf 7969930299079227113608) (lf 7084369473998944649260) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792233005) (lf 936842186350477324) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691192343) (lf 107215269789760) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 139647641436284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432137) (lf 1116988373421981742) (lf 14027432137) (lf 14027432137)) (node (lf 1117027414004498644) (lf 1153002877057728532) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1351843) (lf 878307491728326696) (lf 1351843) (lf 1351843)) (node (lf 1126004372998013082) (lf 7822320290746845429784) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 1117004866096398412) (lf 1007709) (lf 1007709)) (node (lf 141304358985975) (lf 8781505954281794551846) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 2617319431) (lf 3227955) (lf 9445615772429915291704) (lf 2617319431)) (node (lf 102816082665643) (lf 1117004870861127756) (lf 102816082665643) (lf 102816082665643)) (node (lf 1630403) (lf 1144001175227432990) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 801715504489578504) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387271) (lf 3195245) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105872015) (lf 1116987275252531244) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710789) (lf 7600923344060025405484) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538181550126) (lf 97860561813516) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3825410069) (lf 878288798956634136) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 7527028270378879615000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237781) (lf 9150449853951027707962) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 936838887815643172) (lf 2039929) (lf 2039929))) (node (node (lf 15369281669) (lf 1116987276527599660) (lf 15369281669) (lf 15369281669)) (node (lf 69823350956079) (lf 9372062965723380514840) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728667) (lf 1071979316391034894) (lf 1728667) (lf 1728667)) (node (lf 70927023808577) (lf 1044928579018031146) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740205152083657170950) (lf 3547567) (lf 1062977062656868412) (lf 9740205152083657170950)) (node (lf 59926672416811) (lf 1144050657881211000) (lf 59926672416811) (lf 59926672416811)) (node (lf 98531217785703672605851654) (lf 783718702461075496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 747675606019325964) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114908697059465) (lf 3219847) (lf 114908697059465) (lf 114908697059465)) (node (lf 1369129474381430824) (lf 1144014370574942262) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1062970472298815690) (lf 927836089560449068) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040960209) (lf 1062963868517138444) (lf 16040960209) (lf 16040960209))) (node (node (lf 1269899) (lf 927848735823216664) (lf 1269899) (lf 1269899)) (node (lf 16711622839) (lf 6715398552731947221016) (lf 16711622839) (lf 16711622839)) (node (lf 1777875) (lf 7822320312737077985344) (lf 1777875) (lf 1777875)) (node (lf 9445854497302812360920) (lf 765703200144965670) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 127005875298439) (lf 107214061666350) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691372719) (lf 7822194193255813709854) (lf 106115691372719) (lf 106115691372719)) (node (lf 2089183) (lf 122609505796156) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 8560172049193664806954) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 140746078781488) (lf 1597573)) (node (lf 31338833158153) (lf 107214866972730) (lf 31338833158153) (lf 31338833158153)) (node (lf 9371810785588483047582) (lf 9150422816960100646942) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925283) (lf 8560027915313891016712) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793297612932) (lf 3424597) (lf 9445831974898843418734) (lf 7379454317793297612932)) (node (lf 15839109290) (lf 819742003264143390) (lf 15839109290) (lf 15839109290)) (node (lf 110514274869385) (lf 9372062974519473537064) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960491) (lf 91262686642188) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220755) (lf 92369916657704) (lf 1220755) (lf 1220755)) (node (lf 16443187365) (lf 954875280852942924) (lf 16443187365) (lf 16443187365)) (node (lf 1712209) (lf 9150449847353957941294) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1152999578522845198) (lf 2007157) (lf 2007157))) (node (node (lf 999886538786652302) (lf 954870333990141982) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 33539064487979) (lf 9150422813661565763608) (lf 33539064487979) (lf 33539064487979)) (node (lf 729113) (lf 918844283468480584) (lf 729113) (lf 729113)) (node (lf 68727329366077) (lf 8707691956389057855526) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 1062947375842558002) (lf 2483134469)) (node (lf 128104447385737) (lf 1144021520621748288) (lf 128104447385737) (lf 128104447385737)) (node (lf 96718788228421268288241712) (lf 9150503881753393463326) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906709733) (lf 7674611221371986198536) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270128132100) (lf 3490145) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049810471) (lf 954855489643642920) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443753096) (lf 7822239236948668891180) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726093) (lf 1098971775351734284) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671562903) (lf 112163273441356) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091763) (lf 6862900447727854010392) (lf 105015777091763) (lf 105015777091763)) (node (lf 941365585509941392) (lf 9371783759039157452854) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800691) (lf 8560036937906308562980) (lf 8523800691) (lf 8523800691))) (node (node (lf 1351717) (lf 783720904101576748) (lf 1351717) (lf 1351717)) (node (lf 68723570860077) (lf 7822338305145354944536) (lf 68723570860077) (lf 68723570860077)) (node (lf 1007643) (lf 1144030862041382996) (lf 1007643) (lf 1007643)) (node (lf 140204578824383) (lf 8707745999584586399782) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 936853181466918972) (lf 11208302727)) (node (lf 129205167038635) (lf 1144026468625399884) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926681079912863791333380) (lf 7084324435803647606824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 7674674271766769500168) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198713999) (lf 3162479) (lf 113811198713999) (lf 113811198713999)) (node (lf 855780147877691534) (lf 864786795630952494) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551661581) (lf 9371810775139363586092) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 1062950674377408524) (lf 17114718439) (lf 17114718439))) (node (node (lf 84122774184073) (lf 878297595049787416) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023607) (lf 9371702677753190219800) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704470204565) (lf 9150485882748046737466) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 1153011673150652452) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811120685952419553314) (lf 1144008874291871788) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216705591) (lf 7084306415907579953182) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 122606552842276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8658067521) (lf 1153014971685535786) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 110510650499207) (lf 3293511) (lf 1099008059235991612) (lf 110510650499207)) (node (lf 33538124898317) (lf 756688309945958424) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503843527) (lf 7822239234749645635624) (lf 15503843527) (lf 15503843527)) (node (lf 15638257865) (lf 1071934784021839884) (lf 15638257865) (lf 15638257865))) (node (node (lf 13959831694) (lf 3441021) (lf 13959831694) (lf 13959831694)) (node (lf 11289920815357227327522) (lf 954865385248292922) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 61028331806791) (lf 1116987273910353964) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248919785) (lf 1153055653616320524) (lf 17248919785) (lf 17248919785))) (node (node (lf 12550660251) (lf 83571205496856) (lf 12550660251) (lf 12550660251)) (node (lf 101717107875993) (lf 7822203197156533583896) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777815) (lf 7822338327135587500096) (lf 1777815) (lf 1777815)) (node (lf 9445854497302006923448) (lf 91263492030502) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8486322021408760414342) (lf 878307492667850806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117039) (lf 6715398556030482104350) (lf 140200686117039) (lf 140200686117039)) (node (lf 843877) (lf 129757338239036) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 97860561813552) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1044942872669356080) (lf 1597575)) (node (lf 57728186064937) (lf 918839882200645667) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356228145) (lf 7527136360068471586846) (lf 35738356228145) (lf 35738356228145)) (node (lf 8929278100447367282850) (lf 6567788562548890320904) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 918821195066474526) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455598217) (lf 7084333445201925619756) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846282987) (lf 1071947978161569804) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253525) (lf 95667175841838) (lf 1253525) (lf 1253525)) (node (lf 134152768077988) (lf 954876380364570702) (lf 134152768077988) (lf 134152768077988)) (node (lf 5436448841) (lf 7822338317239982850094) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 738671706776043540) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140077751713934) (lf 1144021518340046878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550600218) (lf 7527136356769936703512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 9371873840927309676616) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672121417788) (lf 936839987327369254) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 936849882932019256) (lf 10000343173)) (node (lf 1044928033423917192) (lf 954873085252239432) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 140750441922744) (lf 9150512888952648220702) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443613413) (lf 74770817613832) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863667727) (lf 3228003) (lf 43433863667727) (lf 43433863667727)) (node (lf 61027123585039) (lf 783720902826508332) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772262603) (lf 7084387488397454164012) (lf 15772262603) (lf 15772262603)) (node (lf 15906480301) (lf 4026925068) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282159251) (lf 116561319952468) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 7822131139562495524888) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 7600959378354602573878) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 7010528450110397169700) (lf 16712130791) (lf 16712130791))) (node (node (lf 10773348923200854310916) (lf 878304193461829676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356244535) (lf 7822347312344609701912) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 122606552645644) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 9445669805729839185958) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 1044942872669356092) (lf 13355835527)) (node (lf 8633913991695816810658) (lf 113262784905294) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 117111747289221) (lf 7822194198753371848744) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 882780298319200264) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955783) (lf 3309941) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176664227982) (lf 95667176308782) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323595) (lf 9150485875051465343020) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114718383) (lf 127550328635404) (lf 17114718383) (lf 17114718383))) (node (node (lf 972878684850667668) (lf 878304192119652376) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953443865) (lf 7084324427007554584600) (lf 35737953443865) (lf 35737953443865)) (node (lf 9002984002601856041108) (lf 9371864826031473524794) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445950812216) (lf 1044925280483246116) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 96218610196615) (lf 878307492130979886) (lf 96218610196615) (lf 96218610196615)) (node (lf 34638307647519) (lf 9371702681051725103134) (lf 34638307647519) (lf 34638307647519)) (node (lf 1024093) (lf 14160461872) (lf 1024093) (lf 1024093)) (node (lf 17249067201) (lf 936842186350624810) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 84122371432581) (lf 3457353) (lf 1153055653616320572) (lf 84122371432581)) (node (lf 26941055082509) (lf 837753103238774808) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 7379562412976084877352) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 81367887151116) (lf 15638241481) (lf 15638241481))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 900825488254632000) (lf 16308953267) (lf 16308953267)) (node (lf 12322785372643846045710) (lf 7084369475098456277038) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140753462198504) (lf 7010510423617259749390) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14765211796) (lf 1144021517937393688) (lf 14765211796) (lf 14765211796)) (node (lf 12953526425) (lf 6863008534118911098904) (lf 12953526425) (lf 12953526425)) (node (lf 1826967) (lf 9150512907644345892928) (lf 1826967) (lf 1826967)) (node (lf 8389615675) (lf 1044926379994775590) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338833174565) (lf 954870335600754742) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200551866551) (lf 9150368773764572102686) (lf 140200551866551) (lf 140200551866551)) (node (lf 942187) (lf 1071979319612260414) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 936849882931986480) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3293455) (lf 104457765879856) (lf 90117)) (node (lf 57727649128487) (lf 878307492936286266) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551833775) (lf 7822239229252087496734) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876163) (lf 639585917903945736) (lf 1876163) (lf 1876163))) (node (node (lf 92919001391241) (lf 3408207) (lf 9445795919713545322558) (lf 92919001391241)) (node (lf 33538124849165) (lf 954846693550620696) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259970569) (lf 864783495753891880) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638012073) (lf 855774093314916364) (lf 15638012073) (lf 15638012073))) (node (node (lf 1220629) (lf 10939924547) (lf 1220629) (lf 1220629)) (node (lf 12416606373) (lf 105562780958784) (lf 12416606373) (lf 12416606373)) (node (lf 131405666967695) (lf 7084387489496965791790) (lf 131405666967695) (lf 131405666967695)) (node (lf 1990771) (lf 1062927584633159694) (lf 1990771) (lf 1990771))) (node (node (lf 1302559) (lf 878301993499017246) (lf 1302559) (lf 1302559)) (node (lf 106115288604825) (lf 9150404799263056248856) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777753) (lf 9371900858127027437632) (lf 1777753) (lf 1777753)) (node (lf 17114816747) (lf 801731997163995174) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 1099005860212703280) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 954868685058244672) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362575921) (lf 9371810767442782191646) (lf 4362575921) (lf 4362575921)) (node (lf 7047258149) (lf 8707610875103090622472) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3440987) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 1144001176435408926) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 783720901484331052) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 93462515236876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295408773) (lf 107214867136570) (lf 14295408773) (lf 14295408773)) (node (lf 31339772796967) (lf 1144030863249358932) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448521) (lf 927837189072076846) (lf 14027448521) (lf 14027448521)) (node (lf 16712114419) (lf 1062930883168043028) (lf 16712114419) (lf 16712114419))) (node (node (lf 319523) (lf 878301994170105896) (lf 319523) (lf 319523)) (node (lf 855786745484361882) (lf 9371810764144247308312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711884953) (lf 9150539935839179931724) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893577404478) (lf 1153012772662378534) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 13221798021) (lf 3309873) (lf 8707718987882426777656) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 954875282128011340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 581699) (lf 9371900839435329765406) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1062924286098276360) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 3309929) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904783) (lf 918828891647868972) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679437) (lf 9371783753541599313964) (lf 1679437) (lf 1679437)) (node (lf 13503584176538450182190) (lf 130849266073612) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1677910037) (lf 139648916652158) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 6420223625954293252120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 1116992771468492854) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783927) (lf 90163980402724) (lf 17114783927) (lf 17114783927))) (node (node (lf 15369314469) (lf 918841537910636588) (lf 15369314469) (lf 15369314469)) (node (lf 35738356211743) (lf 954846692208443416) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 122605076348942) (lf 1826971) (lf 1826971)) (node (lf 8658083965) (lf 855777391849898026) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 1044949469739221052) (lf 40134926082057)) (node (lf 26941055131685) (lf 1144030866671910996) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 6862972514117985091624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500509225) (lf 1098953083654209544) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574581174410) (lf 3449251) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11215908654132681343016) (lf 954863186225037366) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 130306960629957) (lf 9371864818334892130348) (lf 130306960629957) (lf 130306960629957)) (node (lf 9372022478413690945710) (lf 1062953972912341004) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3959676955) (lf 918817891967852568) (lf 3959676955) (lf 3959676955)) (node (lf 12953526455) (lf 9150359763266782461976) (lf 12953526455) (lf 12953526455)) (node (lf 581655) (lf 1144016568390221882) (lf 581655) (lf 581655)) (node (lf 136905641238713) (lf 9445588739837034741796) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 100617059360903) (lf 1116988373153112110) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691405487) (lf 7379472335485979164702) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810645) (lf 1153022668267216952) (lf 1810645) (lf 1810645)) (node (lf 3227907) (lf 1153014971685634090) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 129749620326448) (lf 1138821)) (node (lf 31339370061861) (lf 954870335869190202) (lf 31339370061861) (lf 31339370061861)) (node (lf 9371810785588751548590) (lf 7084387480700872769566) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1892547) (lf 738665108900970504) (lf 1892547) (lf 1892547))) (node (node (lf 6198790635083801870468) (lf 3211601) (lf 9445831951809099235396) (lf 6198790635083801870468)) (node (lf 130303739125925) (lf 756691608480841758) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485877768) (lf 918826691282436136) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 1062939679260966924) (lf 7449976939) (lf 7449976939))) (node (node (lf 1243039678253408260) (lf 89620802043934) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16443138213) (lf 954873081829687368) (lf 16443138213) (lf 16443138213)) (node (lf 8781650092566125297806) (lf 7379562416274619760686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 1044913185855340558) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551816850382935736334) (lf 900827138461597726) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9150449853405433495704) (lf 7379535382582227583000) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 5973385241) (lf 7600977402648716738632) (lf 5973385241) (lf 5973385241)) (node (lf 1144052310303654074) (lf 7231952430489609371686) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 1153055653616320560) (lf 2483101701)) (node (lf 128104447402121) (lf 105564056027200) (lf 128104447402121) (lf 128104447402121)) (node (lf 70922862534705) (lf 900806795214782494) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852564549) (lf 765686707470549000) (lf 7852564549) (lf 7852564549))) (node (node (lf 1207006482449645572) (lf 3408225) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 61026184060943) (lf 900812294115098664) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 7379517379178834346028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845590604) (lf 1044928579017981964) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3691241495) (lf 109960827043907) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407855638) (lf 6198817661073102192664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912724066449) (lf 9372062977818008420398) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 747687701318516772) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 1116985077504344104) (lf 1368227) (lf 1368227)) (node (lf 1126002723126591642) (lf 9150485864056349065240) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007699) (lf 1144026463994871884) (lf 1007699) (lf 1007699)) (node (lf 141304358953151) (lf 9002866883166711824422) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2617368583) (lf 3309875) (lf 8707800052675719594040) (lf 2617368583)) (node (lf 96218878664843) (lf 112161125793868) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663171) (lf 6420241649148895789096) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 828737102253850632) (lf 7449927751) (lf 7449927751))) (node (node (lf 113809185431687) (lf 3244397) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458746023) (lf 94567664681004) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 7822284272944942678060) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 101159096745996) (lf 17114718443) (lf 17114718443))) (node (node (lf 31337759285257) (lf 878294296514854936) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 7822176175558769311768) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 864793391358541882) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528440295481) (lf 1044925280483147812) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8412490009117514285188) (lf 1116999921515298860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956063) (lf 1143997876692549656) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 116009482977316) (lf 2056395) (lf 2056395)) (node (lf 8658083905) (lf 1062942977795948586) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 9740205152083657170948) (lf 3195205) (lf 1071984262045827132) (lf 9740205152083657170948)) (node (lf 33538124898341) (lf 139648916504700) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 9371729708147047514152) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757367775272) (lf 78068546912268) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9731948680) (lf 3375485) (lf 9731948680) (lf 9731948680)) (node (lf 1369129474381414440) (lf 864793392700719162) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1062970472097464516) (lf 9150539918246993887276) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248936169) (lf 1062977062656868364) (lf 17248936169) (lf 17248936169))) (node (node (lf 1532059) (lf 954852741401444376) (lf 1532059) (lf 1532059)) (node (lf 106115288719529) (lf 6862972505321892069400) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827033) (lf 9150485886046581620800) (lf 1827033) (lf 1827033)) (node (lf 9445854497302812360888) (lf 7010528451209908797478) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6715398561535624495238) (lf 1144021519413788718) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691372703) (lf 9150359766565317345310) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826975) (lf 127557509644348) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 9445615764733333897258) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 882809985133166640) (lf 1138823)) (node (lf 57728185999397) (lf 1144021520219095098) (lf 57728185999397) (lf 57728185999397)) (node (lf 9371806279240076607646) (lf 837756400431480862) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1990851) (lf 9445471630853560107016) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399558) (lf 3473749) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129753983303844) (lf 837756401773658142) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912455614601) (lf 1144006672785571880) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 828753594659684364) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408787) (lf 107213659177000) (lf 14295408787) (lf 14295408787)) (node (lf 16443187349) (lf 1117004867438575692) (lf 16443187349) (lf 16443187349)) (node (lf 44535523156041) (lf 864786794288775214) (lf 44535523156041) (lf 44535523156041)) (node (lf 66528306159701) (lf 9445588727742406836238) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 999903581552459926) (lf 1116999920575774750) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 33539064487963) (lf 837753101896597528) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 7822347338732888768584) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658419804) (lf 9445561719338782097446) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 1153019369732145202) (lf 4630618117)) (node (lf 128105521160329) (lf 918844288233209928) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197744825) (lf 918821193724297246) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 8560054936911655288840) (lf 16443580645) (lf 16443580645))) (node (node (lf 1207006484530044932) (lf 3514795) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 61026049810447) (lf 1116985076229275688) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663051) (lf 9150404810258172526636) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 1153014971685486604) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268893319) (lf 113259361976387) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957927) (lf 7084261376612771282968) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 7379562420672666271798) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 9445480653445977653284) (lf 8523800631) (lf 8523800631))) (node (node (lf 10773096719422698307588) (lf 878297596391964716) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 68723839311917) (lf 9150503878454858579992) (lf 68723839311917) (lf 68723839311917)) (node (lf 12765696388744587329562) (lf 1144050653250683000) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 140204310388927) (lf 8707800042780114944038) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 1062953972912341052) (lf 13355786375)) (node (lf 102816082649227) (lf 954876383787122766) (lf 102816082649227) (lf 102816082649227)) (node (lf 97926681115941660810297348) (lf 7379472340983537303592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 3285391) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260774) (lf 918829991159496750) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114947140) (lf 7527172396562072010796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 104457765879820) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094446217) (lf 819744752580083736) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772715033) (lf 6420241640352802766872) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406084) (lf 7822338323837052616762) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926621024313) (lf 8560118002699601379364) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 88859811084653856798556166) (lf 1144021519279570988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576082975) (lf 7822176178857304195102) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810525) (lf 122606686961702) (lf 1810525) (lf 1810525)) (node (lf 8658034753) (lf 828755793951522858) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 92919001325703) (lf 3375433) (lf 1153051255569743932) (lf 92919001325703)) (node (lf 59927477723179) (lf 774702708455473176) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893165191) (lf 9150404808059149271080) (lf 13893165191) (lf 13893165191)) (node (lf 15638257833) (lf 1152999578522468364) (lf 15638257833) (lf 15638257833))) (node (node (lf 114358941237384) (lf 3506557) (lf 114358941237384) (lf 114358941237384)) (node (lf 11289920813158002606098) (lf 1116994971833925690) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 44535523106831) (lf 9372062976718496792620) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906709713) (lf 738668408241160206) (lf 15906709713) (lf 15906709713))) (node (node (lf 12550627475) (lf 89620399226904) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297257) (lf 9150368770466037219352) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023635) (lf 9150503900445091135552) (lf 2023635) (lf 2023635)) (node (lf 9445854496202495295672) (lf 855775192826642470) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8486322024707295297670) (lf 900827140072210486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200686117023) (lf 6862972508620426952734) (lf 140200686117023) (lf 140200686117023)) (node (lf 876645) (lf 130856849883196) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 101159096746032) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 1062957271447273520) (lf 1204363)) (node (lf 57727649128457) (lf 918839888039215168) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592313) (lf 7600923336363444011038) (lf 4362592313) (lf 4362592313)) (node (lf 1876069) (lf 6789149491433807593480) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3473751) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994347) (lf 927828394321231902) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107668906181) (lf 7527055302971760164908) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 1153012772662198284) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295441557) (lf 107214061830190) (lf 14295441557) (lf 14295441557)) (node (lf 134152768077972) (lf 1117005966950203470) (lf 134152768077972) (lf 134152768077972)) (node (lf 1513254010252525640) (lf 9150503890549486485550) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 66528306045013) (lf 747678906030800916) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 253977) (lf 774711505823563816) (lf 253977) (lf 253977)) (node (lf 105015911276715) (lf 7600923333064909127704) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 1117002667073142856) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792886373586534460) (lf 1044926379994873894) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 1044936275599523896) (lf 11074084997)) (node (lf 1044936279962468488) (lf 1117002671837872200) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 17181450430) (lf 927828392979054622) (lf 17181450430) (lf 17181450430)) (node (lf 15906676933) (lf 855758700152225800) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448981879698046982) (lf 3309923) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 91277957943850287122137102) (lf 819749699845537836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 7379535393577343860780) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 107756703318028) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546503) (lf 136349106503747) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669479) (lf 9150296712871999160344) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990867) (lf 7822338321638029361206) (lf 1990867) (lf 1990867)) (node (lf 16712130743) (lf 8560054952304818077732) (lf 16712130743) (lf 16712130743))) (node (node (lf 11611218085) (lf 864785697394393132) (lf 11611218085) (lf 11611218085)) (node (lf 35738356244527) (lf 9150512885654113337368) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056413) (lf 14160363532) (lf 2056413) (lf 2056413)) (node (lf 9445881518900173848766) (lf 8781713119864653971494) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208417415) (lf 3244349) (lf 1062957271447273532) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 1144027568137027662) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172896167502018) (lf 9150359772062875484200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 936823494652952584) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198828687) (lf 3252619) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189365801) (lf 1144009972528431150) (lf 26941189365801) (lf 26941189365801)) (node (lf 130305886871749) (lf 900814491796176940) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040714415) (lf 129749620326412) (lf 16040714415) (lf 16040714415))) (node (node (lf 7969822186296669536392) (lf 864780748853870616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023593) (lf 7379472332187444281368) (lf 66524816023593) (lf 66524816023593)) (node (lf 9003002017000365523092) (lf 9150512904345811009594) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445145505848) (lf 1062939679261163556) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 127005338443943) (lf 900827139535339566) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216672815) (lf 6420241643651337650206) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 14965768240) (lf 6241820749) (lf 6241820749)) (node (lf 17249018049) (lf 1044928579018129450) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 92918464454789) (lf 3375437) (lf 7674728344649111994430) (lf 92918464454789)) (node (lf 59926672416805) (lf 864774701003046936) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 7527136365566029725736) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241449) (lf 1062930883167813644) (lf 15638241449) (lf 15638241449))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 918839886764146752) (lf 12550824083) (lf 12550824083)) (node (lf 12322920481182758551566) (lf 7822239238048180518958) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 130857723298000) (lf 8707610878401625505806) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14765211796) (lf 774708756708950046) (lf 14765211796) (lf 14765211796)) (node (lf 16711688377) (lf 7084369463003828371480) (lf 16711688377) (lf 16711688377)) (node (lf 2023623) (lf 927847084676726848) (lf 2023623) (lf 2023623)) (node (lf 8523833459) (lf 1062940778772693030) (lf 8523833459) (lf 8523833459))) (node (node (lf 22542605918217) (lf 1116999922186387510) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015911243935) (lf 783713204902936606) (lf 105015911243935) (lf 105015911243935)) (node (lf 106994141370981130044981282) (lf 74770012012552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 1044936275599491120) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90119) (lf 3227925) (lf 107756703416368) (lf 90119)) (node (lf 31338833174537) (lf 900827140340645946) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200551833759) (lf 9150404802561591132190) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 666607515668217864) (lf 1876131) (lf 1876131))) (node (node (lf 110511187435657) (lf 3440975) (lf 9445804926912800079934) (lf 110511187435657)) (node (lf 59927477723173) (lf 1116976280136253464) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874249) (lf 9371810772940340330536) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 882795691481792524) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46730922074117) (lf 89620399390744) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416606357) (lf 1144019868133081152) (lf 12416606357) (lf 12416606357)) (node (lf 131405532717199) (lf 9150422825756193669166) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 1152999578522746894) (lf 7852679219) (lf 7852679219))) (node (node (lf 4228112411) (lf 878304192522305566) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184553) (lf 819738703387082776) (lf 136902151184553) (lf 136902151184553)) (node (lf 729173) (lf 1116998269026631744) (lf 729173) (lf 729173)) (node (lf 17114816699) (lf 7010564480006927826982) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1089541) (lf 3211559) (lf 1071986461069115440) (lf 1089541)) (node (lf 128104447402149) (lf 954870336271843392) (lf 128104447402149) (lf 128104447402149)) (node (lf 70922862567473) (lf 7600959365160463040542) (lf 70922862567473) (lf 70922862567473)) (node (lf 7852630117) (lf 9002758780282980319240) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3490139) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060967) (lf 774711504548495400) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906121) (lf 9371729710346070769708) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 855777391849848844) (lf 1941613) (lf 1941613))) (node (node (lf 1745045) (lf 105564056191040) (lf 1745045) (lf 1745045)) (node (lf 34638441930791) (lf 136349106536568) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858284177) (lf 9150539919346505515054) (lf 114912858284177) (lf 114912858284177)) (node (lf 16712114405) (lf 882786895388966932) (lf 16712114405) (lf 16712114405))) (node (node (lf 352291) (lf 878304193193394216) (lf 352291) (lf 352291)) (node (lf 1126004372998078634) (lf 7527172385566955733016) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1117012018828214424) (lf 954875279510765644) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 14093889002893308969022) (lf 7674701309857208188966) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 1105927) (lf 3326257) (lf 7674728341350577111096) (lf 1105927)) (node (lf 90068884532267570048622626) (lf 954875284275494988) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 614467) (lf 1116979577328959518) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1098953083654111240) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431691) (lf 3342697) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458746027) (lf 927836090902626348) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535388921925) (lf 7379562415175108132908) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 134148203610124) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 31337759301653) (lf 139647641436227) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 6862945483724127797272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 1144014369366966326) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 855774093315014692) (lf 16577781943) (lf 16577781943))) (node (node (lf 11611185285) (lf 954857689941966892) (lf 11611185285) (lf 11611185285)) (node (lf 69823350956087) (lf 9371900836136794882072) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 122605076447246) (lf 1728715) (lf 1728715)) (node (lf 70927023841345) (lf 882798990016774186) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9740061028098481635332) (lf 3506497) (lf 1062963868517138492) (lf 9740061028098481635332)) (node (lf 33538393350187) (lf 136352529088632) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630279) (lf 7822203205952626606120) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 1152996279987961864) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7600842271574581174406) (lf 3506553) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1369121227842879528) (lf 1116992772810670134) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 990906280989769924) (lf 7822347323339725979692) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040960233) (lf 1153025966801928204) (lf 16040960233) (lf 16040960233))) (node (node (lf 1302683) (lf 918823944382414872) (lf 1302683) (lf 1302683)) (node (lf 12416639145) (lf 774702707113295896) (lf 12416639145) (lf 12416639145)) (node (lf 974871) (lf 7527172407557188288576) (lf 974871) (lf 974871)) (node (lf 141303956054201) (lf 9445615761434799013924) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 127005875364007) (lf 1116999921649516590) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691405471) (lf 7527046288075924013086) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810637) (lf 1153044112502423608) (lf 1810637) (lf 1810637)) (node (lf 3252619) (lf 8707718980185845383210) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 130849266171952) (lf 1204357)) (node (lf 26940786647049) (lf 1116999922454822970) (lf 26940786647049) (lf 26940786647049)) (node (lf 9371810785588751548574) (lf 7527109338470707314718) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1990891) (lf 6789140484234552836104) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3375445) (lf 9445795929609149972560) (lf 7379382255801213173892)) (node (lf 11611226276) (lf 774706006990356510) (lf 11611226276) (lf 11611226276)) (node (lf 99135754527527676485861384) (lf 9150512894450206359592) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742795) (lf 1098968476816801804) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268876947) (lf 86871082819614) (lf 10268876947) (lf 10268876947)) (node (lf 16443138197) (lf 109960827469896) (lf 16443138197) (lf 16443138197)) (node (lf 8781650092566125265038) (lf 7527136368864564609070) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 1062927584633257998) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014032031887) (lf 918841536971112478) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 7527109335172172431384) (lf 1531963) (lf 1531963)) (node (lf 729161) (lf 7822338331533634011208) (lf 729161) (lf 729161)) (node (lf 70926889558125) (lf 7674674288259443916838) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 7674674294856513683506) (lf 4630585349)) (node (lf 101716168319113) (lf 107215269625920) (lf 101716168319113) (lf 101716168319113)) (node (lf 8657575993) (lf 9371846796239801221150) (lf 8657575993) (lf 8657575993)) (node (lf 7852564517) (lf 7010528434717234380808) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797121270128132100) (lf 3440993) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637770743847) (lf 918826692624613416) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262138234951729288) (lf 7527091331768779194412) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429720636300764741676) (lf 1062942977795899404) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84022336846697872777953286) (lf 109964250185800) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104703966975552176150) (lf 6346391613663047041048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432081) (lf 1144009971320455214) (lf 14027432081) (lf 14027432081)) (node (lf 8523817079) (lf 6789149506826970382372) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400995) (lf 1116999921246863400) (lf 1400995) (lf 1400995)) (node (lf 35738222026797) (lf 900803496679899160) (lf 35738222026797) (lf 35738222026797)) (node (lf 679963) (lf 1117005965608026190) (lf 679963) (lf 679963)) (node (lf 141304358887615) (lf 9445588740936546369574) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9445669815625443835960) (lf 9597689991)) (node (lf 129204361732267) (lf 112163273277516) (lf 129204361732267) (lf 129204361732267)) (node (lf 1613893) (lf 6715389554328785485864) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 7010591485112017682440) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938927759) (lf 3309933) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 1144008873016803372) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 9150449846254446313516) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 882806686598234124) (lf 16040943823) (lf 16040943823))) (node (node (lf 3825410057) (lf 774708756306296856) (lf 3825410057) (lf 3825410057)) (node (lf 35737953558569) (lf 9150341748868272947224) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206597) (lf 9371810782835944980538) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926621122665) (lf 1062939679261065252) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1368103) (lf 94568939749420) (lf 1368103) (lf 1368103)) (node (lf 34638576148527) (lf 6346436652957855711262) (lf 34638576148527) (lf 34638576148527)) (node (lf 1663131) (lf 122606552743972) (lf 1663131) (lf 1663131)) (node (lf 8658067577) (lf 1071950177184907306) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 84122371432583) (lf 3227973) (lf 1153049056546455612) (lf 84122371432583)) (node (lf 24741897609229) (lf 139651063988348) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 6863008542915004121128) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757233557544) (lf 78069352218636) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 114358941237384) (lf 3391869) (lf 114358941237384) (lf 114358941237384)) (node (lf 1466419) (lf 918836588229263418) (lf 1466419) (lf 1466419)) (node (lf 1062970472298815684) (lf 954857687324721196) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040927441) (lf 1099008059235991564) (lf 16040927441) (lf 16040927441))) (node (node (lf 10671579283) (lf 954870333587488792) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719513) (lf 7084333434206809341976) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777863) (lf 900825486912454720) (lf 1777863) (lf 1777863)) (node (lf 9445854497302812229816) (lf 7231889380094826070054) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8486322024707362447522) (lf 878304194132918326) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140200686117047) (lf 774706005648179230) (lf 140200686117047) (lf 140200686117047)) (node (lf 1056849) (lf 129749620514876) (lf 1056849) (lf 1056849)) (node (lf 3211529) (lf 8560226092389193351210) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1153025966801928240) (lf 1204359)) (node (lf 57727112224777) (lf 900825489529700416) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 9371783745845017919518) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 6272640657369000624136) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399556) (lf 3490133) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15839109284) (lf 864777999537930270) (lf 15839109284) (lf 15839109284)) (node (lf 128106595147913) (lf 6715398563727063498796) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 91263491948556) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295408787) (lf 94568939913260) (lf 14295408787) (lf 14295408787)) (node (lf 16443023509) (lf 112159850725452) (lf 16443023509) (lf 16443023509)) (node (lf 5436465229) (lf 9371810776238875213870) (lf 5436465229) (lf 5436465229)) (node (lf 68727329415253) (lf 7674728318260832927758) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 999903581552459918) (lf 89620801880094) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 67624059232307) (lf 9371783742546483036184) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973286937) (lf 9150512912042392404040) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419772) (lf 855775192826740774) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 855785088431390776) (lf 4630683653)) (node (lf 828755251310133384) (lf 927851485340483656) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12953567416) (lf 9371864810638310735902) (lf 12953567416) (lf 12953567416)) (node (lf 15638241477) (lf 801715503818473480) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3539297) (lf 1171471) (lf 1171471)) (node (lf 61027123585063) (lf 92368641425448) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302231115) (lf 819749698503360556) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 97859890708492) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282175639) (lf 113262785069134) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091751) (lf 7379409281792660979736) (lf 105015777091751) (lf 105015777091751)) (node (lf 680003) (lf 864791192335286326) (lf 680003) (lf 680003)) (node (lf 16712130803) (lf 765702099828031524) (lf 16712130803) (lf 16712130803))) (node (node (lf 10773348923201055662114) (lf 819749701120606252) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1423172670715281452) (lf 918817895189413912) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1827037) (lf 122604673794056) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106334) (lf 8781587019075087368230) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134610055) (lf 3522871) (lf 1153025966801928252) (lf 10134610055)) (node (lf 129205167055019) (lf 1117005965339246659) (lf 129205167055019) (lf 129205167055019)) (node (lf 97926681115943859833552900) (lf 7527046293573482151976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 8707691939896383438856) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955787) (lf 3342703) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071952929991475342) (lf 954858788178526254) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114897932) (lf 7600959372857044434988) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 107756703416332) (lf 16040911023) (lf 16040911023))) (node (node (lf 828746454143238280) (lf 878301993096364056) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524279136297) (lf 6715389545532692463640) (lf 66524279136297) (lf 66524279136297)) (node (lf 8117540287063797563540) (lf 9150503897146556252218) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66527500640313) (lf 882795691481989156) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88859811120682653817520134) (lf 878301994572759086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705583) (lf 9150341752166807830558) (lf 69823216705583) (lf 69823216705583)) (node (lf 761941) (lf 122606687060006) (lf 761941) (lf 761941)) (node (lf 17249067257) (lf 855777391849996330) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 110511187370119) (lf 3408201) (lf 1099009158747635772) (lf 110511187370119)) (node (lf 59926403964941) (lf 783709907710230552) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503777927) (lf 9371765736944066543656) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915945) (lf 765693303332175884) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13959831688) (lf 3359103) (lf 13959831688) (lf 13959831688)) (node (lf 12550856883) (lf 102264246075450) (lf 12550856883) (lf 12550856883)) (node (lf 61028331806735) (lf 1144008871808827436) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248919761) (lf 9445471634152094990350) (lf 17248919761) (lf 17248919761))) (node (node (lf 12550627467) (lf 83571205759000) (lf 12550627467) (lf 12550627467)) (node (lf 136901614297241) (lf 783709906368053272) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728663) (lf 918839885421969472) (lf 1728663) (lf 1728663)) (node (lf 2056315) (lf 882796790993518630) (lf 2056315) (lf 2056315))) (node (node (lf 1384489) (lf 918841538581725238) (lf 1384489) (lf 1384489)) (node (lf 105015911309487) (lf 7084333437505344225310) (lf 105015911309487) (lf 105015911309487)) (node (lf 942181) (lf 140751649374268) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 855785088431358000) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335435) (lf 3227941) (lf 1044949469739221040) (lf 1335435)) (node (lf 57728185999369) (lf 918841539252813888) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592305) (lf 7822284265248361283614) (lf 4362592305) (lf 4362592305)) (node (lf 7315726437) (lf 747672308961034248) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885804043) (lf 3490135) (lf 2885804043) (lf 2885804043)) (node (lf 26941189349391) (lf 954849992085504030) (lf 26941189349391) (lf 26941189349391)) (node (lf 119310502109321) (lf 7600842279266732589100) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 93461709930508) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876933) (lf 100065222352950) (lf 10268876933) (lf 10268876933)) (node (lf 134152365310100) (lf 1144027564714475598) (lf 134152365310100) (lf 134152365310100)) (node (lf 114912858317001) (lf 918829989817319470) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727329300565) (lf 765693303735009300) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 532511) (lf 878296496611885096) (lf 532511) (lf 532511)) (node (lf 105015911211163) (lf 7822284261949826400280) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 1144024264971616328) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 1062940778772791334) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 1062950674377441336) (lf 13221568645)) (node (lf 1044936279962452104) (lf 109964250021960) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 140750441922744) (lf 9371873817837565493278) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 882780298319101960) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593105863866925062) (lf 3178857) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015105904807) (lf 837764098355052588) (lf 105015105904807) (lf 105015105904807)) (node (lf 15772278987) (lf 7527109346167288709164) (lf 15772278987) (lf 15772278987)) (node (lf 1067481769849749676) (lf 114354578391052) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282224791) (lf 136352529252472) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 711652312329994264) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 918834387863830582) (lf 1728659) (lf 1728659)) (node (lf 17114783987) (lf 8707628904894762926116) (lf 17114783987) (lf 17114783987))) (node (node (lf 95119098552453) (lf 878307491996762156) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356244511) (lf 927825094444171288) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 14965669900) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 9003074048749571244070) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13356032135) (lf 3326269) (lf 1071964470836232252) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 1117009268907638868) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7822338331541218279556) (lf 774711503206318120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 1044909887320457224) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 3375481) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622125) (lf 837769595913191478) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301381) (lf 9371846803936382615596) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773485231) (lf 130849266171916) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 972878684850667656) (lf 878307490654584856) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 66524816023577) (lf 7527046284777389129752) (lf 66524816023577) (lf 66524816023577)) (node (lf 729159) (lf 9371873833230728282170) (lf 729159) (lf 729159)) (node (lf 113643749955257345633878072) (lf 1098968476816998436) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 100616656707719) (lf 918841538044854318) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216672799) (lf 6715389548831227346974) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369941) (lf 122608297689136) (lf 8389369941) (lf 8389369941)) (node (lf 141304291852480) (lf 1062942977796046890) (lf 141304291852480) (lf 141304291852480)))) (node (node (node (lf 110510650499205) (lf 3391821) (lf 9002893917958615629886) (lf 110510650499205)) (node (lf 33538393350157) (lf 900803498022076440) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729796874311) (lf 7600923341861002149928) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899561) (lf 765702099425329164) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403094675) (lf 3473791) (lf 10403094675) (lf 10403094675)) (node (lf 16308986035) (lf 927847086018904128) (lf 16308986035) (lf 16308986035)) (node (lf 12322920481182758518798) (lf 9150404811357684154414) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140753462198480) (lf 9445480641351349747726) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1802394) (lf 878296495940796446) (lf 1802394) (lf 1802394)) (node (lf 12416524441) (lf 7379517368183718068248) (lf 12416524441) (lf 12416524441)) (node (lf 1630359) (lf 9371873836529263165504) (lf 1630359) (lf 1630359)) (node (lf 8523833451) (lf 1071947978161651750) (lf 8523833451) (lf 8523833451))) (node (node (lf 57727112241189) (lf 107214598537270) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200551866543) (lf 6863008537417445982238) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892581) (lf 828737101985054728) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 1062950674377408560) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 114354578489392) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 918841538850160698) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200551768223) (lf 819742001921966110) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925351) (lf 7674512142180183867400) (lf 1925351) (lf 1925351))) (node (node (lf 110512261177481) (lf 3457359) (lf 8560226106682844512324) (lf 110512261177481)) (node (lf 59926403915789) (lf 83572548403224) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 7822338313941447966760) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150634525732254580904) (lf 936838887815544844) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1243006692703223812) (lf 83572547936280) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443187379) (lf 918844284810657864) (lf 16443187379) (lf 16443187379)) (node (lf 8781650092566125297862) (lf 837765196524503086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896947) (lf 882783596854083598) (lf 7986896947) (lf 7986896947))) (node (node (lf 2080563215) (lf 864780749256523806) (lf 2080563215) (lf 2080563215)) (node (lf 136902151184537) (lf 9371765728147973521432) (lf 136902151184537) (lf 136902151184537)) (node (lf 5973385289) (lf 9372062987713613070400) (lf 5973385289) (lf 5973385289)) (node (lf 16846315707) (lf 828753594928267302) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 872488965) (lf 3227943) (lf 1099008059235991600) (lf 872488965)) (node (lf 101716168335497) (lf 1116998271643877440) (lf 101716168335497) (lf 101716168335497)) (node (lf 8657575997) (lf 7822320294045380313118) (lf 8657575997) (lf 8657575997)) (node (lf 7315693637) (lf 9445480638052814864392) (lf 7315693637) (lf 7315693637))) (node (node (lf 909820593553129611) (lf 3318163) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 34637904994319) (lf 783718703803252776) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769540) (lf 6863008545114027376684) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792429613) (lf 882798990016725004) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1237015) (lf 105562780491840) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 1144050654458658936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027448465) (lf 9371900848231422787630) (lf 14027448465) (lf 14027448465)) (node (lf 16712114389) (lf 1062930883168141332) (lf 16712114389) (lf 16712114389))) (node (node (lf 417827) (lf 864783498371137576) (lf 417827) (lf 417827)) (node (lf 1126004372998078618) (lf 7600959361861928157208) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 9371900864724097204300) (lf 761931) (lf 761931)) (node (lf 14093884496544902529086) (lf 8707718977986822127654) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1006706695) (lf 3195187) (lf 8707746009480191049784) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 1117004865827602499) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 9372062969021915398174) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1152996279987863560) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 3178861) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 954857688666898476) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162635) (lf 7527136367765052981292) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503584176538449985582) (lf 140746078683148) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1677893641) (lf 139651064135806) (lf 1677893641) (lf 1677893641)) (node (lf 9076626847213796245654) (lf 7084306412609045069848) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 7600923351756606799930) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372063017957968363702) (lf 882795691481890852) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15369347237) (lf 954870334929666092) (lf 15369347237) (lf 15369347237)) (node (lf 35738356146207) (lf 1116976278794076184) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056403) (lf 1004407180038225934) (lf 2056403) (lf 2056403)) (node (lf 8658083961) (lf 936842186350526506) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 9740205152082650513412) (lf 3522881) (lf 1153035862406725692) (lf 9740205152082650513412)) (node (lf 26941055131661) (lf 1144050653250650179) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302198343) (lf 9150368779262130241576) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004648) (lf 7231979435594699227144) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7600842271574514024582) (lf 3187075) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1369129474381430828) (lf 100065222819894) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1062963875027697860) (lf 9150512896649229615148) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17248936173) (lf 1062957271447273484) (lf 17248936173) (lf 17248936173))) (node (node (lf 1269907) (lf 918841536568459288) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 9371720692151699734552) (lf 12416639129) (lf 12416639129)) (node (lf 12618104419557378146326) (lf 7600959383852160712768) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 136904835801273) (lf 6789167522324991524902) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 127005338427527) (lf 95668451377198) (lf 127005338427527) (lf 127005338427527)) (node (lf 140200686117051) (lf 7600833264370896437278) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827023) (lf 122608700391484) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 7674728333653995716650) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 134148203708464) (lf 1335429)) (node (lf 57727649128485) (lf 102265521143866) (lf 57727649128485) (lf 57727649128485)) (node (lf 9371810785588751483038) (lf 7822257243650597011486) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1925315) (lf 738665109706276872) (lf 1925315) (lf 1925315))) (node (node (lf 7379454313395251101828) (lf 3391829) (lf 9445831958406169002064) (lf 7379454313395251101828)) (node (lf 129753983303844) (lf 783713206245113886) (lf 129753983303844) (lf 129753983303844)) (node (lf 128106595147973) (lf 1116985074887098408) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 1153011673150554124) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876947) (lf 107212988088350) (lf 10268876947) (lf 10268876947)) (node (lf 12416491669) (lf 1144024266179592264) (lf 12416491669) (lf 12416491669)) (node (lf 8781650092016033906830) (lf 7822284274044454305838) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1071934784022216718) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014031999119) (lf 927848736225869854) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638710399003) (lf 7822257240352062128152) (lf 34638710399003) (lf 34638710399003)) (node (lf 991321) (lf 9150503904843137646664) (lf 991321) (lf 991321)) (node (lf 70926889558077) (lf 8560118003799113007142) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1409392645) (lf 3424553) (lf 936846584397135922) (lf 1409392645)) (node (lf 128105521160357) (lf 1144019869408149568) (lf 128105521160357) (lf 128105521160357)) (node (lf 8657575985) (lf 7822338308443889827870) (lf 8657575985) (lf 8657575985)) (node (lf 6778560549) (lf 7231889363602151653384) (lf 6778560549) (lf 6778560549))) (node (node (lf 1207006484530044938) (lf 3473761) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 25841409253391) (lf 927833891879370792) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 7600878308063751618604) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944442740780) (lf 1071950177184858124) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10268893331) (lf 112159850332227) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407757334) (lf 6715326495137909162008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027399313) (lf 7084387493895012302902) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 747687702123823140) (lf 8121147447) (lf 8121147447))) (node (node (lf 1466531) (lf 1144006675268616232) (lf 1466531) (lf 1466531)) (node (lf 68723839311931) (lf 9371846792941266337816) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007691) (lf 1117009264142909524) (lf 1007691) (lf 1007691)) (node (lf 140204578889919) (lf 7674728331454972461094) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 882809985133166652) (lf 10134560903)) (node (lf 102815948431499) (lf 1144026466477916236) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734412161093) (lf 6862963506918730334248) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 7231952413996934955016) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124972175) (lf 3342701) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458745999) (lf 819750799357165614) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162573) (lf 864785694777147436) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 936849882931986444) (lf 16040943791) (lf 16040943791))) (node (node (lf 84628054252196339615170568) (lf 878296495538143256) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558553) (lf 756688308603781144) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206549) (lf 7600959380553625829434) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621122617) (lf 1098968476816900132) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 30239724216359) (lf 107213927448620) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148511) (lf 6862945487022662680606) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 116009483075620) (lf 2056347) (lf 2056347)) (node (lf 70926889590849) (lf 1098971775351783466) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 92918464454791) (lf 3342661) (lf 1071986461069115452) (lf 92918464454791)) (node (lf 59926403964965) (lf 711652313672171544) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 7527091329569755938856) (lf 13490512007) (lf 13490512007)) (node (lf 16712016103) (lf 1062927584632881164) (lf 16712016103) (lf 16712016103))) (node (node (lf 114358941237384) (lf 3416479) (lf 114358941237384) (lf 114358941237384)) (node (lf 11289668611578869858322) (lf 927843787484020794) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1695823) (lf 9371900847131911159852) (lf 1695823) (lf 1695823)) (node (lf 17248936145) (lf 1153051255569743884) (lf 17248936145) (lf 17248936145))) (node (node (lf 10671579275) (lf 1116999920173121560) (lf 10671579275) (lf 10671579275)) (node (lf 136902151184567) (lf 7527055291976643887128) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023641) (lf 9371846814931498893376) (lf 2023641) (lf 2023641)) (node (lf 9187586568371679461560) (lf 828753594659766310) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8486285992611741450374) (lf 864791194952532022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691307167) (lf 9371720695450234617886) (lf 106115691307167) (lf 106115691307167)) (node (lf 1585337443753328720) (lf 129756532932668) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3227913) (lf 9445795908718429044778) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 936856480001851440) (lf 1335431)) (node (lf 31339370061833) (lf 900827140743299136) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362592317) (lf 7379562407478526738462) (lf 4362592317) (lf 4362592317)) (node (lf 1597603) (lf 747672308155727880) (lf 1597603) (lf 1597603))) (node (node (lf 1138699) (lf 3359063) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 900806796556959774) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 6862972516317008347180) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 1062940778772611084) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876933) (lf 107213927612460) (lf 10268876933) (lf 10268876933)) (node (lf 101167016476820) (lf 1144026465202847820) (lf 101167016476820) (lf 101167016476820)) (node (lf 5436465225) (lf 9150485876150976970798) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867109) (lf 8781713106670514438158) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 999903581552427150) (lf 107212987924510) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638576115755) (lf 7379562404179991855128) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 927851482723237960) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 882796790993616934) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 882806686598266936) (lf 4630814725)) (node (lf 1044936279962468516) (lf 927851487487967304) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 140750441922744) (lf 7822347315643144585246) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 828737101985349640) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750407) (lf 3195235) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 1144006673993547816) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214411) (lf 9371765739143089799212) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 101158828245004) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 116559172468820) (lf 10671546515) (lf 10671546515)) (node (lf 135802505339063) (lf 7526983234382605828120) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745107) (lf 9371810780636921724982) (lf 1745107) (lf 1745107)) (node (lf 17114800375) (lf 765702100633337892) (lf 17114800375) (lf 17114800375))) (node (node (lf 88255274378863047984037892) (lf 837764099630121004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 9371864807339775852568) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 116009482878988) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 9002947947960004640806) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3326265) (lf 936856480001851452) (lf 11208351879)) (node (lf 6862972516324592599178) (lf 1117005970372755534) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 117111478853765) (lf 7600833269868454576168) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 9445561702846107680776) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 3482023) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260750) (lf 1116988374764159022) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724082885) (lf 7822320301741961707564) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718415) (lf 114354578489356) (lf 17114718415) (lf 17114718415))) (node (node (lf 972861642219094152) (lf 837759151089598488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279136281) (lf 6862963498122637312024) (lf 66524279136281) (lf 66524279136281)) (node (lf 9003002018649834406036) (lf 918836586887086138) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643749955258445950943320) (lf 936838887815741476) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 100617059377319) (lf 878304193596047406) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705567) (lf 756691607138664478) (lf 69823216705567) (lf 69823216705567)) (node (lf 761933) (lf 1004407181648838694) (lf 761933) (lf 761933)) (node (lf 141304358969537) (lf 882798990016872490) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 110512261111943) (lf 3424585) (lf 1153052355081388092) (lf 110512261111943)) (node (lf 33538393350181) (lf 819738704729260056) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 9371783751342576058408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016101) (lf 81367081844748) (lf 16712016101) (lf 16712016101))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1144016569598197818) (lf 12282388627) (lf 12282388627)) (node (lf 12322920481182758551622) (lf 6863008546213539004462) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17248886993) (lf 747675607495917582) (lf 17248886993) (lf 17248886993))) (node (node (lf 1261716) (lf 107212585271320) (lf 1261716) (lf 1261716)) (node (lf 12953526441) (lf 9371729699350954491928) (lf 12953526441) (lf 12953526441)) (node (lf 2023647) (lf 9371864829330008408128) (lf 2023647) (lf 2023647)) (node (lf 8523849851) (lf 936839987327270950) (lf 8523849851) (lf 8523849851))) (node (node (lf 26940786663461) (lf 927848737836482614) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911309471) (lf 7822203200455068467230) (lf 105015911309471) (lf 105015911309471)) (node (lf 876647) (lf 140752454680636) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 882806686598234160) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 1062963868517138480) (lf 1597579)) (node (lf 89462576903014139050622984) (lf 927847087293972544) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 70922862583857) (lf 9150449838557864919070) (lf 70922862583857) (lf 70922862583857)) (node (lf 7852597349) (lf 7010510420318724866056) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3359067) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060971) (lf 1116979578671136798) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595131529) (lf 7822203208151649861676) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 801734195516096524) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295441557) (lf 107214598701110) (lf 14295441557) (lf 14295441557)) (node (lf 134152767963284) (lf 1117009265485086804) (lf 134152767963284) (lf 134152767963284)) (node (lf 14027448525) (lf 9371864819434403758126) (lf 14027448525) (lf 14027448525)) (node (lf 13724936101522781798484) (lf 765693304540315668) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 532505) (lf 878297596123529256) (lf 532505) (lf 532505)) (node (lf 138001528610987) (lf 9150449835259330035736) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 7822347340931912024140) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893577470062) (lf 1071947978161750054) (lf 14093889002893577470062) (lf 14093889002893577470062)))) (node (node (node (lf 11074183301) (lf 3211569) (lf 1071957873766400056) (lf 11074183301)) (node (lf 1400875) (lf 1144024269602144328) (lf 1400875) (lf 1400875)) (node (lf 17181450424) (lf 9150539910550412492830) (lf 17181450424) (lf 17181450424)) (node (lf 16443547845) (lf 936823494652854280) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593105864873598986) (lf 3211625) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 96218744414351) (lf 864785696119324716) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893197963) (lf 7600896322462261133356) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 127550328537100) (lf 1957999) (lf 1957999))) (node (node (lf 12282159239) (lf 9664692291) (lf 12282159239) (lf 12282159239)) (node (lf 105015642742935) (lf 9371657641756916432920) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 9371864823832450269238) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 9445498667844487168036) (lf 16577880247) (lf 16577880247))) (node (node (lf 125905692598437) (lf 900814494413422636) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956091) (lf 9371873814539030609944) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 14160461836) (lf 1827019) (lf 1827019)) (node (lf 2105473) (lf 801734195516145706) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 1098986069003108412) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 116561319788628) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8412634141899923931268) (lf 9371720700947792756776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1062924286098374664) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600770206283894702214) (lf 3408249) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416622121) (lf 864791193677463606) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306155323589) (lf 7600977387255553949740) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 134148203708428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972878684850651272) (lf 900809545872900120) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 66524279021593) (lf 7600833261072361553944) (lf 66524279021593) (lf 66524279021593)) (node (lf 974937) (lf 1116994970491748410) (lf 974937) (lf 974937)) (node (lf 141303956300009) (lf 1153011673150750756) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 127005875314855) (lf 927848737299611694) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216607263) (lf 6862963501421172195358) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369933) (lf 130856849883184) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 1071950177185005610) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001325701) (lf 3457357) (lf 9445615775728450175038) (lf 92919001325701)) (node (lf 59927477755949) (lf 918817896531591192) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874309) (lf 7822284270745919422504) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 90163174998028) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013707411) (lf 3506559) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 954868683783176256) (lf 133603213631667) (lf 133603213631667)) (node (lf 12322920480632667160590) (lf 819750798014988334) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 140753462165712) (lf 765690006005432334) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14765211796) (lf 878297595452440606) (lf 14765211796) (lf 14765211796)) (node (lf 16711622825) (lf 7527091320773662916632) (lf 16711622825) (lf 16711622825)) (node (lf 2023575) (lf 9150539929242110165056) (lf 2023575) (lf 2023575)) (node (lf 8523833403) (lf 1098969576328527910) (lf 8523833403) (lf 8523833403))) (node (node (lf 31339370061863) (lf 1144021519950659638) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200551866527) (lf 7084369466302363254814) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925349) (lf 74770817318920) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 1098979471933243440) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p33537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfcc84a51938cfe314a8c8c19b1799463e3c187810c31463629d87810e1d201e29b8806a3170acc80651898bd21e141ff87bca30f033c28451858a6e17842ab51838a6e155a8bcc7d522f146062f2852122ff12dc27245538a6e154a8bec8b3116145e68bc85a322f7067c5a051798e6e0e3c3b6819f07022d0204ac5e9080e1b643dd40938126002404a51278cee449a36fc6dd0dbe18628bbc7230e4a18628b7c7230e4a44fa8b4c2f507450e3e8b48bcd071e45bc62851758ef20ebc3cb438f871e317c8b9c7d707e645c61bd8438a2df0e3c62f85e9133626740cf8b41154a04c485b8165214e45b6060914102ed45a60ce8c5103362d041c39168a27f1b2c3688618a243168c0ac438f98ba1c4489f8c4f0e4e31648908c510f861dfc2ee837b0b0a45a45e68165071e17bc8b58c4d0e66450c1e891590f41450e2c285330a8e150c0819142a2d717ac1f59165827a064a1c7d13f189e1c9c62c85dd0e22448462885850f861dfc8b2879706f645a45e681650f2614cc45488ab11ee23bc44f88f5111e151c2a1810302f6179462a844f0992314c2d9859f0cfe0e3c3ed87a10e561dc28b4c99b133a066c5a08aa5023205540bb916780da01e485751658e2244fc627872718b2448462887c30b0a1774299877f11da23cc47788b3115623e444a85ef0a8e150c0819143179a451c0cd8c4d16820dbc892c5a32249450e28885eb02ca05ec2dc85e518aa113c28a8aa518a6315c067846b0a1144862ee8533077e0ebc890913111e6157c45988950a8e040c2ee9143189a06745e6819f027a2d042d1837502b1458e2f1819b179a45860b2817ca16f04ec85b515f82de03040c8485590d221528aec59f0cfe1dc289fc16b227e2f340cd8b4122b704640bb5159a25e223a8abc69704b54556454915391ee23d28a8c2f506d20d128a7c733078a1e8289fcc5d227e05c40be514b823205ea89fc72718b244fc3e181710a661c442c2914b115623bc4478547229b040c0bb514b8b0a16ec3bb85330e2217bc8a6914b11ea23dc44688eb0bca150c3c984cb18a945360b883a7061a05da8a5c3b707ee1e843998c4ca293046c0bd51478e660f743d051458cfe1bfa8a1c733078a44c28a0c117021a008a89fc5dd18b944f623584aea27723bc476489191221e5c47188f0a273123489bc88f11de21d2895c5a3070e44aa89ac8e3112144ce1fb813d213144c63bb87c522421e84476912f91de23e2406c88f11de2032896c7850e6e17a43eb83e70f6d44ae0988158a253193c3da51278e6e17a433786190f061b2c3da5125826a056240ac8b31029448e45888b311c944863e2911f8eee1e5a88ec1312131446e39b91198e4e06de2cd876c806f00dc0db51178b32178c2aa482380ce208c47387eaa22b197432d8580a2271e14888c7430f6d1dce0d5865d0ee520464598810891f18d42478686848b06841cb826f0489438e871881aa2171954885510f8146174287bc1af21ed13b632c869d09da07ca886c5e509c9442e02b81f2a2131a44159809d048d441e02a8580a20b11042688454a207209c40c41b9834206e2880c0a721ff16e40be50fd88da12ba87dc6510c3143e60d786070c1a07cc00a8300a1ef004c00d81f30c120c0287ac099015143ce2cc8580a1e31acc30c477380ba07c23b5c76b0ade1dca877c8411183236c460417582ea05cc01147f791d21fda46cc2bf00ae096c30381f2919705cc1d347e18fc2001a3f3c8db11951c7e87082e882131c7c08487e711b143b601780a888c7111c23150eb80ba1602464d0e3119143a602b81eea1cf0b9c872c7f721c723a441f48cf83d607b4009860704bd1fa63f488ce904f239c41147e58fca209a122c68f0489438641188e71079437e41e82e48487026c1338242906723a441942ef81f20bba86ec16b074d436e22380430c86117a86cc4470086190c23048078b3615623efc8230fbe22f433347e78fce201a418c8e71061211e4748846a1af1cec1a385710edd13b6009825a89cf13b42dc84e6a1ab12ec27450d3a15e05fa868c8cd0ff7229c3fd50cf8b3243362f18556a183430441850cb8ff2432646d886ca1831f7c86050c78352010c32181caa18b232c40ec8db1039430e35080a504b943063fa80b091731f9445c85fa918f1ab441888e7118d42fe0d2804b055e074a409c8f7102503962e684e481c7038c00980e49c5b0d541af8b7a9c3f012432481d2855b04840c0429b8536385471482a11c590a6e1568e1f0536385a156c2ad053238ea85ec0a50ba142ee1bb843ea173027c34b825e90f3235c43c50b7818e429a85ac20303ee3842853c1650321126e2f390a6891f126c2478580a1671a7c12d50b187561e263c487870c311a6e0b78022896311b423781f2895712c42b684aa8d331a6c34c85d0a15f059c0b48022a15b16840ae50ab915619b6477888e8cd719b42f8866aa15305bc05347af8bd216043d785d0823f0df408f815aa14f11ac28650a58f0a1ee2851ce171c6e081c72050a18d3a097a84fc743081d42761ba85a302b9222e40a88b311fd057e12b825b02d61a7c35085d082ab057c2b88154874b21ac474888a87470e942e783a2a1370b340f9509982e2064a84bc59706ae1d62728ce51183e066c5cf509582ca064a728c19f033a2cea703ce0702923942849c1a1036d) (ReplayFast.packedGroup 6 0x22c466286630eba066c6658be1157e14dc09285eb02ca04f484a90b722be47ec1988101004522c61af88b123fe32e63e6859103362f842f5813d212a2f3490283b7197233443bc872d238147fe38c8ccb0a6e47fa458c59919961c64299856b0f9a17641af8591116233440cd92010e5a2f8455f920324131d64891d1230bdd48162f49204a2ff05942b8856b216e05ec8af91329bc70e3c5ac8ccd22fe378c3df8ccf0fba22c4826cccb03362f844cec165235922c62f485d906be16442998719033648045f08abf240617bc45888b311ca1d643978ca9080a26726f2c061029d378e6668ccf071e0d7c3e68de31bca066c5f08abf02ca14bc8269203240246b466552078bb21ddc39691e6a40716e42f29187198e145466452018e32066c5f081650f9a17642c8920119a2480c47788df0eb21cbc6549205827a101484a5203911e46d42a352018e321f342ec872d0eb2237c0bd88ef0206223c2a351ff8bc61c440928556a3fb04a419751298e8244a28bfc38f16b233341af8cc50cc6018c8bf8ccb199e1f340cd8be1157e17ac0b290b723f6024472b8e530dee03d28fdc5e3024605e28d6c5e302f945fe5ac838f198a3334331835f199e1d762ea85330b221f3438c875d11be238447788e3111e22b42a185ef089a113c2888517198e33242f2917e8ca319443434de58bd246b46f251f98afe05628fbc5e708d616028fac7bf0eee1e5c33f87110edd47ce0ac81550afe01843b786610919457e2f5915e90db12542c047e78fce21b28f8c89511e547be39b838123db1db43b88723224d121e89b8486a3d703040638022a3cf163c3e691e6a3d30d543978758a3cf23b43cb51c98a2e47228f2c10302b1478e4338430a3c3238c43b51df826202140ab51bfa37e1d6a8eec8f711ea1e82424c8db109144be3bf83d10e661e8242cd12f10b1476e39d83750ee147661c0876aa3af17a436b87b50f7215ec3a1840901a246a28c3c5eb08d614948c351d586aa474e397875aa22317ac2029110a3a3018407a51cf8bd61b5c06787b50af646a28e6c88110e5472e2998544a393119c24551c783520c628e2ccc7089e332a8dcc31923720c6a8e1c6310c312d062f48b40a37300fc0e551b78e561cbc2c08135195146b63e38cd0a33711ac8cd489591662252440c8f71101455e0d69156a3470f6c8b2429b80c60a6a8cac7390cde1da288ec3ff0bd244728b6c5eb223942662f59098a1473de410e90a2a2cb073c197483b91ae20ea476c75906870d0c476516393361d62899c111222704840114c5f8a6e178c09291b6868723bc46f4341868215fc1a14c5b8fb210e262bc11b026a16740ac4c518b7616f41d34c4b8a661c642a34bcd8bd644ca5a0c3f922252a9609a8367235926762de85b522c921a604290ac871f0e3c5e6886903362d024cdc66d11bd21a61c78bcd033a3144434836d154a312c4cd899d0232459c0bd407980f201b40114c4b871e312a62ad0ab0bdd313e2f58165032242dc06080e92282055a1c7c5eb10d204f40b28193076e101462f838f18b61cb46298c510f92468c627877f0f4223d447b88a90322266c4ce819f16822a9485b80c1019e450462b8179071e316c2c785d30bca17bc28a8c54a2b71cb489850cf8a6e433a8a1c8ef10b131763bb914698b323dc426486990d22f340cd8b41023206044348c4b979a066c5a085bd22b521a68b68c4b18be46540988b410bd605941f98195016a15fc55280cf18ae21a40be88f70b76179444087bd18aa1afc28a8c4d896a13ea625cc5d0eee05948dc838f18b631343978c5916822a9462587a111ea23dc4344c4b8bd6312a434cc5d23720e3c62d8c4d0e5e237484b916310d1316662e85d9071e316c2c787770bd646e4626872f026242541db87a111ea23dc44688a90bde05948a18c592293178c8a4514398ba17641c78c5b0e32450a36ec6dd2375459e8b38154a3831d648dfc7a1237b454c46e489791ee225c2b351bb8e7a1d0430c51b9871e316c3e68c5ca19b14dc86651b78b3a155a434c71918b1219e4348866a36b040c0bd51b391fa221e46b8886a36314b427451af86f205528d5c379087d469e2f583ff213146861f0843498a705948b5438f871e1f6c62951938a761742629cc5318a145e6069802298a746844cd899d033a067c5e68b41154a17ac2d18131216e056485380c122810e3e6298bcd23420e3c0cd8b410b461db42bf91ac98a72a948b691af168216448bc8c5f02ca45ac62687330bd646ac8d0838f23261db42b8859b0b3e4694853909518b2314c62780cf076e17543bf8c570f42145c8aa5193a2da46bc5a085910bd646ac1c791a10ed615fc8d390a711ea033c47b8c57115231742ec85ef0a2e464a8d7d1a10b4604c48d6c11902b146ae8bc8c5f0f8631728d4c5270a19469e8bc8c5f0e561cec2bb8c4d189e1dfc1e887a0a34b17ac8d245778aee15fc8d2c3e52131205e4348816a3470fdc84c5155a2aa17ba625c3b707b606540668c4aa3430dec8b6485191c621428cfc8ad232f238c40751918e721cd430c517b8226008a8b6cc5122da06745e6516d98a245ec4cd899d154a05942f58131032242dc8b65179871e1cdc8bc8c510fae465c3b685710b462d048cc9190a33b12dc8cdc6d70a0d46662f483f30f6e173c0c95197a2f20dec62851958bd2)) (q (ReplayFast.packedGroup 6 0x17645ac819b17c242840b291d10b2206544dd89bd1c0e03d403d8087198a03c406780c11992008c23391a3198e113c8e591370911468e0b281111f71381e29f819516b2040c7dc8cc706fe381c03d8087198a11742279044a33b156c86d831e872b0e5444c519b8efe1e82234c4690bf5463634e825ca2ff1f3438c9096a2df12d427b512985ea0d02893c04108bd449635284e8a20b075c1a050b583860704231509b903e1fec0594e2d88d6129a70fc039007a155247bc0530b0123be31c863b0ed215ec25348e98272008a43dc4d309ee220443d48e78b4647ca471c7d523d923862d191ee91b717648f348d9a39e475a0afc1ad02bd235e39991a291ab1f5489348d38a46466a468c5e7235100de3178036919f06b446748c5835a236245dc627220913b60d684ec916f0d6c71648b3840242d2177c1a705dd229e1048e1e84870694121411f8b3a047a452c1ab21350bce0d382f285e3069c17841d38346074a0e8c1a303a1091e0d2824688a3110422844538882114a22ac44108a906d60d081b48a8f14cc2a345438a66150a0d9c1a10365226e459889a8fc722cc3f1400791b6001a402c8db10091fbe46d87ee913b23a444e47e191d21f82435c8e910d5206e474881a90ff235c43f480991c62022417c8e3105d228e47188e090e323bc438487d91de21f244cc8f71131217e42f88d49143217c462486f90be21ba234c8a708d1200e45388028fe3229c3f8412d91a604b244fc8e711a11ffe47387fe8bf722ec2fd489d916e17ea2d9c8a30b65226e45285b29133227c2d94871914216ca2b3c89b0acd202644c85668fc722742b3446990e211a2096c8090259001e3f1800683ab068c0ea511782ca442e0988192a12f1cbc84b51098bd244a2874c5a323b5430e2d091dea1730dd489250b78a6e445a859c1ab2215429e0d29108a14b06ac87450a18bd642da84ec5eb214d42560d690b8896306ac2585049835a42ca64cc5e9214923d60d690a088b7111c22d4461888e1182387c53b0e1d040629e8100839706a40e541f1835607c20f9c1ab03e5095e0d6825683df06ac0f741ed835607b20f5c1ab03d5156e29b855a8aab14dc2aa45598a6e1562260c44b09811176223845c88bf111c22f45098bce142223bc44908ed097e0d6825e84b306b412c425d835a097212dc1ad04b5142e2f3850a8a0f179c283450d8bce1432287c5e70a1d1ef62f487bc8f6b17a43da47b98bd21ee2180c1af0601223e09a909c832f17ac0cb41918bd606420c9c5eb03251ede2f487b68f7717a43dd48778e7a4632245c1ad218503960728fb8866300f4272419596b20e3c198848b03362f8455f81950bda21dc6548353111d21de9028876911f0e3c4478cc500c617ac85b89bb195223d42b890a7019a32640f581cf1f1a03a470d48f5999e1efc4dd89bd0f86334439b91ec832b2d640cd8be10bd62afc2c8838f032a0d4c0a48ca90aae1cec902813d199e332c6689095214e17643bb8533076e10040678c9919921b043d188f511ee223445485470bde1c4428b8cc51017167c33f876e832b17ac85b816516b20e3c0ca880b22ba33140319048901717ac85b838f137615fc39d8739214e32a40f880cd1f26073c64c419582ca17ac2c887d5199e33442ec8777032a32a409e9095214e0edc20080cf1932332436087a311ea23dc45485ef0a2e45fc66241958faa334466787770bb205942c88129032a23dc40588a90bde467466280630a32480a824ce57012200e401e91fb1f7247148244fb782ca3ece09e8401033317ac0cc488f8f7e167c33f87710e6e21de66887c3199d21361db87658bd642522abc59b0bc614dc092855689170cc45ac838f137626f4667876509161efc3e18cd10bd21cdc0cd85ed17c22afc0b28095216e481464c81eb1952073c42687630cde19dc8c787b50dca1bb47cc8fb30f223eda426c7370bd21da44478313101f16ec0bd454588da1602245c33116b2066c5f08abf133a332c2a28cc50916146466385638bca4582245c38f16b20d2c66785d902ca267466580630b2217bc45488ad11ee238c43b880f241e45bc42686610ec61234245908f0ac615040a7520f8a4e14b46648cc708ce113c2445203998e053c0818fb88a8b2d6455f819b17c219fc297854522de46769019160a2df05943b28ccf0bb22d642c8838f0bde22a445688f711c6203c426836902ca17ac1a58b59071e26ec4de8ca90252053c081920d0b76223c66887770329223e39b876922de1ed2426cccf06961f546688777032a0da4654419591ea21342f581290e661e848d183b7032a32622a2c53316b2066c5f08165157e333c2ec859100c2051c255844d0a8a223c47788ab0bde45fe901817c9f7317940bc4195819a06522abc7270aad1d966678b59071e15ac2b6859f198a018c7dc87c319a246742cf8cc50b36332c3b285710ade15ac2c889bb137a066c5f08abf02ca064405a80cf199245fc23385bb0bca1ed466386bf089e13f48e68488a41b05940bc519d8a22146428b8cc7233a33227dccb590b3e33143b285710ad60da41c78063137632a40cd8be1157e05940c890b7019a033c64c81eb1992073c28b8fb901d2389a905c19b17c1480633f8768a3ff457c0114de3819a22c60b883fb0ebb17ac0ca433196b20e3c4dd89bd199a0d7c6f1838b199e) (ReplayFast.packedGroup 6 0x15de3c285770f6d4c1e12483a2a60b172c3dc51fb827647ea981c3e508754c06066875ca5ff0fbc0668196a33315bc2b89198a4c7498c3ad52fd852a425414652fb8b7a16ec1f9922f25f30fcc3db52f78db21be297ac0db0eb94bce05c8f0089ab176c22784d4a5e31cbc95c52ef903a1fe2976c6a90f314bae341852f09554ba6397872d1a89358e3e687c71ac54b9e60992e583362e4a971c19b18913cd679a92e525c63f041418e9ca5cb098c13c82771d454b8e135826d1d713cd69718f431cfe09c479a52e3a5c639f413e8f36a5c7099c1328e809f9f403c76282711f9d4b860208462a5bf1ccc5c152dd90a223ec89752dba2aa1e9296cc5db0a8d4b5e2ea8546a5ab16445e052d397d64b460cd8b62a59f1f1c96452cd84d609dc7e8528da51a053a8eed1dd0bdd4b2e396872f15d14b262ea9236a58f113c8e551c18eee47026a0c72d0e5e3502962c72d0e5e2e1a961ca8503362a7a824c3a720920e8a960cbc70336311295fc24907514af62f2817ca577094430c485590aa240295cc589256f1c642ee9236901f173c40752b5a12e4ace8de912e906720cc41f529188d6148c257437181120dc409a90ac88af115c09190b6a50319fc1bd92810ed615ec39284af2522129a958c7e90d594abe36c87baa55b1b643dc52ab86de1cec94051dda3ba22a2954c7190eb14a9e2cf867f094d4a9632a81f2a54714b407752a18016023294fc3e9086d45362c3914ca53b027c01148c5813e231294dc3e1086d4a6606d850ea52f1a74160825aa52b1dfc1ea87a0a52701840e6823aa52300f4231528f88961742946c06109554a2e3208728a5130ddc11d52878f8633ca942c3e725071b6464c52818fb6457293fc6d70a0d19f633e876aa4fb113c82b527b8afe066293cc1e3004549de8c787b4a4eb075c11b52738c721a4c30c527182d60bd4937c785074d49b686584508d0b1a143b8526b8bca1742934c3ed231e1eda933c6810ed5499631d845e90ff11dc2c044d58a8621fc26a499b8a86266c3ab48998ef22262931c7e311c949860958c5d24bf1ccc92ec80911f526ee1be8154832b26ec0ca925b8236178c0c052598f0a1ef292bc46b0a0d495609a815ca4a704cc0ab4cd1896a2262667c7350e1d33362b7857f02ad2afe2e684e8937b18fc23049bb957e1efc0ca89bb137a333c3e687c3199a2384668525188ce45ba91ec5a30d020e243b84abfa47a2afa62ac5d50b0a14642278c549997032c0114cc78bca460425b8cc588c218ec2744ca981a6035c01148a580ae22925f0c66323a92afe55f8cc5199617542c28ccf1952331c28c844f0bde22a445591530cda2f842a14ca98bca06025f0c195137626f438c8ccd0b4642e41c081591952238c0988cd118ba2f82927c7d50e6e1dc2471c73711c549360418154a49704c48af90a12281492639b87b4a48f1794906524585fe1c3a921c73323dd490633e8618a47f1a0c29784ab047a01048dbc64308c5381e098909c957f06547038085157d22be44388ae9c0f06546658ccf0232381c2978abe9c0f06542d081570afa17542c284af0cfe33343e68719032a16840aa8157069615d42bc857d236e12a43ac844d1c0d313e0988c4ea47b04640ca523b8af6143a91cc405032544e622785db2272472a91bd1630a8d06560ca8abea46b04940bc5233824a1552918d1f10f25123645691e1091948be2bf8192a45b04f43a18405068948ae01e808ca45302d40cc5227809a0232912c3ff24471e143db52218eee1e7a90fc57b0ee1487601e84e6a4371cfc17c870ea43316bc3cf52178c32485625e86cd0a0d2d66396877710121f8c47d88f111ca2d62909c7770e5a1e7a908c1710331482e01c808ca3af18243945137891a44dc2a141398272475a8e9d1bb0f691a663bf872d0f8e1e82282c6990a0a13028e8c35723a545ee25d84e4913b199c44e88be999300f422e4cb989721742474c13f11d12d663cf87570f261afc33086a50df5065665c8511032a2d648bd8cc70a3214546628cc9010e4744079517b832a32e428889bb137a482c6628517199203d4037807b22f5483e3bb8792a417065465c851123bf021c07a50aba156150a8bdc4b70bca460485784e901e205e435a80c522f611828e8c0cf2415453622791cb09a621fe43f889299732d640cd8be1229a32e48ef8ccc997345345ac859119720654667852d23a2331c2ec8527199212d49074c5598aa472a907c6810a5e3314227846723962234449866d110221fc45584f709a617bc35f86a50f7e1be28a6cb5903362f840b2914c890f176c22784872395480e092872881fb03f40c851fb826e008a8f9c72d23df1ddc3d0504d832205c42054cb996b232e482651d785ee04028e7c63f08bd32e68eb8b590b22065465c819b17c2175466780f5010e33148b085bb0bca331c22791cb112619b443c88ab091217bc23387bf0f8633248e78cd099732d640a68cb8a3af32e40a48b589c0f266c2a14cb996b2381c6668cb923ae2f848efd1df133a332a8efc59123bd32e67038ccd16b21644081819b17c2471466585d5199e1f3438c85ef197222b465488a322fd438e84990e305d547b625a84f8a3cf05ac0bd51df999e476e2ea87cd0e3217bc8558546a3af066c5ac4e079c0e47462ab8ccaa38b05942f18178a35304dc0804e07999e))) (q (q (ReplayFast.packedGroup 6 0x1742a27c3e9087551369bb828ea8730e1421f4a418e8650e251bca410a2a146451b4a419482145c5194e118b3a3842a25c447089202142d084a8a893149ca225447a88e1f4c3e58a68a88f28a43e38a30a4fb144c93e54458896112493f54438022006404894418a5e022aa1fd3571c823d2c0fd8f78a54f111c22492a6a87b066c4bb543b8b4614e4224873b287304d42c0543783362622a1ac1bb047950ce1f1843aa86328742278a24a85f294451f844f14c512fe06284bf0a1150b63ea9248a85716142f752318bba48c42a34e2d8a4638b2920c6bf0cc21be28a7c55108c11e6e3e2914e8ceb19d492047958f2a16a43cd51db8b1e476a9cbc09f0d3a4e5aa14c7bf087d509e0cd8a72a567165c95991d0a84b0c141d34db59b6a376a367c6d50d9e1862a11c4df21b55086161805ea83f320463f8719190550761d8935ea837066c544541995ee0f3c57449e793ce27a430c541786120e9aa0acc2103362e82a04c25704b2002ca04541397a2066c5a34dc99b92324aa08c1af035a0eaa9c8c70f0c31229e02593908347068c453540f80a2022aa06c60704b5502e98f86669657067c59554098bfe072aa03c19f1659373619a8dbd8caa07b26dccdcd1b7a370413b8db89b9b501c6e6827d1ba1501e13c82831bb550163e58cf4a80718dc11894018076072a9f4c22b27d14ffe3f8881ea73f099c9cf4db59b6a08346e8485b8cb207c2424c02f21e90bc642d884905e14ff61db8434a7f70fa421a53f98c5a4fde018809927eb4bbc0dc53f38caa07c29f8c051009a0b5293cc24b24f14fbe60e844f182d4fb655183bd15ed370e6e18c22a7d70f5c69753e98caa01440f853e78d1e091a9f2cbfb03362dd29f1c65903d94f8602b81eaa7bf1a2c3564d158f8634526eacdd11bb607dc6ea53d98caa4f626fcc05103dd377e02881ea9bbb19540f74dc98f861f1c6474065808e01926e3c7c319210e5640e81b2856b0e546e382a90569371e6e38ddc872b37246fc82a71bbd0e4e1c98394a7bb16346b453db87960f141df8bfca5df4bbc05453d983de006430c53a98ff602a20f4c1e9068d375e1ee83d11815374e02493c29b870f3c6a642b5852e0ae415a8dc32752374a6e3c29705560a946e393a91bad4f5e32c81eea7ab0c940e853d3890a19a29e8c691048d4f3e3238668a79b012c15b93c2a79714548ee53c986ee08da9e3c3770869438600290e0a78b0d9c0ae53c38c9a074a9e0c09d10654efe02b8348a77b0ddc11e53bb813e23d29dcc7710eda19bc8bb53b78cd2228441653b5809a037a9d9c51515594ec6545819b14e12f3e5e7819b16894ebe08c8176a75b196485241b3806206ca9d5c5c30b6a05f29d4c5e70bd6027c2b2c05701cd0ca62d18770864f0ca42b28326a74f167c2d18090a74b027c15f825aa74700cc22890cb01554e860159092a18b18a49ce90c50d594c863239320a73f026c41953218c464c849cec03121254e6e86d845f007a08f29ccc49921b520ce348829f05ca20cc123539380964e4a9cbc2c704b54e5617290e501594e4e324939185460b94870d0e103a517c62f885f70d594e3e04d8299048d4e361f79300a7171b043d1538988ce145c27c5387833606745ce4151809e05449b553858da611c428351f38f8247ca9c1c49f0c6a00f423044d58b0e13529c0c58d0a2e17ba9bfc58d26fb17642f7537b91fa23fc443917d09ee15742f753799d723d0c143900aa6ef0a5412c5375807a18d424f845e9c23046c2aa421184223d4c79882051c2108469ba81f9042238829bace5303f63e3a9b9c28d071d4d5e9ab820f0406086c7045357a6ae08540fe8e16a6af4d5c70553719ea20a0c7634f3b9e9e0a0c762426b84d63f6c7ac8263201109ae135826504ee3cea135cf4b04d63f229b7ce891eb23b6413c90089d134dbc75f82771d114dbe141827d1e954db636b85310e014dae01c8090a6d30c7c9b3c0ff06013cde9b38f371d4609bc7404f3784ea3cda9b3cedb1eb609b47ee4f3da6ce09c41418f3ca6cf3ab41358e8aa6cb07f41018f429f873f0c7a2826b20054d8e0fe82031e894d8616081eca6bf29e40cd8a92a6bb3d5c76b8279200d3cde1438f36a6b70b049ac5123a2461d6a9acc69d04b101ce0398022a6af082479548a58cb2229296fc79d258a4b7a9aac7b90f761d048c752918d064a428cdc72d23354d4e2eb85eea6a30fcc8f5534f8bae14642f740d981b24d3606a8022a6971c0428186f8a693178c2a953478dae149c37f51c582d605f28bcc1970b9a15f42874123a62647143b281650eba048c09d9178a68b16ec2de83a8a68714bc34184aea683076c32f533f8a5e436a8dec7c10eee1d648de879ea67b15f409d8509267712fc01153398fb24cde1f9843a8303178c0918180a3d74c4c8f55335a15e46b28f5d1eb0d374c4c0cb875d02761a6a999d1bb0f754cc606180c900454cbe0b48167265b01ec037802282ef05dc2de8180a6571de43cb532982ca05da993c52b01e91b763db86dd0f714c9629186d70dfd4c8e06780f0a64319a498fc8a110414c7606680c111e94c6e3bf91dca63305c43ae53178ae215f425653158a5e30aa975c08725d54b3e39692cea62705b409b8192a6231f0c5e4530f8a5e03d28d4c16d23514c3609b91a4a1c7188c871530b8cd2019c984c7f11185) (ReplayFast.packedGroup 6 0x494081819b0b1e175c3979527247e0f7462e877711f2477433685110a3214546258ba9177225ac4b680cb88d612fc0658022a47f1cbc08184c3178a315495c8baf06960d545a88087247d16ce081819b0b1e175c2d981251506476c6258515264a223448289091502542ca86c7d923a516ce081819b0b1e175c095872f024a54342d983dd18ba1ddc47c88ff23ba19b440a8511189603c45c780b502c6062aa86c19b0b1e04ac39787d9087610fc1db83f106960ddc95c950d171e0cbc0b1885322fa20549a9818b0a2202d407852858fb24a12949c661252553be3ec843ea99f05dc0cd94ef170a066ca9c858f0bae040ca938b870eee04945c08c4b030b131c4468185299d54e60818b7902c61de426381251701131e2c785d7098d53be0bb94f729dd54c628885190a2a54c2a9bd4bf0eb153be0cd94ef06c6163ca8e810317961cb409285d72a3a2f2c9fd843517262f0c5ba83b702c61dfc94a91dd2a6b23e4336806b2a6713148e55531975a2ef4065c0cb00e203caa77c3630336163c2eb8103024a044409094eb0b661cb43bb8435076e53bc8ee88f90a2214543368c4b150625ac4b6952f977254b607880c5818a332a2d9c58f0bae2e545e281630ef2131e29991db1896516c26391350b6554ae14a95298dea03c2a93c7d92a295496293850aaa47178ca66d0cf2999548631c872886570d5c39788a310a2425c195871105da0c6a8e9c6d723a53cfe7f18fd104ee3cfaa8fc5e30ba143ce2f3846b21e554761f687d90875546e1d882411fa554660ee8022aa2f027c16c551587ce10eaa89c6010601156e2f1855aa64b146453e51d383424c942e584bd0cf2474aa88c3e719314a3622685412519543e5c9912f179554365a581cf16e1540e8f485432a062d3aa85d15326be44bca0d5509869610faa83c58f0fb20f9c64c86d72a0e4d4c28a8a80aa0f1cbc45688a30eb20d2c62d550582922242a81c44d25d55406236865ea9ff1f645a054fd876e47caa7dc3d523b953a63bc94e8a6db4db437c54f982ce04e2a7bc363234153d638890aaa9e71c6485554f18fb20f9c21c54ef8f4247cc0cd877f172553b61eb919aa9d70fb462d527985b249e416b54e987624bb2a73c515163153960b582f518a205fa907c7190d52483aa71ca91033629daa52c5232949538692590c2a9bf033c84e54dd8eee4772a6dc5a11549536604291af823246baa6bc63b25c1535623584bea9a7014404744c9a27619b42ef85890e32150c264806aa157146422790ab0bdd5346a4992b8a99f454c8f9519da33a460a264c4c90f2546762cc919ca99b436c2ad54cb83520c5aa64c51101e950960b583e3284a10d2a63d493239553161208398a9870f5c98d54c18236473c70f8156a90f52ec22e4d3187860ef469853dba7b6521c60a512987ea44a2a5fc3430f2519ce339867b231d52f608c949aa57f05ac95f54bb824205daa5cc4490a721602a5bc16902f942d685a823ca39f38442ce91cf293152d617d94b49cef3b142a08e76a96b04bc08051f98ade47e2a59c1af03560d1aa58d005201e52be2a08f20a00340042108429202140068008423208151b6a368421083610a4801546da8da3fd42119034a8db107420b8ff2a8ab0214a369454a90f0ef4a4354ad895e12a4a55c63508c552a61fe86d924b1529e0ce8a9c80d714cc2ed887080d301a4000806aa78b04d49e254a58db6495aa51d1530f9122660b18898a8b71624a2d54a186fa49324c0c9811306008a4cac995132e008aa4fc13300ea055aa4ec16b2295526e04489baa933046c866549782320df40ac5491877e0ebca48509987f64262a4ad1db2927040c0bb52358bc605ac91a54918e5a176c38c9130a91f177c2278504a3e347c42a1548d827a10043b2548ba2a6225c2d587a0a58f176c963413b827603ec0115489837608e2a43c3b9077e3022a42c19d14dd520e064806f01d54f660d593d8a18b0a1c862539384064e4a8dec72d23794b3e2c792ce814316e405051398b0e44e2243c587090d23be31888ee91c31f54470543586ee50d26ebc3c51bad4e3e133938ea8ff04dc0c8457787fe15da96ac58f25a947462cb91d0a36317948d847c98f9251faa3ac5e928e950ae2ea942aa29f18fc8a7479b8eee1e6a9b0c65926c149c62f2917aa4730fe493848d3827a48e20d0c5e911a500de0d08036917700cc45d44ed858213b2a40c131234951fe3bf83bf0f414cee17e88768f431cb43d0450d8a1a142c239933aa2c71d0439e918f227e1ee2879c53721e5141638c91630a8513de28b846709ed0286050850491db1cb4476911e90f712d443d547d863e0c5c3868728a8f705c40c85233888e178c9195479896a4e22a3bd4770fa21f345145477945a1f4c53254758a7211242d187370b0151ce81e8ecb09a240da980c165260151c60b2938c92fb066c4be546f8fb610faa36c60b0c064d5c343546b888e112c2f2852d09c922462c285dd0e321f344488546a0bf417c83884d11dbd51a60b583e724dd519e08c90b8a8cb23e4a31d13b0f2538462f18e10a8c34ebc4b7545f870e1cdc3eb8328a8bb1e2c2e8545b8e3248c2a2cc77f0eee2842a2bc52b09c950fe0cd8908a6af14bca2548b3a6ae50fc4598f31041a3882a2ac447089216842565317a62e42b2a29c1b11e6e0a1479e5451873a)) (q (ReplayFast.packedGroup 6 0x67491a8b9d0e3248e40bb8ba302061ddc0c292d881db0674156819b098e14ac0c180ed28ca05dc081812110261de44ab85e5257a17345dc896d257a170c2e4834b0e9225aca1290af00de520c21a843f264e03ac20987ab0b4a016488349578ef22dfc5d883551122516c5a483b10d4a53345ae481392ae2e3c4ac8b79171a476c1aa92bd0a222d14aa690ae81db0674156819b098e14ac1a593fb28ca05dc081812101da1de440985e5257a56c42e6816904ae25d45dcd1db28b6144489249758ef2058c5b88b6107a60ec41208fd507320fb48a189751789204e5b78bb107a6312c446915323e6568a076c957171e25645c691db0bca4af428885cd02d242bc27284e911d21a9431d945b08c21ddc0388b9501da0fb43a193be855b06740cd82ad2b1a48d44098b99176253dcad24813855a066c0ce8183016e177c91a858f173a1c648558b972a6e48e45d187938e5a1ddcad342ad833a066c263852b28ca163c2ec95a12b5e179495e81770b9a040c156871923b64b2462585110e5e44d42748b7911e21a943bc8792855b4af40b485cd02c2179415685d9171e25b44b58b81215e204c1bb806f29062ee40759435037642cc11a48139696204cad58ba897730ddca41951a90270f3c095866317c254cc46e88e5178a204c8be818b270202d4a928bb8ab4b56a45bf55a18bb206740cd84c70a5651941b1817727f6040cad285e5257a17340b495b12a361c648ed8c4b0a2244d427488f10d4a1e4c3bc95a0ab634af4acdc5cd2b61546e5b88b8f2a362d82295cb8917321de42c785e528ca2e7429595b3076205dc0ca81032b3614448ed55b3a9262242ad8c6b92361546e12b951aab5f2dfcad48bb0aa6f1c642ef8b7b0e5e4ae428292090206132c28a91e72a6e2e6c2dc877703422e8aad6c5e5257a0ab485795ab80e24c9aad4c72f29a1569e2829209099654daad2cbb10e324b3cad1d4eb176d56865c78719259e53ac5ca452b97122e645ce87790bca14ac38c8177020648c43528abf2579131e0cd9465033a060c05b8b89173a058c3bc9493098d523e07880f50186013401152a98b124aa22c9c593291d2f862c98be0ab3f14b407a559d8e325572acdc177297605f409285cd09d2139435d8460a96b2c84586844f162905ce0b994b4998b3314272559980fe04740aa55978e3245d267bc5e529390f1e1e38cf6ab2b14b40785593849e0eaaac8c05701b949462899250a4a7040c625c5dd189511668a4859d023638440b4816708b2008c03c9252ab1f14b4273558d82d64af2ac5c6b909d156262ec92098b1e4822ab3c6d92acd561e297870095df145457751ed8a2a47b2ac2c6e724b1560e70891cf023600f40aa53eb87ba4faaac0cd3306aa31e2948c5890bb6150a044c089252155fe3a28544aafb1d0c1fc9258aaf718ec22d549f8b42046c22b949f1c22111cabd54ad88d61494a56557ba15e4522976c5df07664bb2abcc5df22e955de2598870933716244cd55758fca1fe2ab9c467090d55c60eb8238aadb1b6c28551f1a1b655b422f44c18d4213023cad1f10f294a0e1fe9282aadf15848b7556d8c760a3a894c36503ae44a2ab5c6bf24ad55a63fb87ecaacf1d0c20187bcaacb1d0c20192aeaac71d0c3da55618d061beaaafc2631ebd35363bb87791a9942f685e815eaabb1cbc1a8875880d712d403554e98bbe53a2aadc1a30092208aaacc31f0c7251f2aabc7190f2d55562658542aaa723d4a7e955182d21742aa7c8871125549636b9524aa9b01bc07a554b83e611c432c850e8e8f182c309874729715176309860f08965172aa4c235216608f2254c4ad0de612a291bc589246d551e28786ef0a1113260b187790991551602680dcaa870fc49575541810a4c3aa9fc499092e42d28dbc043236d54f634b825eaa77117422d90db007a18d411e55398dd21ed2a99c72d0efe0f5c8df553182ce0c02a8cc2c32129543e0dd831ea6d34da418c550b8c6208f2a83c125219d46762f181252339540e0f581ed00b64452a7ec0a504bd535634b825ca99f06a40d6828ca84b50941af835718e153360dd829498971624625548b8ef2516aa32c12502ed50965a58355170150662b78571068937962b8856f068e52cca8c4c3d8e161e2a61bd41907ae0f7456e4c27809a022a3bec7770ef92e4e3bc877718ed25d639688f9252925ce9a291e692e3178c18894cc91371d0c3dd477da8ca47ca3bdc4b50a2a1b049bd87a488df11bc25740cb8a22146428a80ca88d3477447d8511232e11a238dc69704b1192e1b184348b6753f421a40cb984e032c61b45b18a2214540658c3c88d3379407a40b782ee533c0cd85b311362a1c081819b0b1e175c095872f2a4e25d44b88bcb07ba04940888121178631545d6852f12e617bc8ee88a9115622b42d887750efa1dec4099153291619b4451942503161e94a818b75016e192c360871b08d125ce4b989770a2a54c45de94d50045226e0bb94cf0b66040c0cd858f02561cbca838bcb2a1614cc1ee85d71726543c0b1877f11f223fc8ee889b0cda54caa85c1251785541e09281030fb210ec21f83b707e20d2c1bb8b4f12ee25cc5e18b75039e31541978bad10a6474c8be8bbd247f14549a945b38206066c2c785d70b66049491f95071512317447c8a830cda312aa83d5070e322a0a91fc1210222) (q (ReplayFast.packedGroup 6 0x4cc03a90acac33067c541527ba4f61ef2b0bc6b50c31585639286310ed5334628a935319a222a2b09c2e310821f949e6561184b60f8c12e560f8e6e1eeab06c2bf0caa4292b05c63508c1582624b845aac0f15c419c9602aaff04d42d0957e90db129443656058d72139ab01c77303e2016c2c05601893e319a688d6010fa21f3468856019a521f4c689504da09a1042affc64d03ee229aafec7cd2b1157ee3e99122abf3004c005808eabef0a2ca0155f58f9a1f1c5e555f38f8e1f3459455f18026002c0454f3d82a605da73ecf371e7a0a241398e7cabdf40147aa81f71f2d4ffe19d93e8a5eb00b49ff80669923004c00581ef0496072a646c82d1072074c00282469913173c0cc4c678c6a1a1a5c9c3ef25e926ae9d78b4d135a26ac0cf819b0b2232045ea8ab318a60594a388c7318ce57bc64785d929764af48f5935119120edc1f28c9117261ccc8ee877b0a224c8c64655ef8f7e4ebc5a6819f1902066c5ea8c8f0f864cdc64851b58cda46d2af6c16d0321041e07c81069f0307ec1068f80abd7521453d55e99cca120c83055e7988e1f0c62253ffa7fe00da891c58f2245579604f825eabc708f411b805103e5488e1ff8171244632642bf93970331578604f8256a36b46d496355df82c604ac1e7818aabbb179425b851f2b15576e0238fb5804e019a73fc2a105523ed2142c2851cfd545e12c951704b957660b8878523124e5c1d453d583fe4f52aebc69f04b957562f58165251d574e81e83232061574608b817689f722048a984fa86db0db462b4d2fa2a622043608d2f0f3d573e34b8695075111ce283850b08e60372ae6c5a30ed95696107939c815b0264056537980960a8c0e94f4d80a2088c0484f419e823d4c1018f2c9d1705943ae4285850a3a2c13b82791db53a2e1428ec105064de2142c285050e09ec75c4e7f9d163d3473f828926f13d3613f95a49d173d34745827d1eb521fe88a887eab971ccc19755c98d3e0962668c5d719a1571e39987cb23b92d163978355168957163a187bc89f713f427d85612431570e5a0874304be1a7c3da55c18afa0642adec6310d0d21a61b68868a3671f64ade45ad8b5a062a27fc7a5236613faadfc7850f6956ce2418450ab070e6c47a53db8e6e1f5491e528b8d42096a6aed28b0635351e6a383d7077a35f26a3cd47079635726c1cd830f961f446d84d839b021f0c6c14db3ab661f0c3e88d6e9b0f361c3e88db292af255c9ed40a18b9a0282477c59f11dd47d61f891f4a5af161496b54fd8b0a560a922c73f24894b1e2c392c6a8ff05b4a3f50f98d4253f287bc33d057a0e6c87b90f904bd4a062cf9280a66b060499a533d826e4cf289bc587226d49a63a19268aa871cdc3eb9542ab7b0fc48fa86d9255e1e0c37e86b5237548ee91d87baab771e44722521f8ada487aadcc3a707560b0c20855b78dee1bc427355b58d7214a427455b39ada1f2c6ce4db39b0a1f2c6d9525987fa4962ad7c6d9285956961408e80aadf1f0c5d04d879b0e1f0c6c252ad86a6235a8fac7d9255946168ae859f23e91c762cd91848bf71c5438e85faa2e31f6c8b84d2f8a2a55ba33cc6792b490f4e1e98d2eab570f7c8f955a7a57e0652ad2c6710c314a3e29c928eab4709c47e847998bb21e62945d28b062d54e637a9538ab43176488f54cb835e532aaccc4b70a15560e2ea8542aa9b12dc28f84e8a227094c88955378cd2114443588beaa6723a41a4552591524d4aa7cc11129f146761b1919c8d77179435d82950c8613aaa8dc33102fd147625b851d24ad4a4e949832ea32718643c49192a9831d0c1f687baa4ff12dc28f927ea933149c93f542588d642d2a08c671095531be1af835718dd4f164579380a36346c447c53bf86fa566296cc4710b01222e445818a8ef7175c3bd411b82360552964c8af0bdd498e43b913ea37f22148f08488a2c7458c3db51b1a2860e628b3c5191a15459631d8462a2b3066c5cb514f82d6504289ac103029d42f685e80a304b5441e161828c999712fc66585089ba7173466243c78082453a1e1c3c3078d331e42f882c8a431cb48df41738a42331a087c10f02e534c607580f5016a144427c4957879634c2409c2011ba512360d781ad074502de0ce80b7091a34d44098d810b1214cc0cd8ba112ae35b48838c83224b0464a5051078e5e04ac5f083550cc623749318c5908ca119c5a28d7b1a2642d606886db11a1255e0cd819d016e55045d0448d8336067405b8ba11026360485a8d6d0baa16245158a2d02320d9ca50895702aa320c6ba80610cc61464227848d0bdd42d604285a12789204e0cd819d016e2e842ce8a2b145a178c22c9499293e53046ba87111ada560c09a85d70a320d2c4098d3497731ae414a448988ce144c2444b9d80ae07c25a2c12b07b245924cdc63b0c72154a4bac7b70f6a1b64204496b83362e624abd1671f711d5e47d88a30ead22de28b8d9e816f4ebc05b48138e5e4822295d1f322b2312a198c5e50b9a0cc485742ad8b9a46c20c2c5cd02f903b68be9380816f0674156834b033603b4ac692350b1e02dc5cc8bb10bb253dc299871916fe1cbc1aa8b49086a549c26383b7176e2e943bb926123ba11ec23e899a816f060c05b85df01da48d42c7958d03360ab41a5819d173a1c648558b97030a22dc5a384c7810e1a0c85a92ea830b) (ReplayFast.packedGroup 6 0x654a5396210f7e1cdc678915d19b627344e7876b2b9a221410f868116ca1b5c36c838f06b233a465182df1ff15886b189623032a529c67889cd139e58843b088e29ff3145c7fc5621ac62588c0ca94a70f7e1cdc67883292c4158d60cf8b62963300b458c52698d961a8a1f6c3ed11361b44934563387e610f2b18c7d12c4958be2cd8770ac5b1bfc29686bcac57173cb14c5bb02f9589e7c7820f1edd58960ca962399e250a2157cf711e020abc7e04cf199e20dec0ca87d119e20e04b10c19f16c9587e0e783cd1ed60e447ca4f85839e3e12b0ec94d033625eab0cc33527c556ce0cd8be8aad7010422e54c5833e065299bc19b16a94a1e1f78122a45f0fcc8fa80950b9e48ba678d4c50f7e33c4ab59337250e2fb2ab5c7cd0f7e33c499b8beb250f066c1bc9286a5f3065c3ae857f0b9e4be2a87c1ed27c207ac30580090d353e161e68f84a4af148c92b528796ca1f345b1480d901a053a678ccf10f9a1f1c67a4cf1a50e33c2a62c1950fa2529e3e98cf0a80b1f44a02549f8a2e1454669547b88f255ec93e53b7808e120c03393090cd542fe157804b217e02ec401882a88e711cc07147e7a76e068a0eac0490c9208240ea46ab8fce1aaa9fac6490fbd4efe01e9264a71335cc9a6c7d11b514c162bd8768a5270494a91523b899a2c1a90cc60d0d7947de2a08035021303e43828108a30b020c8c251e182ca45228ead3af033e2eda342c59f0e760dcc34250cba1964b1a8e8c7db08793ede0668fb6a383442434351858b464612698c467096a34c28c2c38902b9456e2d187370faa087c3b445a78f8e163c28b85a72712220444388a911fa17bc2d487a08b4f163c39685af0b4e47728a8c58f224144de84e85eb0032007c3a3948d01c1448638c872d238143369c086c1115222048a9921909ed432e446888124a13f9e982923a8e3b1c9c38e407f80fe056a7a2c2811cbd38ee3e583c90ef538c609290cc9a07167c3b84bfda97647aa5f9c59f23ed0aee2eb851505752fc62f28165249605e222cc459293e473a591c3d50d821dfc3d344af8b3e12ba590c5e5030a13aa58fc1af03560d0258cc6212b650ea60b8878507fe0ea23efc7df03a52c467f384831c612c2e20380db0f7a172c2e7850f0afa066257fc5dd0e32456a578c7c3164d2b8e3e18b0495ab015c15f81ea91cf113c2c385db0bde3154456810323c2239a563c48b0d2e443c12e4ab1aa1a2f9a4ddc37f24cd0f062039116877b04644dd43bb877a0f045fe83bb17e10f061dc83c117e52a9686580b0948317a4520498782ca26244c390ae878704cc47b43bd877a0f0a54ec099050e18a49fa4a83835606b416a49739a062fd41e78cf8927304d40988408926f2d04ae493590f69240618481769113113c89b46cd8d9a495a442c6ed043d219e314828727392196098947a886322048a9916f0ac21e7a0d8c1350689064e9d7843103622bfc5418939126e066c54e83e502ee04ee0b881931d16048409d817d013e4d1240bc1b115fe0dec21893af1506219440b843987ca10e2432c1b10fb62bfa431c12112e521661f8843a905f0fbc21d435b87aa0d6c42c9294886310c459181b115fe1f649d78a8303364cdc54e443188621f0c590443195e210c4571912f11f62144451873307a206c457f882f06960ddc1bc837b15622a0c58f92d523aa04a40cd92ad065e2a7456a820903fa080c1f78f451c763a2c01d8c26905f06c457f882f15aa218454e819b275e2a0a430c3ef086920be578843115c644bc47d8851232e228c39983d103622bfc9d78a83025216449568ab1087e1f6c58f832b06ae47440819293029d10c60d88aff275e10c4541481783362a72218c19b18a62a721adc7790762531215dc6c1096a4dec9c541b19642218457881b1102e2c8c2ec87d1033a2a7409e83af105e2b541e48939126e067c541909d10c62c7c3e4872d11fe2404898917d10ce1c44a7c811906ce2a940aa82bb0b4201342188b0b06b64e045588b19277e4d32431cb2110c22bc40d88817164617643e8819d153a04f484e819f15060ebc4178ad507921ddc49c89370e760dd485c888f022e0434026802301aa2c649c588f911fe44ec8be918527022c2a430c8171646529c0cf8bcd2ad62a0a417d4a71642067c5418131291a42640d88af0902f067454e8b2102ca234c0d88af1223a58622d6c8851112202440b85ac8b071cec8a842ed80ba07ba10fc8d50f0250b20d8c1b10bb21f4457183b9075e1de41c68415294e067c5418131222e04640ac9121213a15b42c185a1163e2c2c1a8872f11b61c4410f8ad508160aec218886522fa17bc9c08519163249fc58842bb85be0b74558950f158d087e20380db16462c6428b95c683631de41d7834b15c6067c5418381163e1cbc46d871106fa2ac4a5387d10772445c0d8843105be2b5415d8407164506c60988119222e0ee4430886318b2454c451882f225e2f845918b0b080e168456a815705be073c0308327043e0bb40d8831caad72c84a5382bb29cf04c4890c11910770e0489042bba94e067c5418131213a02d488b8ae3078a1f2c92188fd107617643bb879d082a2c7c3ee858f06a2571c29085110cc2587456a840b19ee527458885b929ce0aec28c8b0a857752f455882df039e55ac15d561d859e1bfab0dc3f7222d42b609e876480eb))))) (q (q (q (ReplayFast.packedGroup 6 0x32944b48357196a330c4c7899d29a2294a661cb770042184c64e8301194a066c4b44cb594b22ddc3e68a56994b111c30983791c2204646ae4c9da75e25a4629819b131d2dde52c8c9d16ee263a64ecc9d141210e61bd87db087132762ab8a530baa16141bd8539071a1de45bb898f0bd6314c0b289f7193a296ca2e873307a21f0c2f291dd0a224a9c51b4c9d8fae58ca634c73b18cb17ac09e94b896ef066c9d7896896d71444a258a368b83171c2e0858096d316348e4407d80fa03d2364c69727491b1e36385f70d912d0e6c387d30f9a36224efc6b721e121ce347938e901b4a348e547e78b0e20349634759851e1b94459471786221da22bbc467089e12d424491cd09f10c9e9d78c97064e0fbc53a832707de0fcc56d83ef07e632741938ad9064e0fbc56b832707d60fbc1db91f30e5a23ec56788a306ae4aa44ce81928acf119c299844f112e159c43988871a610c9e5b493af07ca0fbc1f983b70aee277c193871716d62ddc3ac871919851d668f988fb114623e489d85d90b1e447c8f4877d07622d0c35294cd16a51c5e19385d907e60fbc632857713be163c5b4872f07ca0edc1ab87171a121de40b2899d257a349c68f917f0e32141446f95890996518a38bc357025217642c7872f23e61ddc47d852123ba228c8cb885106561d6419781030e2e19240a7848504121f9a193c3f307de15dc4ef8b690e5e4ebc1f283b71a5a059495e8d1d064e145428893231a4515de63283ef0aee51bc6944577a75e0fbc0b2857718ca10fc3df8c6516d210fc1f783f318d21ccc6524c6982ca4af463283e507de0fcc21f8cb51a121ddc6344cb587de0fcc3bc8c69194b1f6c6954c698bb20fbc1db91dd0fb6144468d93230a2a3482632cb69275e0f941f783f3076e0dec64e8c6516e634146958d290b221dfc89787330bb223fc8ee917d0a224c8c0b292bd1a4248fc68d4c6587de0fcc1bd8c9d06ee0d2c5b493af07ca0edc397858f194a31945ba8d0718d204a43bf912f0a4223ec8cb8851196a0cba632c34b194a0edc1f783f306f632748a893af18ca330e4ce8b7098cb0fbc1f9837b193a163c1a58b690e5e0edc65291f311f61ddc2908851232e4544094832f02520ddc1a583ef133a319465ac177041244d2652c58f16d21cbc1f783f306f632741a58d2d133a349c0bb8103256d32764ef8d2b0f8634a24efc7c713bd326e8e391b896d30fac1f783f31a022da43e18cfe96d30fbc1f58b6919fa325e1bd946e96d30fac1f793af16d20fcc68083b7133a33ec67f915116cb052429549df8f9a34b24d9c7c1224126c64ed851713bd15de2c88585235a2dc2193cd1d1a0e2dd42eb877f19c10c1e70782011e5d0b461bd843e803b0d649d7801d060e0b441db83f307de0f9465289b316a6325c39981650b221dfca5d89cd0bb2477495e85111936145464e94df019e4cf2168c307003a0c8419385eb019a378c9c692ff05a217240b785710afe580c303865904ba0b5a168c0cd1bc64e3416882d902de4632193c9b317f90c1e00e93af071e0c8414b83272a1e15dc66187d9039e2d947b99313052e0c1c4d88cb50eba3be40b7829d04ae3daa65ac1cf052e0c8406795e11ed6587c14f8f851f520c043048cb4860f3e247b98f95052e05c498c89cd018241241838fab0f223e9cae7825b0dce3dac14f8fa8998715dc193801d07b61f644e98bfc8aef0e3c1938321003a0a5ca8781cf06b23eb41e683db0aee4c0c66145778aee26e45fe4b6586960d4c1aa91d116c50c9e1c793af076e0fcc1f289b1064e0d4c1aa8b630fb654224e4c03b012126c61ac8b57198604a4956885111f6490c4e6432787e60edc1c781cf275e0d6419389cd16ce04a44d88b6519e60cbc62c88dd2552267467749b1871e073c14b8359064226c41bd87db1f2526c685081ea864f0f941db838f039e0a5c9d7835906421ccc89788fb10a20c9c19781270252457c12b89b116c60dec4e493e1213927260e78f6707223e1a4d8c38f039e1ccc1db8359225e23ec428832f275e04a44e69151133a2d8200ed3af071e0d644a6812906a633d44e4872f230a26c40e7801d076e0fcc1f2832f13a24b744db401da30a26c41c781ad035606bc00e89b72c3e3e128c2c1ad0356461200ec01d035e378c0b883e5209133d61c793af0fb625341a981ad035633d40e789b1230b03341f782d099eb06ac1ac837b1f2533b611a92a5047933a6098918499c316448ee4cc1833e2d5a65ac60d0dc5328e1ed877a97db23f44439250869f0d3c1a88b6296cb1ccc3978cf2959707e47fd49cf8e761a041b98770939b273465a93af16ca273c5f6819f18a606524e7d3af03362d924e6d3af16ca27340cd8bec939b4ebc5b289cf139a067c0ca8acb194633d4a5d9350994705949c68ca306b21ccc1ed94f5198244bc47f917d133a4af46768ce128561dec288932319d153d60b2938d19460d64ac683e526323384067877b19d1239e2ea858d0a3253d4473563b86fe08eab1cc0cd081558de0989098ac63101c98048b181b622c2698c48900c234c2b12c405113543ae0d581a9046d21fe875887eac4710b47f956219586146456054a78e7219bc3b8542787d237e2939c70124e61bfaa02c12925590d661ac94052c4910f61f7843c9ff30f6c1e88c9699e3066c5b04cdba84e2a321acd6312c46) (ReplayFast.packedGroup 6 0x58c395819b287e25dc49c87790f9a3344299946512d933d6a35943e9647298c38c8a6c880310044fec72b121e51ac4c68515132e05dc081812523b62642200c30105661cac9d7933918a605942f5838d0a72517420085d30bc617942c78b23064e10d421d834b0f7e29043968cf513fa29341e893ca99eb33d41e889f90f2627d267ac72d2242477428a8a44948329045364b238802342459187cd14812c8e39687c116460f5447d88ff114645f467a82bb13e933d62c7923f12ce33d484b4d09880227f45268a6d07a21f1c15d4a4193fe25e45288a630e5e0d5c28a87192b1127de52682bb14d926a60cf8908877b02141de94548f2f4d4ca158a44860327dc3cb89a90e560c045208a591a0d29069ab858f0fa6067c0ce8939129248fc90288a9294625e24a5c01f003217ac0989117213a34243a348b59482565a180c9f70f2e26a4159872b1a3e0c040cf8954877316649a4430187720d44397858f0fa60e3401086130602111c3058019033e2424975852f127207c41c5894b096a175c28a923f205a448c7c68de1115222d4101839323c5347e3cb89a90566007c00c85a126ae341c0b28131222e064489b8d09880e0382520c343255128e62d08a4093ef0acc4d487971a3e4d5c49e4939a8d6259a3cbc9a905661cac4fb87971476163c49c898b147228fc3e488ff22fa48fc5b5ca3328d624b251cc2b31476111c51e85d9033e48144b0892d13e63844a35872f06a228e45b58719241124e605b892c8f2f24e439589f70b1a48fc454888128f202d44d482b31a121e5c6618e071a3f067c4b747978b1a48fc454888128f202d4455913b0bae347c84e8e070ae248cc6918779075e1e5c38c819f12d9348e0cf89769a43067c4bc4d1f8b1a48fc454888128f202d42eb819f033a252468f90ab0e32265a68fc4471c22381c05b89909a1324e439589f713520acc2c6923f115644ec2eb89410ef20ebc3cb893d0e222504223871919f7156c0c949398e5627dc4d482b319f624c439582b3135227dc67d8d09003e006407089a9071a067c6838e8b1212059449c81909a131cac15989a913ee33ec684819f1a0e0f044844d09871a183c2f286130f165754683c19d121d34067f1901104d241ca67dc51719f651ac5264cff833a263267dc779075e17649bf88ab22761e5ca358cf58e22111c5248719148a156e092855a99c314b4b024cc3833a264a4fbc2b328ed26a649482b314521cac4d4944713ee330c67a8ce093ef14544fb4cf58bae158c50e4ce1945228c4396877f288e163c8ee83d107aa33ea4d4c2b319ea1cac51489a9131251dc05b49a99352285ca2a895d142e28a4a3b8ce1144a33f62cc923299c351ac9028a1d13e2145467049a9935228a428b8a2d28ee4dfc45688a317c248144f84cf5925233d4892895c99f727c47db89d899eb24a4159946b143a175c22392eb142e28a42cb9465144a28b4a3b94f299c350ac45688a322fe28b2661c0b7131132962029111027a32224c3c7d52ac913e62c290aa8567325c4c382b3125228c4a3582b3275e2574a1b82b30e56282450b8737275e25741c6860f003e182c00c920502ca1f5404a89d904be07cc50e84470aae13e4512498f888e112c2f29456930f4ebc159872b0efe325c4ae89290b2232944c4898f13e21ccc1e880110032261c95e8a1d141228dc2eb91dd0f8628b265ac7652c7242724c7c5eb027a31a44c7859f144a285c7db89d90d8251ac52b8a1c994b4ebc1598c970336257264ec7db06f610f252dc36f07d24742529d46b13e92886a298e7c93ef51ac50e44018efe1de453642b3a75e0acc0cf819d12910ace0cf872b14b6100463289770bb2319439b838d088e183c00f855712da27dc45488810faa0254529895104be2584484946b12ce4944a3c844f05663faa4fbd3812856258428892a68803296c0cf838d0e56183c3098a210ef217643c594e712f20efc0b295d50bc617944b689670b0a145425a82bb247e571c8ee8951115225542b08401110227da510ca5b0bd6067c5368977287627f489788ff22fa2884223942b1c22297a52dc7d1033e296c4bb8c65826251d252dc7cb0bd6067c20a838d12f250ec0989117213a102c066894694b304f400f8019291a038484e44f9896a119c289844f14ae1afca1685bb236a220c27c82b3056e3db252bc44f0b16432c9288147237d294e22384490b3e19fc953915d095a0dfca214a218e56145c28892a71479282629792a693ef13e409e922892d304a492f912e91b71cdc3ea80948e57236c4b4872b033e28824c7c59b0e7652e249ac16b0819236e52c893514ae32742238e1114a616143958a210e3206744c79117076e236c52d912108422bfa46dc72b144206744c783ff240a28244fb83af0ef21cbc1a888da926b1cac510893514b651d40988ca4926b29642d1872b144224d44fb873b18ca329249ac777088e384452985d50b0a1cac510844b078a571c2888935221a2daa652c19d131d32763958a210fa229625bbc5eb02e24a3a395ca5916ee295c3e68c9d194a0d2c65a8a530e3205dc08192cf2572296c39583e70f0a1f643db47938e3217643e6858f0f2532d664e84471c2248cc4b48571033646944c74ca5993a48d4a498b7714ae294c64e94f114b64ff42954c9d94b22ddc52b8c9d13ee1cbc01086130602)) (q (ReplayFast.packedGroup 6 0x1dd42ae85a90ac2159c4f383c913ee51ac4a04561830e1cb430987490c061ca439585610b5e159c4f045af9c7616ae522946b0325158618081870e3215840cf85ab293a25422d5c3fb260258dc48445a9830e157430987490c061ca421c87dd0602289451687190ac227641fd93011251157627e84391462298c2ae91d528d6251a2aeca6d030e1cac28a91db0206479a27ec4390bca15740c3872b0e5a16a427e8a2d1c76159c4f444fd86021cac0c3858f0b5248fc454915309fa15c442691f28b53184c0c387490c061ca421c87dd0bca0c045268a1d148a1c642b089dd0acf0fec980911713511586395860f0c160a5c36086e3212113f621c85e509fa15765188a5106021cac0c3858f247e22b44518b232aba2f344ff44fd8bca174c2dd84390602061c2c7872b0e5a13f450e8a25145a145491f8777115222ac8ee8d2f22760edc4ec920f2b4d13f60c3872d0ba616ec180858f0e5613f452f8a450eee145491f8e3b23ba22ac4f083b722764afc97689c689fb061c5e685eb0e921d1c098819f12ee25544b383510f2510e60b88301088e11241ff878516ee174c8d3875d0ae215fc05a922523121afc37786eb094e26b40c3858f087228dc96444018802462221cc72b146e313427e846714650c060c3874905661efc3e983011406511c218d225080315fc8d34301830e1f341598a110f7e4c0a14dc9fd030f1004180818708620a6c21c8a0d033e539c4bc44398536283421c8a3085370acc0088019142631944ac855d14060fcc3eb960f18b64be498e836f070a033445289a513ae2824502809105351576632843d833e2562218c72b0802297418081870aba0acc2b08431087a1b044eb80cd033e381c4ac443d8ace14542eb84b526f6157c3d28e3b078a275c7db89ec88631cac15985670a2a280c21e9459086110f62f585390c161afc36089d7064e1f6c06692ff087a0b642bf83852c0d159e3e18a108ac31e742008a5d0602061c2ae872b0ac21efc9818a3a8ac316bc39985a90ac214542eb88090b2204a42f791dd115216ac44b84671bc6159a404c5a90ac221f42c684670a2a175c2f791dd115222b42d5888128f2202405a812710ca48441fd895090fb21d4b1b8a0912c121d64a8935713b516be2b08bcd1bc627522d4c3b70ac214542eb8de3263245b44a880b50b2217bc454888128f2159e50489da8ac314542eb86c108621ddc2af877b219a0edc1ed9319016a13ec4548a3d247e167c2c88c6922da25522afc5150bae157c2b085ef115e45ba2aec2b30e56281c2d48bcd1bc627d450689dd14a21b041ed87330b5e159c3d288fd11fe221c8be85ef0aba164427e8967016a21922d7c7bf0f964c0c50e45a9941228da2b3c5a90bb227da269c3e3086912260cd896c830f0c0452e840105661cac5048a3709a616bc0c3898d130a1e7c4cc86c112fe28244c580110042007c00c84891302159c4c485b58fb650ca2b3c7330b1a175c3e583c523ba1ddc4cb44899412262c223887d1312067c3e5894906ea38444738990830f1cac159840114ba0c045048a3709a616bc223819b033a159c6ae858d121e061c43e895d02d650ec708888f0b6a2894a188061236a21d4244487d8fb60dbc94d418783361e7c6988a09033635742b386c1030d159e9d78966830f1634233819b0ace1f6c5248d2b11522204a3c818710fa50cc4ea487da2a61ccc8a385ab112d159e2c6819d0336111c4ae89f11c2204ac3998567144916be5048d290f3e21f40cd8d310b5e35769d789609a634ebc4bc45af8336292469588a91102454c27d84f7031216bc3d14d2b8b1a4d4c9bf8a4c94931f0c9d7897690fb28244c6898b1332175c928888111524e043e1899689a72824159872b0d7e34a4269898d1316175c928888111524e0452487bf0c1e182c69544d389a606746988a1c89a728242eb872b096a1afc51b8447033606746988a1712ba16349288e1111062204512943110fa19b445484d329fa17bc3c68a2c9a63183c30587db1a5744b4a1986e29a5326140cd890fa75e2562180ca5d060210023cfc7370faa56fa218c5d7096a4dec218879f1152157c2f748178b3e12b2180c3010566248c4988d29225a251c3ed872b0a2a111c487943f128238443e187772866205ca15891b1a5e22a2694c9291a0e0c06159830112452976200946b128251ac6958a5d1a0e24a252ed46b1a56243c694872b225a251c52e891f287e0f8409a858294bb1f0c2ec8c5d11fe45f49c08a5d125934ae694946b0603007c00c8301003e00644d4892907ca4c6464e80e09a5351ac159892294bb14a49534a49932e1f444c44a3b94761f2c3e88a6c947728b43e18a30941b1cdc3ea922488031004a35893c935b1e142f4844b0a7205ac9354401a75e292439582b3141a10044d68a3a93f7150479349ad8e5614544b7893d05662834307860b0032066c0cf899314520f946298de313f627940f993c7135a073ca93852f0dc63e9473f8f768803100491a8a5c88032994524949318aa432c3df94770f861afca888a6886032194b1b80e08567100418082b30e5634a44c9893d18a627ec532877928d651c452489e5079a4ce453487c3057534a620082b303365182693c4470fb20fcc62d92fb2332154c18985549a3f1cb42c7877f0f8e53ea684c30f02ed10062c793af0802) (q (ReplayFast.packedGroup 6 0x86428d4b59866a0b249f04b43844637e20e8c1ff064619340e84b0b83fe0c8c0e848398d222b2c323883910be1b0a565c29f27a12a7614f86912182091a437c86f0ffa02ca541c82710252976324937894b300f48b24a538c4607f4324866894a3019c524c0050151204e152881293eb27d46c34a4187fe1f7251bc04700cd28ce3199202942717242db817c8a371d4433343a588a20e9428d4a118fee02aa362c64d279a331c3624a0d89ea281e9e68a039056200c05e49ff890213345568683160d09a64ff8a03140e09fc1348ea2940f3ab41328eda940727fc140826704fa3f724ffc9ff14063a741398eb894070a2413a8fc093ff3b047e58271201527f629b951e93eb1d244fa49f78032007c06e49f58f8e2d0a4f6c7d11b3527ae2f28cc48f6715ec3d9850693d31d0439e89de93cf120491d49e5813e03724edcecf13b63b424f0c4092ac6103a4eecd6d089e36024edc4cb1d99276623c926493af427c20449d589fa26c61cf9450935b1cfc87d497f9cee3aea48dc17124dd21d604688750a4e246a43ac8750c1e184c305860313ce24244f589ad13b21f2c04684490896141c35f87771296279495389db26fe22a48a9819d0f361e8c4bf89d5076e0efc09e858313ad252e2ec894a935b24244f5808d0892112c28386bf10ea27a42ec87c3135a27944a5c58f22aa252a4d6c90913d627a43bb87c310ea023422584490a12246c067897f0a0e1afc95387db13b64dfc454915318ba1e8c4ea83b706de10da43ac91b011a112c2248509019e25fc223819b10ea460428c89dc934b15fcb034973877625ca4cfc031153926161ff95d8930324248d945058bba1412032c02700c918ae31591f692e31e0c93449678fb248ba49bc743126d25663ed943892a309e4ad244f98bae13e2370c2690dc11b361659618897b12f4366494b8f82484a491c03b1e9917161148dcc89830b14ac140a18b8a0282052c0a50981243e052928a9213511404648fda8920232473c7c116b123965419278865704a419548af8d3a554a282c5890a09221e3ed928090fb54fca9d48658a7251723bec7c10ef921362ed914c90131f0cad047d7810e4d0a3d4c3cb27d51e9609289708f2f1954115942727d11e4e39c865506511dd630381f28ebb1e1c922475b8bca178c2314747859a4eb2395c62921251b8614e809d27cd1aae7a982091e5916be2d786ab2146086410b8e208d5716bc70d8f6f04363e3a2d7c5af0d5608041018e528d5716bc71b82091ff516be0ff8207040a39022d5c5af0b563d040ff82071e9516be2d796270416084c7bc45af9e5a3cac10c8f308b5707dc0fe8aca82df578412b816f0eb9115631493a082af189c35584548103168404081568b5316a47dd82ab1df516a615282a31e2d169e14085678ace0a941518e708acf3a641558e688ac33a4476182b71cd515767bd9025056e3c0a2aacab70f862ad227ec2c7277512266108c1d0e32307a21ec3e5019e4c621dec6e116150ee620386e101b63f9c58587a924f50ace3e687c714d9023604683b8830f0c4c21a408d811a4ebc67a82b3246a061c04693af05661cac1de943d0e3212221ded43d0b1e1f341de8a4512da48fc45688a3212e53dc4fc43bda926476c28a819b12cd0ee60c3874928ee023405b819d12510ace1598923056602341dc8a0526ae066c4ac43b9830e0acc2c7808d088e066c4ac83b9142251ac70885d9140e53cc50543b9830e0acc3e68a1085371c648de408d853602341de430186964792046d3af0602061c159872b07720234502843d18a627b4397892309fa51c44eb44fd942217648668d27142510f639583b905660234502851708ce256418081870b1e282c299942b115210f427dc72f0252225a21cc553062a1552046c3e5263210e45e683b9003e006407081870022006404687490c16180c21a837703e21a1c48988b306064c1c0e5443987ca10ec1dc83e5278e4c6405a8439179a05c49c683010fb210d41a5946b030e163c3958a3714821e5c39688a9115a13ec45186c10eb6267c33189da887346942b8923287730c040c3872b087213f41dc8cfd07ca4c648d285710aba19842c78447086a4c0c1a587d92b6e2c8c396875b11ca45f491f8a450e3229322aec4470892129c07484ac877313f43888447077213f40c381930e32250227eccfd030e1cac27e897712da15744b3851529291576a35890889fb314c18081870e5613f44fc8a5f0e5e0d5c2ec92090a2a16aa27ec18718a60c0439585d50b1e524c2a3866d11be22ac84b923f14a6247a21cc301030e0acc3958959087228442ec8cfd1416059462989ed0e5e0d5c90492370a2a040c7dc8a06887b314c4f644398566061c21c8a0b0e32284221cc711088e0ee21dec29b056610e4501843d05660a6c21c8a030602061c2c7872b088e04c40b28e11222e427450583b7016a17541de8a052702169c4568a131146234c508959d13d90ef614d81870e9216841de81870e9229644a544398602061c395843909fa1574518872d145a176491985710b32285c866909913b1157627e84471c2215741fd93011351157627e92330b3215c421c85e3088e384469095d50eea0c040c3858f0e561cb469185d90aba26c442691dc8abb433471d8b6a89fb10e418081870e921cac30786130c16180c27e8b770fba) (ReplayFast.packedGroup 6 0x7a6128824f0c32008c3a281e89fd710ac81a40898b4202227f3d19127711cd639c873513bd3f96367844b253202327f0c5710afe1da27e7c52f094d3f2e33f859f1c593eee1b992669a8b1f2c6a24fb78fa22ca26a2c7d11a893eae3e88bca83631cec0d84f77802607ca7abc0eb215201ec99691fb2bd90bb62c0911505d901ae9c5806b11f104fe09f88e902ea564a33dc5fd0cf6578a243c4670a26121a08ed0550832410203fc11d00fd3cae12d800b0395395e0268a109b4f101c1de9313011a3a921dec407077a036c2bf81969b4b3acc8084da39e02462c7e04d5d9aba3c02644c7bb0f7215fc64441b58c8a502c0da4635889618d26cfd18f249136362cf87689b0307dc7ab4d718e7e0d126a9c5a1010a52b269dc46d0dc5328e3998ca2874f172c2e683a68f4f058c3bf83d70f4d266e4cd91629a3357249244a6386ea1cecae64a6194c629840114ce98a5a1ae467093830e01321e1ea8698989f1ac4b0b4c2f8a1e02325fec5292ac12ec61c3946e948b024c72b4a43849a0a4245bc6b90df11e8e2bf857106fe1a043b743c1a4460ea2195c32b0fa21f346bf432b9b5e1f4c6c040ed865635c41e08da701da1e8c6d240ed865635c40ce8c2f0782369c3e58d3b0e6636942ec819f01da2ec2195cc4f185e0f046d3832b1762314c69d87331b4a17643e180ed8326445c1db81310782369c0768d530efe29145218fab29c2537c45b91dc8657313c61783c11b4e03b46a9877f148a290c2c88c531a761ccc1e88129192e368c79592b306ae466c33088fb10a2572c0e68da50bb247740c9851128e23464a028c8706ee0cac078823b0222030499640ed81da29145218c4f185e064c1f28bfc81db35c40c9819d185e0f046d38de31a3203b46d243c1878230bc627c19b275e2ec21e0cce9176204c46278d710782368c88b84051a761cbc1a88da50bb204640c994a12186537c6438d8d1b3e198c28b95fa99d33edc627d4bb148a290c9a8819287830f048b98d708783481469d8a451486067c5d881930262381c2d18ce90782538462794df190e4f8468c8d8d1b3e073c16f85171eed3ede0cf8d709f5b1b6420387b89f572914521858d0b223634a708bb0916f22dc6c647a39f561e8c68c4fab83263edc7d54e8387ea0da4a7c8e8329ca444c8b447a38f463eae0ce8c2e8f47064c076c0ed0d7e1b042858d9e81db1f143bb8a45148617640cf8bb102623eaca7094df0f4636346cf80ed11fd3eae1db83bf22da354a70dc1fd1c353ea605289b09f4b0fac8f54439a1b610e27cacf3526e526d600e89b49f2755bc5d14f8f8dca16aa7c6c4cf13b53d3e6418c858f863212468c6d70a17033c293850b11a21734ae04f3b8b7a0eaa746ce8d1e7609dc13c8ede9e773cec8074e8d9eba3d3c13e8e8c9f0b098c7f04f79a7c2377c0754a5d84060a8c38f8a5c9ee70124324930a9edf187c3a687de9edb15b42b7865e9ed73f7c1558efe9ecf00b49db4efb88963bea7b0c5b90b7a029a7a9d0051d7609c47e24f4da1de0ba27a5c2251e953ace7a68fe304fa3aca7a6c26704ca3b827a5c65517393d0640188429e7f3cfc7a0955f20213d0696682651ea1141e224844b0a0e0232768cf411e963adc13f8ed09e970a2413e8ffc9e833fcc76582812079232e17d88ca9e631124225808d0a4e3cc42834f378ada4c12798d3970db6243c2844f2d813e03c2795cda30f8e369a78bc6fd0c9e1c0266fd49f19be146466a4efb88923ab40464ef99df24dc413b827d1d1d3be67708f5f04f24042367c6db011a1b3a758cfcf1d623b7c1338fe09d6309f41328eb09dc70a8c7b44ecf81d63b36009800b1d8314bc0484ead8a4e1422752cca90d353a7612b95e1014606421a4c73b0691340e25a884c98ef17f48eb4c6d8e6e340a635c7810e121ef2631d1151bf11f9e09487e68f6f1cdc3db4c6198da318463183d118d531b663683d5079a31d2636cc6d07b631da741c2f503c60d0267ac2fd0e1d222e1c3843e8f4f141c28486bf016a222c3d34ced80120ddc0e08cec92e71c6427c43d3878a571a1ddc711101109d6193910a84df0eec4b9826f079a0f64605426f87a62ffa136c26d04de3ce413a8e8284df0a1c1378ea484db3b8c7b0826d1fc90d3e67a834f196501fe1be807e9d33167c39b87d5240120ee098883a9cff57ac0cf819b1529246e1ff891a9cfb0b1c026850301d2284273bc62700661142738c6471ef9284604f80e08fdb28443f64e698c4608548494e53804e556a260c1ad09824e4271bc31502ed38862c292d4851f0a3c79b83588dbf1e043c186df26650e5e82a839720650b4e0d581ad05a5266e3c08783227e4cca1cbc3971fc518d6224808d11fa27dc36b850e8aa7266c37c86350c66154a6f5c58f0b0a36ba6f0c57b0f753736006808e90d304d44344d89851a3cd41ac47df8096192415187de8caf19048c744778cae11da6c3c8a51f4535767b882b7201934c671c820920111dd600987749a5f0b0caf0415b86ce056a695c2bf2bc134a614b82e49a4f18d4b044d2389323322690c2ab05c933f687282e499eb0d741a78b5483a30a940e84c658d1613443564539835a14ec29c8c6498d3373c1078dea98cb1a5c8e14c5b8cb20b046fc4c4d84062972366c2210d99212e3fd884a96ef0a849ea4b6b8c3a1ab228dc6470c3e)))) (q (q (ReplayFast.packedGroup 6 0x3b8408984792022399435790730a8e00cc89391b920da086c31092130ff243d40548f11000a026c0338fe30fe60a2c9cb88a1279e41da909c21b118248069e791cf8dd241da8dccee10226404423c8e650a8e449c35786f320e5449e23c86af20e618f4019844d20ce12ac26680b30ff21fd4864883108a217cc6938fe321c31a5c6d0c28b0d79349e04d938f048e3e8c14b829d0caa08948528f108d5f00cc14084d110de25422a3cee1202200cc7af8ef9041a00dc97a881f000a4ea227bc1cb030300fc0bb41139dc24044089818120c2436c664803d26ea3d7c77c91cf20da00c42df881f0ff643d427b8f1120ce03a491341818226404477081810a8e18f43578a0384c236944f3c6970d791b4e04c8c4d0096280a357c03b0d5e419c37986e920da41dc36987f50ff620c442189e71e2201346938d2981d2023a693c1f5044646e417249e78c7a429c1558fe305ca0a2c0fa81ca8da7191c01d803321ea3c4402680e9011e07d41118fa3054a02a487082e48d5f00cc90084f70ff21fd486488310d5e41b4310847f08a11abe37295f720ee1a367f1809b1595151e0c08ee10066044c8088df51bee3d7c77c862f0a2e207c410881b0ff6228441f90f509ee3c4483380e90de61ba4298906d20ee140410793cf01660b949cf844f052e0aa47f18193212a41542f189b08a2f3d7c3178033037113de90080b283033b840198113202241cc140862709a2060483385170da603a429380b31e2205dc3fc87fd0132040c86487e9274622ec63286af0d5a16342ea942b20ee476c34688a911561bb4440866d09ee151c6d08711133f0c3c3b546d3a0e6189c8088281006614c44cf8f1121ea1ff43f48c6520ee1bb436986db20da2d0c8e8499f807601349a58231011d145e0c090671dc241cc0898f5f052a145c074899f1e21145e83984d120220a0456141819dc241cc268862720220a040198113242202cc83b87f90fea207486487ff12a2145c23f906d0c9e060401d8231275e248c0488fa3008a01347888099054602f20c0cee1202241cc1408f5f052a00dc66f81f503ee1b6c6fc8fa28227349c83081811cca4044693906121b63d7c1068ef9088e279c77080271bea37dc839829508aa207c3fd90f501523c4404b809b1fc605dca4381ad0082178c089933102bd349e69390671cca40447708d2920e61bcc374906d23ca41da694d067004e0a0431384d101661fe43fe90c90fd22c64632906d0dda41da693d4c913cf40447708e651bea37dc69389e720ce1bcc374906d20ee086c9cf8fe323ca418486d957b0c763d7c77c85e3224e16fc407817f103605ac41f8d2921f1479610d939f1fc61a5c01384830c424f3c7b988bf11863e8c40d87f10b7e576c7af8f1105164e924f3d0111dc237d46fb89e720c2436cabd863b1ebe3be42f19127041a58848f3880f051a43e414b82e5072a2102693cee11cca009c8088df51bee41cc14091e520ce14c4909906121b63d7c14a820d08aa207c40d87fb107e43d405482e51e22025c04d829726963f8c69385e302bd484e7328281004e11342688627160e02ccaf487fd20da1fa43768c6520ed4796770901120e60a042679621160e0a5424091e4830b16e40c2520f88fe483a908c0b321a24f7a907c4cd0c424e8a0c0d57b03024992900c4cf099a41cc9df9060a3ef133c268906723d31264830414ba0ee39f4788410b8296042a8f2d0db20c13d860608f60a3c71e7c36886cb0f0a45dc99d89df04a1477e1459156a3af0c140bb4c89880e1b6464450df904e437a8e8d3931f45473629780f0a3930c3c14a51c38a5e477a8dfd4bb011546e61528fa2a36b57a483651b3a9f2008a34fc69f2bc9469e1258f60a3334ebc7284d8785320a7414f8d86a1f31a5c87c910f04bd4636a5b825ea3170efc5495151a2a229ea3c5c69f0f1546266c280b718412cce05b8b32a2f34fbc60c516f8972122cb0883a69e670804799516d8c0248628b1c3db248545561b7929ea2a32aa40318af8a29b23ec42888d6a27f48740638090a1e71ddc3bc8d608e7f148c39f90f289ff1b0427f513787de2e4c06d9178a26b121480351259bf203ba0dfc1bf0cf5361e83b8d871e21448e71c900709024012890c2250df5447e0469115819e3bea889c691009219341588cc783a6331c3614fe580163f92888c6ef01dd42fe39788b49fcb12ec66248b58bba22d2286c5070a1939de30e93de92971f344a549b38bba42fa4d2c589136515d62ba89a49cd311247f24cf5805639a24a8c4d11ced1e1e3c38cf48b7f188c4a844bd8a4612f2050c5bf0141442e36886cb0dae023430c50fb898651ea09dc48d027522d63e788b4a1e30a8cb0944fb8b2e13ea85fc7cf2b2d027604e90be87db1f641f6473f8af61cfc90b46c5856e1b122d6c5ad28f1056e09a815aa1df1cf44ba50e5880e1b7217dc2fb2351435629690d48e8b179c3a292d8a1874f14a3c49e98dae149cadf89e90df93f9630186131fc9430620386d9019a3222855d1bb2a711b7e224844b185d1b7636f86dc84a30a5414881c7049e094426050a38de603d284fc08d0a4e141a848c52d2b1541263e587d1189140d68bb89baa05b0b0437150258dae50b265cc73923221e2465c4bed8d822fb49c54e3b8d82157c71d45878a1202322bbc5870a2615da7fdc08d2661) (ReplayFast.packedGroup 6 0x19401e84c31dc20a04229848f20ee09ec7d182030c9206e47f18e7d27263c4213dc03b00a2088c13d448fa0e600f403280b106ba3b842299011050241b42618e77119a1fa43fd8845091e3e8c10182a505c9123e01d803d0986088c1d38f11013202ba229c065202246e48f4435d816206a4032803d0c6e500c118829106ba193c376869d09ce111c9c196010c321c8438e859b23220c3c3b6435da0ee1bf483990111dc20194058940304c208c401d803d0986128c1ae8fa30c9a0e9c7888099114e02bc0ff87fd20821fa418893df0c4a41e21d3c04d1a510d76251805104f714b404740b1a0e6404401e84c31ebe09ec058833ba0da09167708031213616fa0dcc68f05324ac464640b1a0e640440588f5f04f618a4032803d09863b8414a84e700624e0c05992110bc21fe43fe907709d220743f484bb10ce1ab40fb868f1f464a5c7f1414b8d1e231c37040b1a0e640447af827b007a130c77082950062052c7d181b920da083c2df90c5103e1a2c34787fb20ee3f8c0588097252d052e018901104f618a4032803d098607dc3958819103e208441887fb0fd221cc0a541b980ca3d7c018901104f618a401e84c300a219549f4822b03de0e3c14b820b20820cd41999055206606e440c881f104220c43fd87e9048a052e87a93df02963f8a17ec15326d50196808803d09863994032835d04c2114c8338ee11d661a5c17e906d0436121419d8f11272e4e9483b8fa3054a394a19dc02701321fb4aed42fd9cca00f4808833b00ca0d74130845320ce3acc17e8fa3074e1b9483b43a78402012401e8ee1004e130c40982a5104a20ac41387f70fe220f40558fb505d2025c04c848122ae3c4483082c3218e08bc08e42fd8d2e18f40d48655044a1b9464890c71e56141ca6a82bd0c320bf41d3845598a21392229d1cf007a3b8426f906123ca114a1aec06506763994808803d0986123c8338ee1004e02cc3fc87f50ff623043f287ef1062210c26b84dd20da086c242866b05d63ed422a806906ba012478890411f4608843a344dd80ca00f419d8e65091e3b8401384c301661fe43f287f510621b9426bcee11cca404483b88131f461a3483b906705161b2478880ef2b3213d456241d383a60a647f1448f807a130c26f90611dc200b405987f921922c64229c6f320d9019619d8e65202200f426190731dc2009c14080b30ff21fd43fe87fb11821f9486487ef10621fa442184531fc6019483384e70be21bf4247906d0c3a086c9e9448f9dc20a04013803d098602cc3fe87e90fea1fe43f287ef1062114c7f185f11bea37dc2478fa3009208049bc80671e2211e427e923521b1123e0d48643088e1a74327861900860b041128dbd192223a44d6825f05da123c3b0878688a70a043478d2716d641b2032c4c30502114c83b8df51bee1bb4836861d04362c642f882e505d6418433384d709ba01947d1937905423c444ea905480cb0a5c2818f1100ca0a9c1ae90550d9a4102281c6590d3a140c27e88a516821b8a229d3df102639dc31386251f4641b483090790caa0894021849718ce1c9c4de4395a022047421b819486773994808803d09863d7c015820d1dc23be405983950ff10a1e01592ef19e9091e24b90da836740447f18f3f27810696311864914a622f445f88271036074c0009092822700b43108a3726124f3a085c33b0b0100f6770811308f2069483082870c76042c52c937520da00f48708fe3013640440d98da5106641dc05082e5108220f44608831048e17cc2fb86688367086422940a1853a0a647888fa304461d1a01ecf5f1df20694830810b26ea41b43118ee10062044c1438a590bc600f431d844708f237dc808820f0b7e4c8440f8821103641dc3fd88a1107e1a4c87a80a914a619a41728f11012e026c7d18645052e01340508fe3035623d485791928217069483082870c7606cc80890e11d6639940d981a520c246dc808810b042e114e3d29040821739947709011034a41840d991b7004e0a1c089847908a6210c08580a9012e026c1728fe3052e477a0d9cee11cca009c08984791ebe404477c820d0a8e3d7c0d98ee088a7009c2294455804e43d4ab48a36850f06948308113050e12649ba8700850f41cc0d29061088e044c23c8ee11cca009c14381a90086190c8db875b20220a043328f1108aa419c24b906d043618747b9871288ab39947708113034a4184839828720220a0422a91b68e273e8c02b812521a519960d29061236e3b84013810b21e9115601384cf0166042e3fc88050a7e1e94092904102163ca2143ce65004e11e47af82872022083422a8547903e114e3fd87f114a106960898ee110de40448dc90730c7a280c089854708f221bc7709011237241cc8fb84a320da18842888033088248047f181a5013625442eb86e920ee0a7c3488647159620e441a88c1219222e49e7866508a61cc410c87132411480631e90e0a3ef4044770906723ee09846d2940320da1bfc907939701323c428fbc4cd00662a9405985f30c421fd483688312bee349c7f151b988f21aba893c099241d21be2a38ee1022611e47af862f10de41cc8088ef9154a419c251906d0b7e083c41088a124012a9601984cd24da02ca4a8c033154a1142437cf5f006611e48fb8951050e21ba2a3c11308f23b8473290110a8e1abc839863d1406)) (q (ReplayFast.packedGroup 6 0xe05780030165171e2b985c70f69077e3c28783231e4ccc0ef81db08110d761838d09007a17c437e835d0a3e023429486f9060e10fc315473195ae1f3456c462b807a1c4c118862a8e2718dc389871d16421cae021855708c11c768e089f48e2717942e5880f09d600fc09284608c5718dc2f281a9007a0894340862b13ea17a433987b52ac615fc2b9857b237612e427585d11362010c0b290af28421022370c7c718911b369248653101d1a4676e82a51d291a36110843e8ca70c543b5435d86ba1be2201c403113517ce2b6856f0b83197c93b40bf813e02fa1aec30706ba00f424782310dfa00ec25183a70dbe144403086370cc206a428b821f087205dc081842f0cca360c89c8db28a2f128c34386510ca64ebc0bb8151024a27d42d285c122110d76183835d091f342421f435d860e0d7437e852f21b6427c28b803d035217cc10f848f1a121a32347c7d10f9636aa322c6450a82417a346cecb1da2392c81f903d28e640dc01380b30c4e1ff43f48c64891f436c2f8842b01d658342478f4e8ccb35d43e18d768c8b3c9c73c84d11e4910e62cd85e3087117ce37e835d0a5e145c1838637007a1a1c2f9830f101e44244fa45f386ba1bf429783070c6e145c343865521b600f40bb86450be60c54215821718f60494a0f905e8a2f1a0c183822f087e145a0d9c1b31f3e0a8c78745178d020c1c112822f21b6145c322c6451c95145e37e851106ba149c84f830721b6089431b803d0be206a40bb8103085619844fa86730f6a15bc8dd873d24064d2428b874f1afe35cc6bc95731ad5145e28b90751f420d64152824d1a2119167658ed1207e51cc7c38027102655d4059462b807a266c4fa435d860e34241ae415789a200cc2a0815686bb10fc1ae45f78bee392c0ff8e1c8bef085c2fb45479f423e5c2a08f1a86bb18ac2a38307007a19fc2f881a921b618943b18767061e15643228e5906ba52d2322c763085e2c0c8a8892922b62b8a312c6251bfe397c7258e590856134457d46258c4a10ac28194730bee0af455682df15a518ae01e8397872e0e52314cecb207a1abc81b462595522bec10b94728bef3e1ca398201155917ce6ff8e5f1c3a392c72c81ff0856134463d45f1852209a41ac4547807a0c1c1178681087e151a2e2d5f315e22c92280c5e7058614044d895e48b7f4c445e3454783760d64768842b0729145e76f828120e1140e20f8fea89c71dc42b6865e89bb023c04985a30785136e3f281b889af086c1008f9a891f123c70e8e5903fe392c188830f06060d747318e050c563922247c201042e3e747cb8f87005a189c188830f06063e8478d8f83021315043c6810888a715b43b444518fa61f4464743978fa21f4c592439596061f34580435d9cbe1e3473141e383c646ca19dcd151a250c961928e5d042e40ea192c21b0432392a14fcf6b053e0a747874307816200f213dc2bd087508361068e0f04363d62106c20f041a3972122c2bd0b89090e183820d03ee38720e9c227087d06e615293c283670a941558ef682bf4f348818036829717940af411d889230ba089c483022502fe15f959081630a1414a8358814306b43c495d681372adc55487c51569025e05192bc80cb011c05e403d807a130c6fa8df720220194058809720ce02fc0d9803b0c7a052c836809b04c2072c0fa8223045a3e8c050906109c6136c75993971e2231341518827107a0ba408e82c513621c6a050c6490c4211fc33488bd117e209c4358c4d08a23c44000939703a5026e808814b20da06cc05f80b100ca00f42618ee103723f8c050809b015e1fd43fd88311086090c17281f5040608647d1904100a2216c3668333072d06e631e803b05164e5c0e58f11044647420d9cef91ebe40440a5906d007a130c122414b817e1b9405840bf812e019405f82611df2500c37f40bf812e41dc05f86ff01620194808803d098657dc7f186911dc2349c04d8453106d02fe808803d09863d7c19d8f5f202241dc0a58f11017e57fc7d140bfa0223d7c0a58f1120ee019432a93e9045637e405f81b305ae082c19a9040817f41dc8088f110556025c83384f5007a130c15e90551dc2026405787f50ff61ffc44f8843017e1b1c1e582e68297404483b803d0986052c7d181f7054a3b840188cfd0165052e83b8065202200f4261814b1fc63b84018827a812f02c40329011007a130c26f90611dc200cc0dc803b0c7a025c1308eb32806072c83682231f460c9483b93971e2202641ae8c4c864b01940dc80b10c7a00ec04b82610396088c7d181f5007a3b8426f90610066130c1928f1101324f341aed57501550c9603281b9016218f401d809704c2072c116904104463e8c8088eb301d2027c21f915729aa0b0c8949055023a0c9456f40978162473c05881b90c7a019401d803d1dc2137c830803309c2136480884c31bea37dc13d8fe30d2e0a2c0e581f5044608b47d18395054a26c412e8097272909ee04d8a9c837302c401e8ef91dc2137c83080330986426c28b414b84565832058c065202200f42619073016206a401d835d20da187413d8ee109ce0a04223848f20ee052c7d182030c924e4c0dc8f111fc6013427e81752579123e30e8e772422233400184538ff602ba0a5d0732022088c3a386591e2237e41608fe31a02052a13dd07306ba41b430e90110162) (q (ReplayFast.packedGroup 6 0x3a8a40dc81b13e921ceb15956290df04948db486ba75e39fa32bc73724921dac90f865f0cad219e32486230cce4c7c9ce469f8f3e1a7c924485ba4064da240bc1eb03da004ca0647c58f6a56fcae447b9993257243dc47af8f3e34623c6d4a703e51c0671590a71c051abe1c094a68c531cec19a87708be3324c3e58c8286770cec3e887cb1a5911c62e385e911361eec2b79502869b143c40b8530851f11c429840b19b52366c6d785771b5900f67b38e38806b00f41a68035103602c2128c6490ccd055e02593f4806b00f4058848f04a200d4376900720160d3401e80b10cfe18a480284cb051e17c40ab843901da1bb448486cb0cee193c357900f24c60c24a5745f182ae02ca0fdc1fb1c710d361a6803d091e02c21a6c34d04a2402c01a803d01620e5c3d790090e02561c29690db200a17c4315861d0f1a3ae478084d101324e8c33193888f5f17c414780b10c6e27d4885873d0dda1ebc1cb478d8e8e39f47b882091c71199636c89f4869b42ec128803d006a19941a680b10f1a403c32087c502ed1e36804900b0e9a1e346c283970e024024ac3852d1b36436c802842d09063fcc1168e38869b402c3768683200e02c41188e3910b60d342f8485ba1b6401426584811b1e1f346c8428f835206b414748438026002c04848398e4206da41bc24f23f520d641a81f704063d6241acf2f041e3e6a419cfd905323e62410cb4109f9207e1f384fc8e57098412c445b8e2e1dc2128c03d04a2116c05881570e0214a459086298c861caa312c1651cfd17de56d87c315b1116e1288035007a02c42f8845b0db21b443148625225a222c47a84fd0026002c0f786e3012203ac2fb936c8dc71cdc74c831122b917de36b86ed0cfe1b8c86d84390bee064c5558aaf24fa2ab2312c629006a116c01e80b104a2189440dc1770ffb0c544cf46258dae023439b85f1016206a437688d50f5e1b8c33f90db0dae02340d4862511c2024a371c6d7011a06a433b87630606498a314c03504a200f405885f108b606a4368869d0dae023481a445b807a02c4247803d0be202c4128803508b61c043fe958701661ffc291869d0c521b8c162881b083e1302314c59f0c511ffe2ab91b68ffb00f401a825108b61c042f880b121b610e43ff852701660d743fe881920b63b5414086449037413c82984d11da520666d9844f1b05191632290588fff13043e887cb16511ff635f84fd02ee471408185e3085e36cc6c190cb0fdb35f43e18d7a8c8b3c1c9c98f9688b717c434e80b10352193c37686770cfe10e422d80b3147618648c887af0c891fa66a38c1a8f5f05dc07883150f0e13f2322c4c10856360ca398763061e19146d9876d8a32415a389d3db1cfd1abe0d491768d1f1cec1b4915c8c53529c18891948a2f47ec84e4501885e1302274d1fb033113065718b02860f4c6473f4251806a00f41288307016217c41a684c10d961b642f2843b07ce4632260c52d072d0d360d485e50e0213a431b85cb0b9a12ec0bf831509810c1e1288035007a0c1c2f8850113e90c1e2f2954d0be21a743718f170a5a1712128c251006a1a3c36586d9060e00f42f8834d087e071c181946904b10d3636b808d03521e2421f4251806a1a3c36c8307007a1fa41a68d110fda0d6414885170e02561c314803b074e05dc18a8151213a071c36b808d0da21b2c0d4910b2376463c128899a8c5303ac36c8d110fda0d640d484fd013e05dc3c28315038e130636b808d0da21b2c8dd84c11335145e1a6803d006a0c1c34787e90db234443f6835905221b440d486370a2e1c4c23c85e3236e1db46fc87af0c5218ac0ff8e951f3a1abc7cb42518dae02343688251243625d23fac09f031e039a3b6c76d00691fb616d862a869b00f401a83070d1e1fa436c834d1a211fa60bb81c30f8b1b5c04681a9062a0c2493147af8dae02340d4878986060c44931476d8dda03d2389c6d7011a1b4436c85e92216463c4cd853b0e251c7649b84ec8e273ea445746a181c6489427e468f860e123c332429d853a3bfc14c8ef68ce30be41a3429d853a3b8a332c9f50079145e32786370d0d1406162843a892f26c421d4451846e1964af143959e5e3bcc7ac8f6f1eb90d7634e865920590d361ca82df08a1091e01d940e821323a41a34035807a0c1c37c80350212055e33f8681091e1c4a084c6f9006a0c1c37e835d20164034345803d048e40140848763061e403c7908eb90f1a055a084c43f0dfa1be412390051bb2402c0d48eb90be21344059821f2492583c307844b023a16ec280808c81671a3c3324035860e123c37c86fd06ba402c806868b007a0c1c01a851f0a5214b4389808d0bca18dc8068dd9035207d411882251c723dc44fa80490f3a266c33980af22261ed414b82b71f8215bc2bf857b23763c0435080e302ca1eba01ac3070df21bf41ae900b007a02cc31b822f061e00f41a6830f1e4200f424b90050c4e00d41888303201e04247f8434d901e1c72059cff301661be431b86fd201627d4a3b834d0d0e19547b885171c72081431545178c6e145a315c45119061f34640434d8c6e06a43388497231e1ed4ab1873d069a403c18a90b70e510d363a7878d1b0a323c1a68d4281671be480582311c721a0c86d90051fe606a44fa94770ce61ed42b7857f02ba3ae40a6842d09a22e62057c64d198d) (ReplayFast.packedGroup 6 0x2bc01a80370c7a1a5c0d689f5147646440d2822d01f90696b1d89f482bf07ec0578035006e0a2c31e86970396002c01d84d702be58448b88aca82bf07ec01b80af006a0a2c31e81cb0076135c04d40fd89c640d201bc1fb006a02bc34b80370d6a1ae41ac86ff0a5a14a428f84d909c236e411a828f047208dc07e838301f62b8a07ec08d0d2e06b44fa9191071203ec8ab94d513620b649da8171232642642be865e81f7004c950403783f602bc0d680350dfe090c1478239046e115413081a5213e14bc07493bf02be06cc32282b1085e0b8c3a4838506e60b54420883f0c460cec40e87f70132092c12482d9006e43b4996840d1e3203ec07e415f9ee23d0c8068f0102be40120d2c45504c207ec14782370dfe17141c283890e920694280869184863dc47a188672011069675c8691034a0cec23c8e7f085e14c406d82d488ab00d405786970d7a18e414789bb08a920d675c8e951ede39b222ac1fb046e0ac61bb89f4851f07ec1218acb05a217c20d2c2431d723a547408ed90d220692117c65f09260a3a0fdc0af03f60ac401a95f705161a5c37985070a3a27d42e292a3013e5844a6a8437045e431c181916f08a9147614586310d2e06b4340866f2322072c30c917700161e1ca6a42b1806a07ec05786970c6236820fdc2b103f62bc405781ad006a1a5c37985070c620ac428e888b106a19bc30c9191087e1d8c21d80f1220e42541cf839b0e1d20d656585ed1069222e0fd82b11116171216aceb91dba3a5416a90f11cd9147615881fb15e200d437982b1015e14747968aac96d70f841f48258955b1a5c571451d806a2ab415881fb015e17948b0851d02ee054c21f451d8d2e57c4049961122ae14749da82d8955b00d431889e7015d0f0e2179622856327d40fd8035015e1a5c0d686f30cde14e41588dd5106a0f0c55686b926ea02ccaf784cd05a92ab601a86970c621af43798507035a137607892bd009a0cc21e1c67f1b6618c4379850723221a0404984dd0b460f0c01c8aad0d7214640594aad8de6141c31886bd113f1794a8d42d59d723a540fb8e80846b373c6ec82791b7d07ee11a81fb006a1bcc07a86810aa90ac634085f0846b27d411a81fb159502be55580ae823b00ec5b540af9b120ac405780350c7a06a416a8737023a427c10f8d2c823b49242e587370b8e00ec3718231045a4f6c32b8c6d244e047216acd89056200ec05781a9006a28ec16a804d113e03a437f86810cfe19bca01809113be1cd41c087232b99227e0268a3b00761ff422d803b009a1ff4116889e88b700ec31e81a903964e9c39a845a8ffb1a0433f808e856302bc6c482b109ae58ec3fe42d5853a0b5419d47fd8be249242a3c7fd101d0ac605780351b1218f40d486810de619fc33785071b3e17c46d982b1061e1d8c3b38aad0d7202cc86d91230ab2360c40c854704023962556c30f0be20d6486391230ab20e041708d831f2613dc0318d2689af2ab426b8f709a63401426690069a5b17cc38b865689af2ab426b4d2784ce38aa68ccedd1d46429c73644d789ae3872057c0af1557123c6c444f79cf23b542a08ede85632aac70e8f87042e3dc2057c0351b1218f40d489f50f3a13dc0fa8d27072e427c69886ff01d214b46948d2d1a320d6435e82b104ce1a240574d3183ea1e7431e81a9046219cc68c86890d660d641588d2d04ce02be7b48fdf015e38aa696cedd1d2a3a8c8898dfe9a3334647b844f793ea00d46c4863d035251dc6948d8909ee00d2694c6b3113746ecb1587b485630ac444d82671a5113de31e84f69a533da41528fde9a4f0a7416a8d108b8346ec2e04d199f8240348898e389a2b2b443e88ad88ce746ec339423586ee08d2229c4530cbd33f63e88ab499eb0d6416e8aa885633dc47e082b1201920d68038d811f31090e41a8f7126ca40220fdc1fb04863dc2632d62b2859232631382ab0502319446482e6998f0cd421d4a0394061f1264cc2d708e123d647a95112982233a47ac2c111e90a7e14f8da29927196c5ce4325864a40247f9821d1c7108361068f431c72085480444ed89da0f849ad4c8f845210fa646ce391e023fcc80290090ea63d9a642d005090640220adc637044a072c004803f02b64fca641c225094600eca694c67ac1a1b7c32a81ab231e266cab182bd1b79208641088a4985f00ec02882472afe023a5b5d3a708b51e4e874879303e52c661938a8e8e3f0a9438f881295e308cc21f4ae3ac2210ea339c6730f6902be02480ae95a727d436c8d1091ef0adc9fa42af809e23da14ec29d055d222e33f888b01252b2e6e487cd1b8d2afe55987cd15692ab6698820304023972555caab040207fc7254aab9c7208147f941fb848607ec7a14a9d80923ed2528c59b0b3e436251bc5bd157d28466ba87cd1ae51b8e2f4803b0dc61372257c59f095e44f469d4a038cb63ddc12b48f58cb24d8447a81ee93db1dc42cf809291eb004c5a088f493ab18dc3b549bd98a247124cfc057142125462f8960f0c55195e0d4865691b71f4c4f648cd9b4e39fa463c8db1cfd22e683590a71e151c063808e60915f22bc45c48bf8e46442a45cd059090a3962457c47f09023972453c3690ed5188e7368ef71e16219c77945f18be21f4464241b58c461d240da917683db07b40f585fd0012072a44fce370ed5226e76e8e950562)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d407786f30a5e08f486d828b191a0bac2158455a07e3b2c9cf8fd285d707d46c480ef044a14bc86d8c8d05d6210441e88c10fde20c468c870108aa123c3108483279e576c787448fa0ba4e7c7eb445591723f6a217c7e900690f0601890e2868f58546cf429d8582362212cc2211b11090e346803681c71a3479a40af844e03aa01bc347015e00dc36b86d9085e038c6c48e57006a00dc0718d890dca090c1a380af0db21a4c27e829d04b20f04a8a8713072d0a7601b80350dca038c1218d890dd213f40d6842f068e02bc48486d10db21a4c13086b70d72277c38b91bb279234541cb869f0e920e0c247862314b21b4c339845481c710bc1a380af006a00dc37489090dae1b6434981a90c7a442c8dd899b0a760a7407183f309ae1b8c1cb429d815e00dc0d480350c7a442c29d86930dd224248dd842f00760d1c36c84d703961b8c145829d0e61135e01a80370dd202bc0d486d1121210bc1a38693045a10fc26e442f868e02bc01a80370dd2242436b86d90dca1a4c26b842f0472362448884fd0d424e5c35b91ba89fb02bc01b86d9068e2a9c36b8aaf006a1ba437284fd26b20f042f68cf525e62a2a2f6d12d157d13f613086b927661c5a217c035006e1ba41a380af12121b5c36c8693035218f48dd899b085e1a8407183f30bda3452217c0350c7a00dc37284d7068e02bc36c8693085e2a9c14e828b1e5510be0578037035200d436886e912120d1c349842f09bb40d41cb442f806e00d43729288868f20cc05780370dae1b6440e804d068e13746c4434789fa00d431e8347106600ec0e580af006e1ba448486e5103a013422d828b085d19ce8938e9489fb02bc01a80370dd22424339843f035218f43c444e386de53aa1a3c0af006e1b5c36c80350dca20741a382391b1201bc26ec4fd013e10c4073434789c602bc01a80370dd2242434981a90c7a20cc043822d068e137435e4347806a00dc374828b068e10be2f68ad2868f00dc01a86e50c7a1ae414580af03521ba448486932376493c933857106160d1c21785ed8bda1a42217c035006e0f0c05786d90dd210bc8b38d0c885f401c7cc9039205e10bc1918cf8906700d401b881f8dd203d2271c0af006a00dc374843f09c619ca40ec035006e1fa637480f08e2f401c784906327263e62143c099050d1b4e15186228d3f40247cd82a31e151a4641990068ce7362421d881f01e1199617e81768b0f1cdc6c64395835a1a6c826883708150d168318e5b0906415a057c0af072a25641ca8035015e00dc37485c5068a10fc271c22d01e90d1601a8037015e0d141ca448f8d223ae21cac39505a202ba1cac035015e00dc3728acb091e090a1a2c6e527910a661338ed6846f3f6c1338ed8815f00d401b86e90dca0e5411b83450d6e1ae44fa8a3b067602cc271804d015e06a4145845b0e6a08b48ae87712736166c32b88191f2e0a647eb44e38d7202cc4fa86e90dca1a4c26b84af0be208e486d865701ea14021a2c395006a00dc3748693272e0d140268d89035218f401d81cb13ea28ec35e858713750d1601b80350dca135c4fa963b0be108de1ca80b5006a00dc37486e5059e0b1c36d808d09c61adc35c89f5016608dc030804d015e06a401d845b0d9e1cd41168383247a1dc48ae876b08c6360c2b88db3244e0c2c3228577068a03341d189570fd1138e01b86db011a1b541ca82c7052e00d434982371b1206a431e803b039640d45694237806e1b6c04686d5006a1b9434984d709c606a411b8665006d195e6988eb88c8b414476984cd209d138e01a80370dca135c11c85f0872b00d401b86e90dca1a4c07e80af035218f4271828b0d7227d414e80b323220cec3678383236e0e542cf871722b90e561ca88191e0d138e01a80af0c7a06a401b86e901fa1b9434989f50d7a138c19d829d04b63cac009837f137608ec2c3c315113d138e4fa8035015e18f40d480370dd203f434986d509c600ec81a81ca89c700dc01a86e513ea02bc0d486930dd203f436a84d7046f40d42f840af806a00dc37280af046e0dfc4fa4455a00a0a8c7cb43959b0636cc40c90fb200a3b547cb86d320b10e263e18a2a8707166c3908768845f059449a415f84c63f5a07ec4490896161a057c037006a1b9412185f0806f02bc01a803701fa54440af88592129057e01a80af0d2e00dc07e951102be1adc0d686df1135057ea8b83f104b103f6057803501fa0a2c31e80370d2e06b415881a50d7a1b7c00581cb05aa1bfc296839706fe195a07ec037015e00d407e809f05621adc0d240fd82be07d401a80af006e1a5c0d686df05aa1bfc117852d01fa1adc44d40fd86b21af407e936e845f00d405781ad0d2e00dc36f82d504721bfc1c186b70d7246ec3da822f231d0e0e0d686970dbe0b540fa8359034a028c9b7838301fb18e407e874d1d190e0e95e86bc85ab18c4339415f806a057c35b8037015e0ac436f81ad0d2e226a158c1fb28ee0a3e34f82c32c1d07ee34b81ad23764d54adf951882bf00d405780370d2e06b41ac81a5003e027c0af81fb0c561d2410f80fd2c5907ee12181b38de603c20d2d157250653520afc6df015e00dc0d68397043e090c67e8aa881fb4dbc30d86391d1a20d407e8f71201a3c0402588f681fb09e41ca4037806a02bc0fd803701fa1bfc296920081fb057c85d815f03f6) (ReplayFast.packedGroup 6 0x38e01b809b007a4f8c01880350dca43a407181ed194a39fa071c4e306de0c942aa403d813600c401b803501c600f41cb85c50e625304a88829f03b6280c14593bc807b038c36f809b006200dc0d58035007a1cdc92495bf0b961a543c086752872345437f829f0f5e097c35b86b9034a277c009800b2c4a1974aa5834d0a62118c2c38551101d00f63a480e30dbe07d404d8031006e06ac01a85f70d020a7c37f820f046e140438d9157121e376c6ec8f01201a402401e800b05724014801863b0eb626c211bc68104c20a2c2808f011c723ae480482871e85083e34b83852c2a10dc11e919105161dc438d890f0d7a15a42b584e11361038e0188037035600d4349865901c60e5c37480fd206907b601a86e90dca1a4c04d8031095e36cc2808e39226a4022071c09b006200dc01a94390b8a07b41ac871d01c507b6372943483b7195411281f31b12004ca9e410b8672042a0decc691bb1069635b86b30379026e04d81a500620e5a0dec1ab03be42aa0d2c09b006221642e240bd8ade154a04dc0bd006e069404d81bd00a243a42d186af03e106f601b8031034a026c02891be836758548c8915c82bf06cc135848302bd026e0ed81bd034a02f401b809b041a362415e8950813702f40d281bd03b61bfc0188037006a026c2a395ae8137026c260832503da0d6425290c705c214a471c8c851b6507b618786b905161ffc16b8335045e1dcc0bf85b90699076e0d29543017a00c42aa820d1a120c920dec1a5017a00c401b81ab006a1a4c32c82cb0dd21b6407e917101360834192863d061e18648c88383098206c435c85e5218e03920d8c0b3236e195c20f8644834b00d401b81ab006202f40d281b10dbe089c0ed834703a61dacb0a822303b2362434b82bd0c324644390923d22ba36cc6c180fb245606f422780b30d720c1ca6a41bd8a0240120d8c2230539069601b8031036250e40eb81bd2c1e06920dec035006e06ac05e81db03621bfc36f943903ae07d415e8d890c7a08846cf876b045e06f41ac8315046e05fc26f854d10f906f601b822103ea00c40d580350d721cd40de915d23e2140464641b1a87200dc0eb80310db20b2c0d2c4c10a02351480183c51f6d02f601881ed072e00d437286df034a18c401b8655006206ac33f80bd00a2024c9f487fd06ea298c01d8d890d2e0af430c870d036102f601880350de61b9436f8037035607b410f84c10cfe36cc0d2809b0c620a5c107835905c23c048068e392246401c75c809909ea011c01390c7017a362440086970fee1af426180aa841f00d4379803703561b9436f821f03da00c4260867f1b66069404d86550d72277c39a853b041e098c15e828b1b6a09ec3b1876706660ce4387887f0b9655b213dc8390a0655ec8914263816636cc16b8d89066a436c21c9123103210ac81b420f9b664fcc00492650a02448a0f6c0350dca0694318803700620b442e28c6707e232620d2c031034a1a041cb41b384c638e20d2cc8f006d02be0cf8c78806311540578037006a069413d86ff0a5a00c40d981ed1b1224dc40b41ed8c7a07b435e86952ac5069622a86df015e00dc0d58035006255940d981a513360af46c481cb001200ec0f892a30417181c35e41a58bfa18f40f88d89002606920d9c455006e00d435b86df035634a4018c03108aa02bc01b8035041606cc10786ff0a5a14bc4fa85f1092a129631e81cb0d7a0da425243299a4e37fa0d9c20b006211540578037006a17c40d986ff0a5e0ca424ac20d00a21992194c035006e02bc22a86df006227d40d981ab0e6a03ac028811c841700c422a80af006a082c10786ff0a5a0ca46c4869713ea585435e4329806a18f40e5803b064a17c2107c1b30069082e01884550dbe02bc01b81ab006a1ae44fa85f101661cd48ae820b06520c943b88923277e166c40c820f2009082e01a803113ea115436f803703561cd48ae86b9016602bc2f886b30d6e195437989df01de20e49ba88190cae40dc1058f551246168c7f34031806e02bc018843f198e3de213dc6550de64492018c03106b211540578037006a10fc24a86ff0a5a09ec31e81cb0d7a0d8c252c0090c0e07c224ac6550c621bcc2f680ef05ae500c9f493ff0a7236e419c836f10da1a1a018c455015e00dc01a843f00621bfc297849504f709ec6c44495a356248c07540318d721acc35b86df0356195437985ed0c3203bc16b853b26ea4fa49ff95f722aa0ce43438479094a12542c08dd11be637146e08de91bce00c427a84cd0c5e0e922f6c6f30f2e03ba27ec697051618f479544dd806e09ec555420fa0b2083c7aa4455815e00dc01a86591df61b9437480ef00a237e40f886d90582362422d944f13e90bae8078f851eb900f601e8f00815f0bac0578036885f146428a8d6684c738ac1318e0e82bf3d540af900485d70bac1ac842f006e00d421f8455044608ac79a86ff0d2e14b435e86010c7258544fa84dd126e19ea26ec1d725064da222ac035085e0bac1ac81f501de4a8c379852f047a436c31e89e7046f323414f8237091e11543a9842b1e9a188433586670906191c730448f891e3b52175c42f1df607d401b81ab006a098435b86b30d720bac111822b010e4efc21f83c30782226c26bc6b913ea02cc39a962f10310f0676a8f5520b20f0480242eb806a10bc01b86b904c2)) (q (ReplayFast.packedGroup 6 0x150481342ed8b0a4f720a8c15101d50bae3ea93590f5d09ae25b826a85af1c9c2cd8768859b0d943ea89bb21d6493c4c387230e4a18d416642d18e46486a166d10b03be4922164c7d513750ae62cc80870fae1a0c2589488856b053c8cf85ee8563067c59e429f8e32064a08eca7706a2047214ec8b5032503262f280c8851f04947dc42298e5e0d5c95c4179a6b23a742bf87c4819314b4aca80f501920cc40bc812104510a1e0c987112a0d09ae36b826b0f6656fa05ec6d907e20b4c3ec86d923ea0fc495786dd0b7602f213dc3f113021b64169426b8dae378493f4243889e176c1214263a6b21ee212cc44f172d090e233887a83bf077c2f9423d8e3217749548343265506364ab818c80b7177402d400f9f72003c2e6800913d508de092819284570144048400f9f721734198800f13d508a6088933081cb1774625854302061134072420f990202dc5e8420d96662e7a105c09f057e15920e9c77f236106360c68dc31a6d06d6582809381262a520c6c7a9031906c69cb9318834b4c4c752418d9bae2ffa0adc72f23f9047639788b501cf46b40c940e38796462a04dc13d0815024e1eb8aea80b7177c076403d8bba555a01bcc1b18461b045fa40358bba1c642c488ec806300dc0188057006a00f43a3805b01c64f846ee809b01ce1bfc0748d89031a267c87485230125039e852865b00ae37749f08747023a4eac4fa85c70dfe03a461740e3806e00c415f8d89006e00c401e805b01360b2401a80e32aca324c95740e38c7a5004359803b00ae06ac4fa8a3b08b64e9c7a583691fcd016e01b8031007a1d1c02b80e300b63774073820d0c5617c41478d8881cf00dc018803d0e8e015c02d8ddd27c2038c0738471066a0c94366862a81cf00dc018803d00ae016c6ee93e101c627d42f883690649016e01b803105920afc071803d0e8e00d46c480e7080627d44a8873b00b60da43479119064a36cc37990d92246140c260405b81ce038c01b8031007a1d1c20182bf1b1207944fa873b0592254401a80d106d21a3c88c83251b661bcc86c91230a0606941ac805b00c63e4c2d1815a834b038c51d8037035600d435986b913be038c0598a3b007a00dc018874712a227d40d58035064a06cc41c86f303da06c4217905681cf00d40188037057e362431e82c901c600f402b81ab173a4fcc30586dd1035038e01b8031007a026e21f8b59087500f601b8031006a026c01e8223044e10fc0d2403d813600dc018803501c6069407380e3007a00dc01880351b12425498180be81cf038c04d803d006200dc01a80e7034b36240c6c6c90d6e27d441082b081cf362402b9095013e4c0c0738527031a08a41b588a50dfd063694d954881c7026c0718243072d038e01b8225006a18f404d803d0062015c12189f528ee038c37f852d031a1af430386952ac607ca0c6c1ab0c7a266c35981a523760634b149538813700d401b80310136089c9338057007a074c2cd859f0ade1a043c98223087e07d40d58d890d2e1b2484a82610d7229641059227017e004491281ed20b206d47aa420b806200dc01a8d890d9209840d580e90dfe0f0c41083c11476135a04dc37f013507b640c80b283a7273c3c641bd915e0d120afc28b0d91038e40f80348137499c3408e370479016e1948e38807b00c401b82bf013600dc01882c9059a0afc0d5803509ba00f402d8229044227d4a3b87bb0dba15bc2bd863b0c721adc256835904d6057c17588db0e9a35aa02dc031006e0b3416484dd007a06ac01a805b047a18c437985070dba27d202dc037035600d431e89f528ee266a01ec37f006e00c416682c92c1e137401e946d098100f601b8031057e096401b8031057e026c068808d059206ac01a803d0dba18f4a85403d806e00c401e82bf0136016c4fa409b8446362202dc03700620b24166960f007a034404682bf03ea015c0d5809b00b608f437f852d0a5e02cc86d80e3266a2062071c48f2009026e01b8031057e096202dc1d7057e3d2c6c4403d859210ea018c03d013600c401b805b1bf2377c32c865d01c606f468889f5053e171cae195f1147257e20dec0e3006e00f404d805b1bf2196c32e865900a237746ef803121d2047404995f10b3e3624ae186290ee217c419d82b5037a042a071c037007a026c02d8df90cb2377c01894c10b8a37e432d80511bba377c1b7879313d9016e018805b007a00dc1118d89006a00dc018809b007a038c36f81d300a2089c11587932c2a06ac34b81b3232248ac07d877104be455c2cd95bf0d72360c19d8db30166113c783905d055640120e9c227044610dc6c48051044e08ac3c9822303561a5c87b81b324160c5a071c03101c6016e02d839681c700d437480fd006e00f4115809b0446089c22886590d2600c40d58fbb139e487c07192731b122d0417f835d283214241ce90fe81c71144874868501f6097c6c4405b807a074c01b403d8062026c071805b0b8a00f401b83970e6223d414f41db8bfa082a02dc0e3006e00d4018809b007a016c3cf81db1a2a0a7c43988ce83b706ac36f821f08e2517c47a829f1632066c53a405b8dbe06ac2aa85f7053e1a5c27e8db5041a19543188ddd1b7a4f6429c89ad0026016c176825f0ec21d72071c03d013600c401b81ab006a19649f181ef0032038c37285c5157e0e5c106863d07d9) (q (ReplayFast.packedGroup 6 0x4941878e2100b60a5435281fb065d056e08f807f06ee05dc1bc91d7061e0c4c14a815b1f29047e03f837906ee4ec203fc363023e0de40fa837b039e05dc081814f0696199409291d7061e0c4c7108295051a056c1438c4518262cf46038c49188230cc974807f02520f4489785d5259e315498d92b311f223ec61585110cc219b48cb880c850f3884972819b02c62f1c5c284dd176a2f0c5e592e929da0f3c2eb877f2a6a4c6a0e7c363023e05dc08181f5029e0d2c130841506f2199409291d7061e0c4c710805b052a0a34352815b039e0a1c197c77900fe0cbc2908469180a516c60144698ef204a41e8873308d2490a290cc4728b6310a197cb3b28b62ce2143cb3118223054607854d0af1073e0fa811f06f2475c0bb8313061e0a54146815b0d4a1994092805b1c42040c0a7834b039e07ee0cd877909ba07ec143864517050a1e1e787332486530c47f8511102a03c405a95de83f72f24a2d8bc4839f14240cd8b910c6a2de20adc6b30d6e533c0a788fd0fb2266c93181fb07e203c40758ecd04bd047e1bd811f1542047c0cd85be823f0de408f87cd2585047e33283790cb2053c08f92c306c60de41a5815b152229bc55192b507a24acc4d287110cc6064c7188599152d056e1b183790ef20d2c61b92cb02b610ec20987790bb2163c0cd8a8914fe1484a6186610a22145437f86db1501056e1b1837908664b2c1a5858f03362a2453b85690b36148409588fb032621443d29363065d047e332836306f2196496187d908760fc41db866b03ea2a445378a8f0e5e073c0ad8c5911ba2f8484b811f050e2a5a335c7d908760fc40cd8a7514fe29dc5a2884f099251940c9466582ee1ae48e4465986f2053c9af42b58bb2164415a465797ae066c5a746458ef2066ca2d8b808c6b066c9788b8e8c5317b4543462387ba269230bc3d1079a2b6a2f9c6170be63e04799429b8b120a6a30bc5f31c2607dc71345f39c8e3e047a84375950e0dd4542459b95122a1c4d28a848b0f47148eb8c50829f053c1f18249268a0e8c18291e68ad329bc53b91471511053e0a78569070e447c4a0456986f6166c0a7837718a6161c1c3911f10ea244c48f89470ad224f22cdc14f0b0e0dec6299481069626741c3887512f225b44aa83db134a25ba1c3c3e5027605da1baca77151229d40c983db1349053e1b1859b070e0dd41c385910b360ddc1a581290b0e066c5fd8bd7189250144298811154205dc081814f00c2018c98a80f48bdb066c55043878b360e1c1bc8b84870f166c2c385f30bda47142f185d302ee040c0b592bd06ee0d2c0958617070e2dd45a78bcb176a2f0c39988d70a66161442788530fc619b423292c723962eb4226859f0cfe3f3a30bc61706f2137230bd1c50bc616e40bb8103299e05ac95e837916ea25dc5e58bb5178652ec0888ca318aa182e5de8bad0bef14bc2358cca8be7166c2df45ed86f22cf22dfc379150d166e1bd859b069616fc8e2923523ae51a462883b70336302460189a51809177e0cd8a908b7f0ddc2cd834b02ee48d48eb810328d216fc565819b17aa4bc45e945bf8b7e177c0cd807e8bbf066c5fc8573188d16fe3e6819b25e2310c2b48bf68b370ddc1a58177238a040c2f1837923ae51a462884dd076e166c5c18b870a562e022cdc59b25e22d3459d8b730ad62f222cdcb39178a2d2c2b58b708b0f475ca3445798e5a16442ec83310e3215d428283b5237a57f434584cb0c4e4ac442e45758e5a1ddc3e08719297e4aa22b9d40507b62154921456b8256453462e4569a80a0f6c42888fb23e50cb60e7832c8acb3d1471c40ad815a212c17945558502401a2a6cc110f8e30522a2c5450529151e00a8dcc8a8b071c5218618823f2a7c5488aa1023e2a2a29cc5110a4e4b6c3608c3a823f0d54954407fabce1f3437040738b3a047c03f8072890f432c9208486878f43641e383188a1706bc8e345099ac6357c3e18d60834b0fbc0d24503835e18140d486150e520c62280c7390a8912c62588b2889c719fcac344ddabea16fa26bc1a115f912de3e18d3687130e2451741b187fe06c2258cad9164a321c57a448fa30a123a17cc2f91ae1123e21c83ef091e20ba252c5ff038e1adca26449595b22ad4a028ae6891f069406681c52a551006304860d2bc61bc4a2641b1880206c41d44179a44605e2071c5db1111024e071809283fb07f44334471897645ba231c0fd2679090e289824282b70d5c0ad40358f8200d2089c21b0225116e02a87f4848f088c12344558af215d221cc6171cd107a60d681e8886f15cc65c442b8dbe2392104c2091ee5107e1048e528807080c3ef43ed8f0e19d43b743cb81b6023465443c39e6a53541424031806240421e0c7bf0061098e49b840904c50e1628c8af887071b6c28543338efe0cca03cc13102320d141b394f902aa47e4a59807886eb066c603436b8db644da03ec52f00fa523a1aec6b92b3e5654296913e859b0674166434d876e4c021a3c07b19d90d160988cb480f304d403c4343833e066c611433b8fb626ea19cc1211f7101f6297807c8137427404d8e8a866b2a1c0cf8b02866714448ee4079a2be447c03c43318eee1f0ca828034864b0dfc392867c859b067c59841df8faa1cdc1bf82cd05921a044ba8725249e266c3d881de859b1a0416643078232203a17fcf232036) (ReplayFast.packedGroup 6 0x4af43bb91dd01da0aec288932319c90c7e6788be885733404132827f1fdd0ad6248849d0b0109ae28f826a84a3081c1284229835a4aea0adc2651cea150475340cb84fa09c478e85411f8901fe144902880b701fc0ad843f02ee4ebca5d8125086a1efc3ed87d91c420edc02d806b27f6314c0818185299e56c40928111275e047c143819b01962fec6198c45132e1cb429c877b04510a1e5e3897717962f0c5da8b750e5a31543bd860a80d7016c0ad807f086a0edc9d7843f0fb605dc0928e210206533cad887d90f7e0444a5d811f00d6066c0658287091e134c06892c1182603c43968332850f056c0bb807f087e1efc3ec94cf00b656c4092811f020610d41db93af29760444035819b01961f6c710828725822fec6038c33132e1cb429c8ca3045303c40628c3a8197040cad8812514da31241c390a10a5e44cc03ec0c101e101ae4bb8bcb170a2f0c5da8c55175a14bc03e80f116ea03146518bbc80b7056c03f8435076e4ebc21f87db02ee04947108103030a533cad887d90f7e0444a5d822927f6314c1f0806b03360ad43bb805b17f230c44c98c3f057612c202dc77700b6032a15acc471886266461a832d0b62476a035c2b50eee115c15c8bc1172225bc5d98c5502c62eac2fb806a85731ddc02d872d09290ad64bc8b95167e2f145db831f0ef2058c29980f119a203145df422982b656c40bb812500b601fc21a83b7275e10fc3ed8e210206533c3ec87bf022252ec15c848f09a6034407880eb0a2217bc45491530802066c15a822924863012200c31f25be47ba15cc15b2b6205dc092807f086a0edc9d7843f0fb638840818185299e1f643df811129760ae40cd84c7050f4284143911f226610040608ecf01e1131e1148bf9186230144c98c3f188e328c258cc55187217dc614422980b608a43bb80cb8e5a14ac8ee80ed1322032a114cc090452310a15cd5b100b64ebc15c8bc916e625bc5d9877725be47743bd85112a5a2eea15cd5b100b64ebc96282b90eee125629591dd01da25b428885152a5d0ae69628b87178a2edc62a92b9175e0d5415c8b5088df0d7c4d242b983762ee415c84c688af2cec2958b38870f36ac6d88c551b390db62c8937c865f469ca5b42b580c230d46048c430252315415a8c2d06a6021c5ec431f972a2f145db8b3f0ef2058c299858518aa33445d78525177d03460688ffa83f7357c6b08d551a0a35446ad90f317d9078e4c795ac80d72dcc0358bba82b701fca37815a839f2c7c0f1415b82b6073c62981fa83c7078ca99415b865e073c629807f27f614240ad951d234218a41b684b1023e2b6458a8b29161a115c57a415b863e14240e7807f27f6314c2808387076e0f840ad8c570bb211bc0cd8a99152e2a8c5478457152511be53e8a7f14ea2a2453c84578a32347a196cc43185a25cc61a415b8bb2163c0c9871908de1ddc39691f302b61df48ee88f90cda150c23f84cb160d0c7e0e78c530a1214041c383e100fe4fec21f831f076e12c419685370bc6115c2cc94b70a42066c54c8aa3151e242c3bb88e90576125454d45218b3214dc53f890514ea29e454488e90ef20aec5408495894a1d1439f432d832612540cd832d1545125624a8a748a1305dc28486b9052a2c8409290d88a134af42e685e52b6914060e7807f29d512c6a6d81ce88df2c5c27c8b0e88d307d423741cf88d2073a237c35300c62912234c07f28dd0e1e03f8434839f51940e7832f8f7e01fc21f432d96ca2692143c07f07ca10d20e7c1cf15ca073c59293af00fe140c23481cf065a2a14a5d893d034a0e1c143832f13550cb60e781fba75e4b0a0e7c1cf15ce073c234846f096201fc28194bb03262ba448f81a5070e2b3c56e832d07aa2d920e7c46908de12c4a5d807f0a064ebc1ab81fb128206941c381cf065f100485d41fb88d211bc258819322fe23748a983570ac601fc4308435087e0edc1f2840124862bdc0fd832e89634ebc5438563275e01fc21a83b707ca12541934401894a06ec200885b28f9125608f8a89092a347c53c446f896211bc2f644b1a75e11a454392c51c4201fc54493fd0bb21ddc8ee851109624af435c8a368963176424ad1f311f219b40c98a7f0e324a44265877c88df177c0c983572b5111a603f94ee879f1c643be439380ee11ba18fc449089602344fb954681ff0c7c07f831886eb167c280415b8e5a1c643ab91f2829f175c904411f8bae1754076407f829e01fc08f947102ee42841bc837729760c3c97e80f11d8203aa08fc37706f6047c55a811f00fe053c1bc94bb02b64ce46298379133a0d2c0e7cb2906ea12c442a8494823f01fc629814f2976267499c834b04c2047c0e783931342268c6398c7518e2069463089a48727314c1c9832f15650e4e63083d1087226bc0d2432f8326269455b432d83262ba456783d51349073e0a7807f2672158c1bc94bb04c2047c0ad8c53133a0d2c0e785c503f62b9402d819325962ba45708acf0a0a15d42658d1e83f707ec143cb270ae62b5a0fdc12900b61cbc0c986170a661c648bf823d0a0a2694afe88dd15b62c5c2628c5907260cb20e7c34b06e9056e21c83ef034a3a2c0d581a9035a0b4c6138758823f0de44ce9339069610542848af303262bdc2bc8a7880ff0dec1bb837900fe195c1b1834b029e047c1bc807f02ee040c0ad8bcf0cca)))) (q (q (ReplayFast.packedGroup 6 0x6744a7894d14e62cb4b1881b1093a2d4c5ab83af0faa1252079c0d101d5039622694c680f3003c4e989d1159a12745f7406d82ca2e4c0469286801f0c7c0bb812100f201b45e693af02d6003c0ca858506b2067c4a7894d16aa29cc1e287332142273489992bd068e457c0608b5d0a2214542318b5e80db4ebc036800f280e0652044caff0842269203cd3af139a003c0ca8079077e02241d78aff2c6903560ca819f14e501e6007819519822af40368bdf001e1e7403c408980da003c0ca879d033e02245ef89b9136e2d5c55e8345249642e2044c77f275e003c0ca819f00da16142ea879d129e25345968a7302ca52ec24e92bd16aa32d45ae83d30afa47ec28a8511097e2d7a036c00f033a0652007c46900da003c0cd84c6801f0224a6d800e811301b42c285d506b2022406a872d01e6062c5ab94ed298623e428889cd0cda16141ac871909922d742f280e4831753dc00740f3833601b206ad2d100d90226955800e80db003c6298a8d08d2003c6298be30a7e0d644348b2d00da23ec45189cd255611ac5f5838f0e5a0d7c954406d939a003c629846917c621a4596841506b201b49558beb0e5a134c6259295029215e2036c00f18a62f6c2348be312f616141ac8a5b17d614040f18088801f0d640c5800f1152454c03689cd18ba490c1db843b086a14043ed8377003a2faa036c00f1152454c0c5835900da31744e6406d951a27340799481001e22a48a9818b06b2458c0368b53193a14045b1406d83160d6400788a922a6458c45688a322fe2ae464e8ac8801f03cc23483592856003c0cd958d00da2f8c560843d19bd01b61ac800f033650ac28880f30b0a01b448a8917151a2b0c8d2930d07ca3a2c91f857d158a48541b580d501b2096c431406d8316003c0cd80f30b0a01b404483e5278e0072044c35917ca2f6c91f942517cd01b64e6853f06b215cc0d2400f81e611a40369481001e2a34a6c8be2801f062c1ee806d08d20d64a1585850baa14fc0448ac1138226fc0078bb119a6273466c871909a655543be408983160f7403680f319ee01b404494d9158502260368359285614442c2923f011253645624089831614fc044838f0672115c4438ac888af0d5422b4339aba2354a036c46901e6062c1ac85850a7e29cc5ad958d16ba48fc5af9425087a27345a98b2d22c601b447d92d110a22d140d2c46b071d062e55d8469195603cc1ac9541139a2d540c58501192e32ca0c5d58d195a16141ac923f033632bc21e8bdc81e706940798ca703160f5c1ea8bdd28e232520c5c1a501e627342348cab0a7e11ac64b94d9071e32cc2378b5481e703cc39984690b0a175429f853306b20ce489783d111f623fc98d88a3031611940b2801d08d64af4a4f4339939a1ddc39984690b0a17541ac89b719760ce48ee851503c632f219cc3dd1ff251c45ef40f388d216142ea835901e617bc4549153225e32ec297833881e71444234853f06b2273419c912f11f6228c0798465003a11ac9918cd488d74bac3418087277a4c9c8db4465939a2f8c64b94d917d645fc59640f386b244bc47f881511f21ddc28887330b0a1754299812b0336058c93095df10e2119405a84b32b2a03cc3d38cdf010a2d7a19cccbb197e4c8c5ef819b2a822d5a0d2cabd15761ccc2c285d50a660d6489783d111f623fc98d88a310a211ac2778515011a2454561818b151a05942848ab9067206920c5c8150256058c0c584f30fc511ae2ea85850e660d641e8931b0a2244bc47c877f08d214cc5628ac108d61484546812b02c655dc3d3452186b244bc47d885111460dac55c8509a75e29cca02838f12b22b248bf89cc898f4ebc5ad44698b0a17541ac93af08d2131c4e6871909f21404a15938109a6150c23d844d16ba46045af44d38e5a2234336915311be134a23dc5110e3214cc6258543028611ec47345018e5a22a445691531146134e2d9834b2551131e2638501275e29ca263d3af14e611a40b2916b082a2aec1ab84c70cc60e3c1bb8435076e115a263c35906ae4acc2bc89cc88d34ebc23c8359098e134c3ed8cdb02ca45ac2848959071e2aec1bd84688a134ebc2638a728a03066c54644d39592131e2c285d506b227343bb84c7192e2fac0b2916b28e232cc650873307b6477486685112646339a263d3af192e4b42036c7db139a0d6421d946f12b20f841a5838f0ad64cda007c5e50a5a567c7f2806d2282003a258d31307963a2a24ed4bb214204f4a7c91fe892b0bac7f18d872021124664b8194864b1f544dd879f064a22fa247c37f2001115e4d289cc83a70f5c0e9919a880345a417a836905820d021f6c37f07d90d1e2ec94dc86671b5c3ee432da1424cd218fd46502e70c7c5f489c7138a064c0b992052c6232c4196819526a20d1c00e432d865a067c5b04173865a2d84a62819302e60cb60c9831f17d2381c05a89c7138a0d64a708bf1019e335c076811f2186339218fd3af19e105ce5b0817319ca56cc67794bb138e27141ac81a523d627340b28c9f076e1ddc95e82bb01d905ce677831f19ae1654a5d89c7138a0d640b9811f01da14642f788a922a6066c5f491eb139a3e941db924319610c7e18f89cd0a5e221c1968cea863f17949d79161063d0cb69d78b612976271c4e2858f0bb20d640cd8be918a64d440d291eb02ca33bc6a08c9f076e) (ReplayFast.packedGroup 6 0xa6e008917683c7004446a41a5802246ea0a5c011231d050e00890ae823f004485840c980221862011c01100450076082801d0f8e1d2402d800f01924af40bb85c90b8605a40a5811f061e3cd208fc05b257a17242e180c902d2052ca3294bb001e140c0c285e503c609a40ca86f519890326008801f019100769d7801d1796158c971401da75e016c007801d2b1a2e543bc83b128ca05dc5e28103112100760cd958d0bca1f34a329161182a310c3bc87190039041600893af00b6003c0828bb7149e36ac3e6811f186a314c69f872f06ae52ec4ce91eb01da0f946ac83b10479047e9d7819b176d04160828333063e0414199801118a634f4a388d1d07b61f1c52585970e5a52ec4ce91eb01da047c1f285331aae25a498d912f256611f447d8d9110a211aca028c8a820b0ccc19c81a5133a03b438c85330bb21f042cb805b001e1404269836d25ae53f423d8511020a05240a188e7053615d427886a70749069602d800f29760d148f988f911f644ec451831d071a0ec4198880901da1c448d6816703490c76606831d29ee03b48bf8c00868b0edc2ec87c10b2e1cb402d800f278e192c6378c0107a2303491a80ed0a661c6426992d729fa4aa414d85752412041446e86a708f613ec27883a48673066c199d3af0e9213745da8345076e10d419c80ed0e32134c96b810326520cca19cc011076e10d49d7896506710d169d78bb523e623e489d834f068a03b21a7d3af176a47cc47c866d0e32524c96b4345802252ec9d7896500b6003c99a9235002a2e340d283b107750ce61968333966e0f741b18b7e863f066c619431da46a26740cd8c0c857317741e74291a0420a447fe42959ffa0a5481042b3a04240241448ebe852b081c7bd41ef857a07ba149c1db2b7907c62fe85ff04ba004c0f8427380b609ca142c29504e70a1400740d59f923aac13e8fda811b1cdc39d840a80431e148a7401f835a06a4a678f35001d006600881ad25390046a3280d5011a112c1399477052600445168a29144a287438c84f9142e068492b87dd0d7e0c7a008c01110ea023422490b50872341a008c0d504e651dc00882b912820c7477d401185260234008819d131a445449840118572163c15980d504e651dc046844b0666141c84f92570a2217bc45491530672004414f80d504e651dc159858f0a0e14442f788ad114622ac89d95792aba006427c8a0b2afa27e200cca052afa27ca008c0d504e651dc0088021003e00645308b2309f228fa19cc3c923e50cce15c827301aa023435f83330dae067418f87191322447c0c9431f8526035413994770c26180c394808d088e422c18f908f1296148ca17431f888e035413994770c26180c394908b099a3bc218ec08d0022008400f8019019e02dc4ca42b981aa24f406a808d1df6033c66142b38baa176452f42918ea2409a139c29104e60ae402d8603011a112c307801f063a529412d829305650c76149892d063a035449e431d832625cc49842b9a8d6016c798860f0c060ace35e8194852309cc06a808d00220084224801f0032299452f8deb0baa0a44536872d128251ac84f90b5149a1afc43a911f132a0f7c0cd92db12ee14646a98a3c85270234223844b0a3e4432148c08d08961124148427381aa0234225844904e629941598291a9322502139c0d5011a112c22487cd0f8629a4a4c893c84d309a46d2418b8316108c214903c8317402c2108ffc81ab09cc0c580d5223e325ca1b42738316035447e827312f22ec4518427384e6062c224808d01aa42d443a88fd223e149c2f3844728d60a44a1d8e11176210444f88a1d2862146483d83d913110a4606a946b04e6062c04685270c1e180c49c895d0a32016c00787db0d7a25dc3e186a9211909ce0c580d5223e282450b898b1762066c4b0418b81aa447c504818b033a262a0c5c0d511fa447c0c5819d1331062e06a818b223e51ac67f418b833e112404680d5216a21d41e487cb0b1a427c35f911f0bce175c28c819d25b62524399943b130503762c6934e81ab03549d789a91251035602d860f003e03540ca961122e1035602d808d0bce183c224801f0c06006435e85e524fe062c3ed80d501ba0594981886484d33accad18ec6832b09a4148800e8317023428f86db0a0d05ce15c8d011fa209cc81440fd884e0f0206ac08d0a3e03f203cc2931442003a00ec58f257a05dc08191db246214443528a36801f003c9d7801d19b6035499c8acc803b062c9d7801d00f206540cf819d16c62cb40d89205133a2d5c1a78b5502e642fc4e64079a8ca01e20d2c1250ab6433c8ce952308be544c18e4079939a0074a5d818b275e05cc0d2807928d64af49a885cd02ee4b4c08191db0a22078c4f541a583164ebc281961d06ee0d8c4da407982e652ec9d7835900f2069418f84f90e32272c9a892d2863f270c9a8831e834b2d6c4e0819b26a22f8a03cd3af1c4205cca5d81a526a20c7c969871900f10c7e5ae819b17c90696225808d129e461c4be40798a660d6403c819b2a4e54345ab8b5f0ef2058c6684079a9764d442ec8b2d00f254745ee407986b21cbc1ab92090a2a2ac200ec18b275e003c1ac89d313a22d9c679819b033e2fbc03c819502ca0cb44e68cb7257a05cc38c801d19c613e42358cdc83174ebc007818b16ce067c248418b86b2273464b8195033e)) (q (ReplayFast.packedGroup 6 0x227449d8a4714ce0e548db801f25d603d4078806106d602d406880c5075607ec058877913c60aec52a474f8e9e1d4413486f10dc51e5e7a9826704fa3f5a259c4b31d911e4e7a982651d4d1e363c68eae8dc73aac3718ed88f1b3b0c1328edc8c23184427447899b7609dc6db477da00e0a0c7a4477386320e6c9b44657899a195a3b7c05b07ca0fbc290476784ee3a1214ccfd90532401a1bcc05b06f21d623b1cad715ca2c9c58d8ca316251d7603885a5055d05be0d8816e8eb7506c5514759a83a18a2199d31301b20cca3abd3af2be11d168219081040e3e9a39fceeb0ea23bb239dc5e5257a47140b482568e6b013439845d18302072a2b5c56b0ba11cc60bb92bd0072050a390c71d02ed0c962f283248e3b18f401f81ca8e37390c38bc2891bf51c4e34b870d8c7a13a2380cea11d6e099476546e384ca3afa2b4c53f0ad2443c12b46e18d2e165236fc2771e7101fe018807f1d8d134e8f384d324a51b7637982848db716e40d046d38d9e1be2366c7cb1c751b2604f85f68d7b14bc8a246afa2be51fc1dd46158c2a1aba229c73908a5131e28584c6868f1f0c1a346bba6ee01e2325c02d0c95144e2898d0288030fd420045758bba15d2238c47100b512560d684948c1f183c02d44ed89da016a22dc2c308b516562ca805a872b3cd41464325828605f2035c06b0729077e19281de8d730efc24846b78b763cea180c3b706011ace38492028a8f151c58183ad15e9151e1d983b115d5143602680188937126c2a3850c8d5f0a6c3c34301934a0c0429546a7960215d458246a18702117a34fc1110242006234dc5b105151a46774827f1d79045631e81148c9f0124411881282af18740ab44958c9e1252347c50701e11a360d28687ab0a0f12342c47f0c422a9233ec19f16de0b7c5a4467b847222cc2f844b7896e34d2339c7c318450b5637286f105a919ae5758b0507aa2b42332c05b1cfd185e01c944126d50bf601c82fd02a651022f6c3cb08d517ae0d292588b17067c59c4579833e2cba2bbc7d50f6d12e62c585db0aee113ca3c81472a9e472a243c7cd016d11a628a9524886f12d442686a5090d106e0808022811b15fc046876486bb176439691310836481a17dc57907510ad612e817108d105b634e825a82730bec09c840a821f14b408780f0822b18dc37d410f8bca03340d485eb0cca19ac006853d02da04dc339867b00b6185c2cd85cb0972190c0ca95e51196043c17d83ff06ba0454acf85ed056a10dc3ee467b8cca19ac00686798ce619d629684f709cd19ce31e81cb09e119ae06080c70352008c01f920c8ccb030406381a90382468c0114663862a0c2c8d446598fba27d413446578c4211fc32395368c97188424182088c8b1efc4fa92f71a2113fe39984fe84c345a4127834e83e309840f841b184c206c2197c26122d90a4e1308292801f0cbc0074635ab62003a1e1c261078508a6114800e80d701ac00741bf837e003a30cd2fd001d185e848800e80b7016c00741db84c2076a252c4a5001d098e130826285d70984175435d86ba003a309d59b001d05e613081788c1f09845b5460b84c25002276c26109d90e561ca800e88e3098423840a184c2028222cc459001d180e45b800e8893112400741e983d2003a223c447001d04fe09f800e8bef09848ab45ed99d2003a2efc261217905be130816e8b83098456345bf84c234ba2d9c2611a5516c613094d4877f0efc007459b99c2003a2ccd4cd001d165e13089368b2b0984b08458d84c226122bcc261244515ae13095d68ad30984ae4454dabba003a2a2c2612a2d150e13095e08a7f098448745259772003a291c6bb001d1486130871a885710ac007451d84c2500a28bc2612811142613093588a0f09849cb450384c2326a280c261118913de13090c68917098424541c5838a003a145c28b001d0936126800e8497092c00741bb8376003a0e5c2610395095e130825689e71acc00744f18d72003a274c2610d790976130825c84b7098412d44dd8d6e003a0e3c1c7001d0a36146800e84930924007424f849e003a264c1af035204641c083168923124400744c787921dba25fc27f1dd512ce2598eb504ca3a7a259c27d04e23efa17fd03d0ea241a20adc4b302b609f413f8ee71dda150473d40cb9d62032ca5884f704ce3c7c2a08fd682b70bfc144897e8197032c0ad897e896752c427b82811e4e416c2a09070893b0f0483941d382c6074a24ac69d01910046008849c865b00441964229802208a20e7c011039d1246008854481b3004406c4073802201ca0efc01103bd0fb600883ec817b004405e447d8022147216ac01105a911ee00885c0836700440d9439580220e52237c0112265028600880a082130044084446b8022145a234c01109d111960088d9e88bf00447f344598022478a22bc0112069112e00890e4889300444f441e9802207a2223c0110e6910f60088f56827f004409f4437802210da21cc01124c50f460088c4e879f004474143c9802246421e2c01113350efe00889de8777004499640c5802203121d2c01108b1087e008821e871f0044442413b802204ea1b6c0110cf10dae008932e86bf00448e94359802237921a7c01111d105d60088174868b004499a4339802247aa199c0110d35048e008812286630044925431f8022238218ec01111c5) (q (ReplayFast.packedGroup 6 0x372a05ec6bb00db1a743498078806b00f453d8a8700da2a1401a8a89023a2414a429205080e29dc091876506a21cbc0c9857f116a52a453c406d807a00d454488c7023900f601a8a89023a00f44b38a6e807b00d4544811d00b62a1c01e83b1250a29e201ec0351512047494280351512047453c803d017a064a01ec06d150a09d42c78a870ef2176401a8a89023a14cc01e871911d623cc44c917d112a17bca7e8511098a09ec53f406d806a2a24aa1811c806b00d408b8a6e806b04741208a7b00b62a1c01a83b114f20f8c482856300da29fc21a81930d520d2c1bd85751509045e08e824114f6016c5438035076229e41f1843529ee48d41a5837b14ee064c3118a84806b090453d811d150e045c1f19433086a1f6c1a58a85006a09b208bca87048229ec02d82b90d5229fc08b856314dd045e54382b914f2045c47c91430d4a1ddc1eb8163073208fc0ca4117848229ec08b811d225e29dc52d8c53150a53b453742b9848229ec08b811d150e241415c88eb22a60b6c53c912f14ee0fa421a834b06de2a14a76803514de01b40c942db85720b6c540811d048229ec4759153150e1ddc08b94f7116229dc8a38a6e85b7090453d82b911e645f408b8a8705b62a142c7923f14fe48d42f284d303250b6e08e82410b6a29ea15cca870eee045c3cc424181ca2a1a08eca87023a2a2412080e514f509061208c97150a016c08e8a8914ea2a1c0b591ad03260b6c53783df0a560ae408186a923ce179453f42db848205ac54391ad0326325c542811d151229d462983e514ee10d41ed834b1349090608e8a89192e2a143968a8700b61ddc08b8a7514f20f541d8869906b623e40b091ad227600f40c9411d85b60474120917314f5090653a811d04821f5454387d105be123c5384241823a090453c8a870fa21f541d79010848304ec16d411d85b6047499c8a7a823b2a1416d811d02770ffc09d8176823b0b6c53c8165082a2a1c120811c85b7199453a82fd05ba0b6c53d8a710fb242ea17eca6f05fa0cbc0ce8a7a865f2a1c53c83b10fb200c217eca6f14ea521453d82fd07b253fc53b42fda25a2a1413a83e70fb2405213ac7cd150d09b691a81928483481473f40e5833a4ebc537816501ca2a148d68193047b022438c816f882e0d72072c19d275e29bc0b285d90eee05bc1d792bd14f229fc5e6923514ee064c3cd858511f20f4c33693250a2a167c33f8a8101ca38b20b7c19d275e29bc0b292bd275e05bc53b879b11fe45f408b819d14de05948d68193285616143bb88f922761e6433685d914fe132ca63416fa9f24ebc0ce8a6f027a4274482816f150252ec06c416f833a4ebc537948d14ea059436692bd14fd04a61db812789622b4208bc7cb022e1e742604117822e0deca1441178f3a1712086d3af021a066c483410d822e249c17e8127124205bc4a28117124e24fc3e8810d126624342218445222e381cb0d9637076e02d448e84ff1231049e093890702de251408b8927121a0cbc094416f821a24cc48681650886049c4838e07016a05bc8f6892f036317948a5416f921a049c483911d1242045c493893f0fa2176408689331106220489d88a922ea4e04388892b18be3a640c98719127504a6a73893a824f045c0cf8926822f24fc0938921121a045c49d812922e62512094cc53123a14d422187c3275e241c2c88968824f243408b893b18a6247408689330a6a110c89694810ac646944a28907127e24bc09387330b221f0c44b8468822f016c2c7816f025224840d8811682df314c48e8165120614d4221891904ea01b4483819309f624fc46e917e8253163c0948117822e2512094c05b0482314c48e83cd052e0fcc49f816f07623f52086c90d02ca240c086893b067625141dc89190252249c02d8c5307e624740d88563066605bc49080b103020f34136412982ca1f4c0cf8907223a4814490891d06a21cbc49f83af047a04a219dc10d1276163c48681650a6a110c3e3833b1232036c7038fb3120e24744b488b112410cee086893b0e5a1f1c2c7890d02ca110408b8927033e241c88b832f12420fdc48e893f06a21414094432f82ca1f2447c913b127e26cc094d1490325045e29a844318a624749d78129120d0436486816512060cbc4938b93123245cc4a2833b120e44ac7038117021a036219dcc53123a14d42218591025304a449f873307b61f0c92e9242865f2434a7382fd833e241a0f8c789046902c60f880b10d2e016c19784e90c7a18e421a860f0ee507c61bb81f083f714dc02d85210b8202f43c541f183f610ec0fd805b067602c434b84e90dce15141b181f083f7016c058833b0b62006c00580130a421a5c274863102ee07ec0d684330ede0b1477c86ff07820bf407983788677016c0fd80b10d2e13a431c8e8d02ee0cec009809f0b0e10cc3b78ef907821e3c1d593af01d612ce30b80f087574ebc314433b81621b842c341fb81621a5c386805a81630e5471b805b072a05dc38e81f5252646dc0588797217600cc37a86f10dce07ec19d827d05323f6c32b8fde867700cc7e38fc90cae3f320fdc03304e2099c14c900d0cae402206ac0d504e2099c80440b180b60e540bb871d067607d4088830f007e0c249498eb10c7a12cc38081a70e0a1d3c21f84350f7e1f6437a86f10dce0edc27486e30f1a1a2434a861f0c8e) (ReplayFast.packedGroup 6 0x1f643df801d25ce4f9468f8386823b144402d82b3023a016c1598ed1076e10543df87d90fb6104c710832103e600743a592e726360e1a0f9c36110ae228433382511ce104161aa843502aa00f401d839b063604441f2805b0a7e14740f080db0e7604140b683bb0046551403b80530a1e14c437d415d84fa406a082c355013e47142e9805b0e760784768843502aa00f401d93af073a0e6c18d8111020646b41f083e707ca14fc111851d076e036c3df87db1c42057404382c90dde04149608387050e4ba40cd853917f504163ed805b0f7e007414f81f30aba1aa4082819b186107ce0f985a8853f345c6928c551a3507ce35482810ace346a00ec05b1da20074354873f052209f417f907082bb0ccc961415583c20a1201ec1e1050a342401e405d8ba2016a01ec355086a00f402e80eb01ea027c2ca85ff0dee016c11d85d080bb016c0f0815d1da205340aa805c82bb46bc01a4155829a01d419d811b84fa380203ac27f0e2d01762b28dfe807b016c01e8637044a174201ec355086a0af402d873b06aa10d40f084ed0df60d5421a835701d6016c0f08ed1057a14fc27687bf0fb21f6c01e815d07ca046c2ca860703e6017428785310ec601d4199411b802607ccaa585fd0a621d8c1998155262e046c970415d84ae1dd4395403d86aa10d402d82bd07c2095c051817d06aa10d415e805b07c2095c051833f07d60d5c3ed87d901d60edc3df85d3007a05749618629235a0a7c1a4403d86aa10d415e805b07c2145c1f584ed0a7e0d5c3ed80eb03c23b442b681770a1e0c542a4853106e200f43ac8347029a398a1abc05b0b7e0f84280435583c20652082d3af020a2eca1a4d35f0eb218a4995877911d6454c3d0875a868f18a414f92c28677390c0a68ffc866700f41ab94e283c302c495e816b00b617242e185e50b9e17040f086f101a907860bb80b1257a05ac02d81690786060400f85c90b8617942e785c1064a0c3c390863d02ca0614a3286610fb21bd43738cc506660782138cfc704e23af206ac0d50dc50cce0ec8332803b1f6400e41e182220e541848377035210d41928013072601dc1ac823b082607840b5811e86674fc411d430192020e5402d828506020cbe95e80b08603173c2e185c90b7a0e842e042c98d1e1bea146c7ad082108de1b990d684272d0c85280ea83ab276c2668f8d208d048e1088213024507068c48b028333012441181d482e30b3460540c78b163072036c06d035207040b88237018e03040118663059105c60dd81a90e6e0ffc0b8858d12360ea40cc830b0d3a15c41f6406d80da0dfc3ea86810da243ac22b4237ac6206ec0d481c10a120594880846a841f026405d41918bc60e942ce8e1f023505ee31384d10d5a4344001416382c60a0413e907282c73bbc13f8ee082c3122460c8c1709f230720acc56f0aa6069209bce51016e2cac10741278c7206942f485c107fa1a1a07fc96b1831039e1db95c504dd038614690f90509036e0d481ad00f102363be8ebc8037006c0bb81190ac639fa00dcafb011a2c041cb82370036064c92d86252359006e2c78adf0e5e0034299871909f22be406d85b903422bf428a95fd06ae0d5400d803481b700348f3817b15d605842e6877919a2135a046cafb001a24942ab831f032639fc0b29629001a249418f8035204a50b457e86bf0da21b2c52b829b1d322be2007c00d124a0f040078b010aae064c18f8e7f02ca4af457d8177001a1f5439b810318aa2be474c831322b9006ea5e8aa8801b21ac046800c801f08dc0bb400d801a539c5808237248e0382006c16515be13045828925297604dc06d83fb15d6003489783cb0bda23e4007913b160653a400d40dba97604dc5828adf024e00d42c88733124a2b4406d8159031e0364581853d160a52ec09380350b22039c39984c1124a0d1c2b98aa923462bec1c284bd1f962fcc1e4863f0c860dfc07f4159924a42742318511068e2c0a09bc92509620ccc06d4127924a0edc1ed81268253155c073ce7f02ca039c73f803516022c0c2608b05046e02349238adf065e2bea070cafb160a2c0439684c124b6064c2ed8b03046e1c6427c8af90b42038454a812915be04d40ac834b02c61a9c265850482530f744d2949b06aa2aa2070c1310602445a046cbcd0119036e5688afd15be059458284c11946006a046c00d15d605944929205291a04f458284c10cd62b440c8877f2976036457e82bb00374af457d400da9f2006c0b2811102f62c0c56f947f001a005449285e50bc62bec0c98585011a2bf40708da70251023658185e515f6178c0c985bb262651fc06d808d08162be48128b01072e25ca046d4f92626102c09b853d011a2c040b282370db605ea046c08d17e504a658287330982249428a8ca302520d1a197c73306ae1c642ba85050996058a11bc23702061d241cb8b030e32312c33688df023200d473f909702ca2b7c4698bcd291a2c14335852a85fb1e5c3c942dd8bfe097216dc541032506d61b483488127024c9f681b4840f081c9fa42b9901e437213dc29b0ed509d62e59385029509b60a58971034a1ed2120c3ad0766283a11ac59f046903960cf80e4846b1da4a80829a843b1dc4189876883e3168c350400b8016072a0b1c72d0baa1f1c9044123840e0874704411d8c42187c30e9088822f07c411a827d0506))))) (q (q (q (ReplayFast.packedGroup 6 0xa40898747015a1bea016c02d20b6012472f81130a5e073424e90690dde120c310900b20de086c9e788c30fe200740578068805b01240148113005a019c83480ad832a5834077402d821e14bc01640678cc200a408980671e1a1d1c37d4067809202d407740498052014408980490a5e0a149d789c88093012401480510356044c08790650df619549ba8ddd27d2416c1908edb050a065426680330076045428e81ef2c1a0934064842b05ee3c3438180f7015a40c2024c02900a2044c9eb82c1032900a6087802920b60a14a3291b680533e7402490690052397c80580671e1a03a476d819505921a1483240678c42012c1518c4d14ba100c415841510060f0476d80b7041d012614281cd1f3a00a472f810f20163b6c002c51d20ca11342668033093a1bac837800503fe40f4188802b0ab603b2002c2a5272a0b9400284db108100ae188830f13f641c2014c0290402402a014c10f0052012423c802b20b600b686d82848057192c2409069039a4192014c02d005600a482d8f5b10de3c9a024c04900ce1fcc45081a320d2294c10481991eb6187c83883110616574a0d1c49d0dd641bc327900a8227044c142417f883a414a089d00b021e06540dd81a31cbe07ec834811304423e740bf82a3054a3c34283906e83f7068c72f81bb032a3b6c80581f5021e1a0c11290db1f3a416c0e6906501de12042838a9d20de2a0c3f541cd8dee1272089c1a31cbe06ec0ca900b021e198411d81cd1e1a03bc297849d21b6058c08941cd8a0e14042d986fb179a149c10541a3837606548058223046208b47ce906903162974786850701d21bea0bfc06120d207d40e686490c96068c11d905b105a436c4508479062219a430f90708227416c089906e821f0a14087867502fe12742968def1be20654ac78a3702c64a8c02186fb17fa027cb0585e1246a00f20bfc1a9007607ec03781430bca05fc86a846e83f700ec33c410f821e166c30981bb03f60a34834828f27050a3608781fb2016065429686610df60a34786939318b63e72146c1a90e6907ee80581951db6016c2969065093a397c9518027030e07ec83486fb090a0b1c3a38f9d083e06641508321051a414a0fdc1870dd658348378f9d054a437c40941878402086c7ce960d20d1052e36c8508811b02349ae41278c720c541ca8db9022e1a5c274812702960c3423881fb1362061a0fdc315072a1a5c31c85e509d1052e0fd8127062a0e5434b863909d2045c6dc801f0bca052a0f9c01d087d052e34b872b0c72052c0f983f1078907ee0938315072a045c6dc854f060207ec38585c086030c541ca86970c7213a4093832509b215442a78301022e36e424b43258a9e154434b863909d21394186847086031bd4180847109c9052e34b86390b8207cc0a587d518ed049e18a83950d2e18e4274873b062a0e5434b863909d2179413b8ef9022e36e400f81270faa56340f941278d2e18e427485e52406049c3ee4277862a0e5434b863909d2045c00f85e504ee0c9490189f5024f1c2c093432584ee1efc18a83950d2e18e4274801f07920484189845f053615b43b086d50cbe079c1924277862a0e5434b86390e7613a2046c08d04ee09f4743433f9f86099436f433b82c202dc8cc426d8f7e0f1431e819480f3036c37c80790c6e09b2199c165144e4af46b98b0129760cec288851506650cee5808a27214205948d68d7f257a35cc19f942b115619b40bb810308de4b1c19d433f944e2c048508165257a35cc8d68d7f0f7e27d44688d7902ee040c2378437067703048e68d6a866735e4a6f80cf08c50c9e0e5830f13a90c6e8ac8c1684b31f6c12c93af282909660ce93af05610106020960a842b45e40cd8259270d0846687819f16e1048e0918211042a386c7064215842a1aaa17fce551c9e13446fe42a79d263e2c2688f9083133b1c7398ee5054e062420e8bf4853f016c0788e7e85233e4c3e58faa850f1b3c1e49341019109466a284b683e7097461e848b221d07863c380c882c7141c888407f82c601fa0abc1db09d2052c36587b482ab1b441df411d94020ec45154105845a182a01ec48b0ad500760f0810503c20a1401e805b003a182c2ff811d06aa1d5c2ca411d803a00f41aa81e100b64ebc142860b0bfe04142ca8013013e12cc0bb4105850a342421a401d86ee07d401e8355086a0554111801d052e0b0c08e808700b600f428e81e1082a3b4408282b303e605dc18a81570ea23b14144900e82af09441448e6b02ae3a420f9c05b007a14740f08415020a0acc0788f031ef6012c29690db203618849fa8e370521047621a8355003a0b0c1f183ef052e00f40aa822300b614740fa81e11da2047402d8415020a0acc0f9805b275e1d62128cf711e02055c80541f3a01e3dc4780900b0ea2055a08ece3702a90416082828104fe3b6474a8a5d1cd900760aa8e3700390416082827d1f3a41a452e8f0c820b39bc74b8a5d1dd5007601e8155044610d41aa81e100b604142848543003a0c9c07dc0fb0b4e3574144856081f716a42ae401d80b60d540828257014605f42e98155235a1cec8db93af007a088c28e8435076e07d400e808700b61efc3ec87db068e0d24961401d80b60d5412b80a302fa174c0bb81030e76150c2848435007a07843df80fb01e2144408e87db003a0a7c2d385a8803b) (ReplayFast.packedGroup 6 0x3b2087c4831db10436add8e38821700ec142410782d654c207cc47503ce197a07bc24b072903b68308e650902419a073c0d3049642a206dc01d063501b600e80690f7e094400f80bf22c216ec0369248817f00740ef407d8f0a1cdc22c857680d3007403e93af017e01a45ff40bfa75e01f40ce857880fb00749d7807d13de067c4a9407d817e05dc85093af0c2e01f423740bf81d605dc050d0a1014102ae36e80f4813300743db90dd031901a60cd8b7a80cb3ae4142819520120004018804b0df6141c0b18f01224e401427b808721b500c600e806505020a24142852f21b600c480286f70dde11043138033056640340bb86470d160c548078069143235946ba84831c7203a4780809901561fe43fd90c90bf622ea034c2850a5e436c01886f702ee0c5480782b30dde403432390050882007c03490a106620cb4076819f176a258c5d287190e2a120c44e8e3903ea4daa034c177033e067408c8b3680cb0a1426184cf00d24cfc025c0650096000205dc6050c2102d600e91988163007443540afa08a412c26889da815b007473f40a9803a5052050c0c108dd01a626882890502401200ec01d02d601a41978284813b05d420d4097824e0a12049c76b0ee21ce414d408f8e3a065202ec2950f22408c02e82071ffd01a668481f280bb3ef47d0827f1efd016e35b91c4808f09f41408000803b011c00e805b0c7a017202dc395003a02c402d80970b61007600e8d0904e50076a14805b003a01fa032c0650aaa3b5a032c2890d21012e80f827d1dd1011e00e90ba805f12ecaa8402d876e0e8c137402985e20ed2013cc7918f631fc1218c7c804b1e04877400faa421c2c3848974800f036c37e86f906da14c2002c6d90df9000624e801d093a00048378005000e414c00782cf05960b148058f0d1f3a3f743759069040619240ce809c801f0004837849d000a001c82987ad0052402c0c587dd001e2b6c0728ad8801f0b7c1bf8ab501ca2ada003c41d20150016014800e80030094000800720ca001414286bf00521bec37e851d044a397c27b8edb2b6e27fc82d4025800a3e7480580271cbe1c7c0bf802d000e3e748058005004e397c38f8415004a000435f8029032a027c16185bf0a7e11cc37d868114821bf2016cf9d000e41940028f0d00d2026476d4027800e000414286bf0a3a1bea012c285000213dc82d800720ca402c00286bf0df6045428e81cb1cbe0094240864e800300040138f9c80033b6c002900b054a0b94420883f0fca1fdc0dc80011491009e805802700b6001c00282850d7e00a40ca82bf005a0aa482980b50df500b68908aa6804f3b6c0039065000a0a1435f80291e1a026427a80ad1f3a009c72f900b05560b947a08064804f06a401d8223015d001e0038e5f0052009c81e814d00574ebc01a4027800e397c1428029275e00d40a3802c800f001c00e849c800f06548058005050a009c76d802f1f3a193401580471e1a4de404c88250fee001a023c03b045a0c448388029074e309c250849902a6416c793855905b500be142803b201600140148def1be2088c028824729a6320c2d08479093241a482d8621279e22844228d211e1a006409780f68057009c76d802f104a1fdc0158f0d0132001a015c027005e209c41e900b054a40f4002802b20a61064171402b805200aa017d00b054a193481e800500522ddc9e690531e1a00ae161818b15a1009e11f8285201614748348647004e08b4111903d1f3a00ac786802f20e2146c45e882716ee07448299031073616fa017c285007608fc28e9069045a40f41118f9d00563c3404f804d00320a943238029062a3c9c185903123522c2c19189e5276a209441682c309de211c42f9053220a1b1c177841907ae2ffa015c2a50c8e00141428ded189a012c4128829105a209c42388a110be20f428d9071062a3c9c1859031064603e417782f30bea17e43838403279e1b1436187530eaa119c0e9802b0fc623fc3e482e8805705140964027850a00ec0e5864109ee416c002828500522aa40c5802b19f5001e14280a9000600cc261939920b5001680581f5050a06a40148195004e397c002903d043207fc8348f9d0a3a014412393e90caa07bc6fc813505f21242002c285004e397c01d80051e1a3b6c0fa8029008e0c3c1818f27206203e40d3802f021a026487a87f9100a001c08380450282022a023c31103ea00a418784f702b633ea013c0051e1a402c76d8195055607d414286bf0052011c10b821b0402009c81e90691f3a18dc32a824519220c3c04781cb09ee0b8418880a10012056c9f9819306c657141b38128811f3c9c82981f508aa00147868edb01320a140d486bf0052016c0478249049a032418190530052043481881a701f21f8440080bb0306024c6358876811f0c0c15c880f032e039c049400583ea001472f900b030e0652002c285017e3b6c01481f50076309c026808f0b4237bc6f8900b032a006409780f71f3a080c834849f20b6139c00240f7857e318a05fc02903ea0a1401d8c27009a023c2d08def1be2128c24990692016065410c8203207a3e740858ad4816b0afc01480bf216602d4202800c816b402c0c5841d048a414a057c49b155d02b602582b7140d01a602582b71419019e2f5825c80931c642ee8794805b0c3c7934029809200b4077802d0092)) (q (ReplayFast.packedGroup 6 0x2b2006c02b001a0c8400d81d5006a0034015911d23c2064c08c920d248e16e441d820706a21cbc38c81292bfa2bb428c8aef0342022201ac00d02ca00ac0a0819f01ca00d404081b1162d0206a7391e10326445c0988e0712860c840b2820706a24b2c9788129025a164c0818af7163a02240409637027203620a0c7d1005500360a0920505a200320a0c2d1040500ae01581410279081e10382d1833e00aa0eac19f006902be0ea80ae842b1bec2838194803b007410a42cf803a0cca165c01d0675009e00e8026804b00740124211803a0842128c01d04a100b600e802c801f00740074189803a062213bc01d04ed058600e816082e300740b84137803a04da164c01d2825031e00e80c6838300740e040ff803a03fa006c01d0019006e00e801a8583007433d42bf803a1fb215dc01d0a8d0ade00e86728273007409c42af803a1912156c01d090d0aae00e8658855300741c44263803a098a152c01d0685026e00e809a854700744ee420d803a08320c6c01d031900de00e803683db00740f642a1803a17c2117c01d045d0a7600e8a10852b007431540b3803a02ca148c01d1b050a3e00e8290851b0074195426f803a09ba139c01d13c1098600e89d6848f00744fa4245803a32d2121c01d1a21090600e904c847f0074adc423d803a25d205bc01d016d08ee00e9386844b007446c4221803a287a10ec01d134d086e00e895a8433007469a420f803a3062104c01d1435081e00e8b008407007456f41fb803a35e20fac01d173507ce00e8c1a83df007451141e9803a35ea0f3c01d1b09077e00e8bd083bb00745cc41d9803a2e7a0e9c01d1741074600e8ba2839b00745a341b9803a35220d3c01d1711068e00e87dc833300742074187803a39420c1c01d081505fe00e8d1282df00745b64167803a307a0b1c01d1839054e00e8c0a829f00745fa4133803a3082097c01d1845041600e838a814700742084077803a1022039c01d0819019e00e8d4a805f4af42de85c90b86173c033802f00e60e52017c0670d6218ec26f801f09ee00bc3408a51025e0f240a786e70e4e0a6c86c846d21fa088c32f402f803a019c01792bd0b9e170c2e485bd0cb201ce0b585c080cf007401792bd146e0a142948643008611842ab87dd13ea01fa017c01f005e13dc142801f005e13dc95e863b0d62019c1ca402f805e1ac4142801d005e1b2c35892bd0b9e173435185bd0b861724ac6856901462ff402190d9055a059c0a188cd026601ca017c02f0d6a190c142402fa57a173c0d2806700ee1ed4885958d003a4af42e785c30b9216f41ca8043005e05940a1897503ba0d941a7867080ef4af403b80678b9e170c2e485bd0bbe028c36c806680ef069495e85cf032a0e5416a86e700861ef408280770476059400e816b028607640ee840880ef0e5402185c30b92050c03b82af02ee152c86c410589be4af42de830f020a0884181831110ee0f447b681532306436208ec01d048204720a9cf6d21f905463d883c4829f1a041bf84c6828f00741488d830fce09420a2c3c1236904f600e8334814f008c0ba824f014d02160428088826b12ac044412f86fe024a08ad5290509044e05e86e508a1036e8da86f5037902260a7812f01b604d408a80fd275e05140a88a7d028e23442b18ba9022602245d28585027a2eaa0a8c19f01b5053e9d780db033e257a08ac145022a036a0a4c4c9063d05160ce80da826b036c09a819f275e2eba09ac13501fa036a09ac1350aae0514097c12f01b5051606d8135033e4ebc0a28ba8826b036c09a819f275e2eaa0a3c0db033e067453e832d1669051606d819d0b0a155c3ce819f01ca2cd44af94bb028a033c5d2813d022504fe0a382f506d20e7c168813f03d1051e1308582824f0fd424683ce81b7007406d8d6b024e305c57c84871ad9049e00e8147142a2be40a48011024d052600e85631aca033c2174147803a2be400e85631aca051c468842e828f007490281279ada00742b18d65142a0cb46b480db1ad634cc39787cd0e32476c0a7810306960524ac0924d172d036e00e8a1501b6049c3ea873715f242840bb916108de16ec8af80c1285a15c407886ed043904f6850923f115619b40bb810308de4b5c8af80c10e221e8c0a84127803a04f469980db1ada176450a8d6f1b661ddc3998af9065a158c1768d65019e044c2178ca323ba0d3468540cf803a033c0938383013504f600e80db1ada481409e8bcd291a42b46b78db31a9a342c1db8af9003a158ca6f8d650576044a0a2c5e5257a14b46e940dba75e036a09ad3af033a067c59a8a7d12be0cb45d4823d175904be0cf93af1759049e067852729be15f4a5d8ead08c6172c8a74089811204560cf93af1669022608a93af0112267409340898e3204bc0b78088825f067c5d7412d8e5e0d4488b83b70f9e1c6497889a52bfa040c28a924723a904569d7811482531cbc1a8829c822b0454902819f16f904560b283510e5e04ec08a88b5235a049e0cf8ba8822b067c5c54113803a045400e8d97024e353c6b387d10226309451a8d9516120cb45e68d931a720d44ad44127803a359c3e88113184a049c6ca858f1612007451a8d67065a158c6c98d8b13661c64a4888f11b32228c902955d1a71049e00e81159ace044c61294e7033e2e9a089c01d033a359a076c6f10de6) (q (ReplayFast.packedGroup 6 0x50b41489139016500b63df82470ca21ed2014c7bf0df21dac21c8246803705dc00d816902fa178c95e801502ee03c4297802902ee005401687bf02320434421816d0bee0a1428e86f8805b046442183c304ae023a014c0890f7e00e403082970052046442183c3062a147438e8327055d00a63df810325060a8412380b3024e0464034814706a60a3a001c177002a00e40308103003e0d2c79e812502220c3c1828285072a1a5c2868029002611ac00181690786096c95e80ad137a00b4038803307fa022477c81470165000e00a81770072044418783950a1a007c014801308d6014c02882850d2e3cf402a82490006137414f87bf0de61ba416c847b00e60da4123400382ee0c3c1ca8055052e005401c81110a1a007c014801308d60c4c0928f3d000602b4019c01502ee00e4088830f072a143408a400380a2016403e80031dc23a3c0198e9a80fb3bf477a8f11006707dc21182c880070034038807d033e439c87a80030066130c6648f6480fb4fdc30d862d0c5e118484540599e0a3b1c7a893f92055015600a81770072044418783950a1a007c0148013009e0a1434b83051e7a097c4de802d020a01f4120402da38a16dc0bb8305137a00e4088830f072a143400f801308d604949d58f3d06d20cdc3ae80ac805300540bb803902220c3c1ca850d1e7a022c8e68090800f13740034015802a03ac00f81770142003200ac01501d6007c0bb81110232048406280ac804f0a14a8c8394802b4ebc00a80eb003e05dc056802702220c3c09080f301b21862013c16b015a0054075962b02ee04441878121060a0434142813d137a082c3648027020a0fe40d182470be604da013c0eb003e0da403e823e802b00a4075801f02ee005409281110232048400680d1005a0434ac68059004e0a1418a91b700aa3fcc7ff8ffd0f22027e09680a880ab05dc08c8055084651cc33e405582ee04640c780ff054e080417f402d82ee007c090811101d60034068801500aa58ac0cc819501ea0984a9c402981d6007c0bb834b002a044408c8121005a00a405681cd018a015600f809f05864254105810906120a12014c02d005205dc1a5801501d6007c086869f00ae009c1428315023210a40c780a9042e07fc7128e1d0f22388a013c01501d60b0c364828b004d00b60bb80eb029a0d2c01680eb02ee0484088801f07960682016c0eb02ee0484088801f079600b400a402982ee0d2c090811902220054075813d005200b602b80590d3e036402a8194805300b40bb81110232048409e80eb005205341014029805a05dc0888119024204f40758029029b04340ea869e805b05dc1a581110232048409e8125002a03ac00f80ad018a0734105802d005238e470b8dfb2b1a10840c780ff0b5e07e4a558e0b1c7a13f42688e42805b007c0bb834b024204440758119015a03140e6820b01ea04f409280150206080c0a6958d0a5e0224016818f16922d2c2168c54805b05dc1a58121024a04640568111027a007c07580c5039a082c101958d01ea14bc22e85af005a081431b86f30dda3a447be8f751ef617440bd41cd82ee0d2c0888119024204f40ca83950e3a01520d0c203005104f6075801f07960682086c177072a0c2402d405982ee015c0f5869f067a016a014c1770696046400a80eb01b2186418483150302007c02c8e391c2e391471a842106461c1401483911c52027c34f828b0212390c850810d027901661a581770852063c0ff8e191c4a1c1400681cd0642016403b41cd9c3a3864034802900220e44084809f1c29063e08c81cd001a066c0ef8059831e0162101c1770696018407580d90c320c240908015003e01540ca809f0d3e04240ead0a10019042603b8261021103662a181950e3a0e5202ad62b09e205dc01383090516016c00a80eb003e01540d8812102221bd43748273031e03642988059a142457c237405582ee049409084f122ca009c1848315003e015438783bf282214bc00640558ade15ec254402782ee04845098119022204949d5801501d60e5434f82c300ae016402a90950736563418c8639004e1acc2c085a5027f4c3c0064027872a03ac161909507360c6431c86970d4a4eac00f813f00fa0a6c1e480a30cde0dd432f80d9058216bc35f86e72002009a0dec1a3048e40020d8c0f5001900b614285af214602b200ac0eb02ee003407a802d002a1a7c055c195072a1bd43798652805b0054a5d93af003e050c0be85bb001a4af419c834501ea51b4075817708de1a7c0618195072a535c184802d04263de46ee86e90cba196ca0c84ad0f7a091c165402d82ee0e54184800d01ea51b4016852f03610056006946d01d605dc8508057002a4ebc18480ab11660b2200ac00d01d6015c1a089bd28da0054004801f02ee03d4068826f0a5e14b49d781b1836239347fa8f8904020b220d8c0ff024a0f1c00e82c92026085c73341a181e602b2075c0eb0019067e7af84231ea105a60b5816902ee0f0c0c0871d03960b740ca417b8d1605ea0a0cef90e3a01fa09cc141027106760cf80fe832740dc81c847f207503b6803900908fe401206dc0ed01b505060cf812d0d5204a209cc0ff0d5202a2016c309061e0d040164131895606f4044412d833a0ac2094cb37033a0772072c52f011102060e983b1034d00d60dd8104801b0034058401b8232) (ReplayFast.packedGroup 6 0x1efc123804300be002401184570035017e02180090bfa180426e849080870aa43e587d114d500ee3df82470012002c01d81ab03ca0da4453827b00831c94011403b8356002c00487bf048e094401d876b243e1c94391872700460f24367828722ba180c15081ed290e0d4c7fb403b848e00be1bf801a8047183427986d28017091c340801a8013091c02f81ad00121a5c00586310de6022c274802f04b9002e00587bf00be002434b81ad048e115c001827a8017002c02f80090f7e4eac36a81db0dfe138408b962b238a1702005c05f00121a5c0d687bf048e002c23e863d0086023c03883c91fc23cdc30586d501f2197c03e82bd02be065a004c05f035a1efc12382850082002c34e82c7058a1b5412980810076100401180090569017e0ca87bf048e0e5402189bb09ee1c7440380cb0521010e13b817680831efc12382850df2002c12a8080801706a4123809100161a04337847d00821c8c2e8849080830244005824708fa01040e2803f0086017a020c0910016091c34082a10cfe022423e866f0cc206a43df81cb0496093424883c903e20a3c031817702060c24187870f036e16ec2e58291008213ac05991390a2202bc37e800d06a60b140e7806c81231efc12381c70c7a072432181c30c820c9c02fc80702b60a42005c1a90f7e091c047805f0d36002c145405f8f7e091c0d4805f0df21b54684827a80bf183402f408f86fe26ec90f8723050e017e34b86d2804706a43df824704aa020401181c306fe115c1e4921f0daa4d02011c2470f7e09540408249004601f400481cb0c7a190437c8fe11e6e4d84163805e810306a431b808080fb094c124825503521efc01d85fd0c121b5436986ff0e26147c29680df01d500ee0d4827b053601c418783031fc2072404e402384a6092412a81a90f7e091c01d860b0a3a17f4320807d04f63f84193817500460c0c080408b8c620206337807080fb091c3df801705360024124851d064e09ec18182b880e70adc099407185360f240f04069813e0ec41d9806900c3066c0a9401d8a5e00740304069813e0ecc0404061830205dc088813c803b00c486d81a90036520c116802d068a3b4409c8421003a0574773405d833607d2017c5e5005e45ea02cd5bf00ee1eea02bc1151df1014e0ed80bb09d21a5c08f4051813e03f40569001076600a41b58087235a4af404494870272000437a86f101da10a40c9404f805e1492018c52d0061013602b80ea808b06ec00d4033a02e120c80e403181ea06a495e836b003500b60ce8128805300340148001005a00cc09f808903620f0403f958f00621bdc0878ed4806700349878029050a00bc86d402980520e540d8813f284604fc0448029009a0354019804509060ca2022ced504ce3f5a014c04d001a00a4027852f008a02241e08ef921b6036a027c0ef0a0e1bfa014c04d001a1bd4098802f00510136851800c808b137c37986f50a5205140444033990a38e2016ce39050237fa014c0ef042a18ec34b84e88037004c0018177002a00e4081801f024a044408c801b009a1434613846f012206541ca810d01821a9418a8029005a19fc3b5402982ee005401c801f00360134088850d032a1a9408c8c2708de0304092810d0026040c014802d813e061c05b81712916031a014c01502ee00e4088801b0a1a0e54092801f009a1cc48db8119184e03a4048859f005215ec3af84a6805300540bb81190072006c0268091022214341ca83150006202a00dc1770232006c056801502ee00e400f8029028601c4028816902d603c400d8119024a000c31a9487008a00cc08a87d50dea1bdc18a830921ae08bc0c6825928da00b4164403382ee000c07880450156049401480150072007c0a1807102d218d4a43816b0b9216f49d5962b00660a1436e80e10dd21a5c22380f904f5011601481690c6a00540bb8039003e050c038801b023204940098003009e4004022404f82ee046401485c9002a00e400f8143024a4eac3ae81690c6a01c400d80130006068c3d5946d008900a6078801b02ee046409293ab0026000c00a817d257a16dc30b852f00521d74022946d20021eac0de4045841a066c0b04029802a05dc07881190c2e014c0288125257a348c0098003003e02ac014814100660a1436e86e90d2e111c32f827a806705dc00981410006400405580150232185c0278051003658ac00f831506120a2c0e3876b199e12541c7866f0d7208a40cc8189036a02648428f13202a41fc4649082805305dc00180f101561d2400a81190c2e0144022852f024a4af4691801b2c56045437787d50dea1bdc18a830921ae00a416c946d282e0b24054826f005b1d1407f801d209e1e4483e4029814601cc14b82490a063b4430d8139013e062c00082c901fe007402e81ff1f61006e0bb8119002a00e400f846b2be24734421401382ee005401c801f003605940be8119005211ac00984b32be100a608c8111007201342868c271ec211ba00dc015003601343df800302ee00e4b15801f023211bc34f808b0122030c0ca8395021a0c54184871d0c7a13cc0d98247078a10e4139401b8f7e000c0bb8015007258ac00f801b016203c431a852f024a046430b822b00a600a427986f30dd2137423d82a1048e194c2d54029811214440308103003e0a1418a8309038e00a433086ed005a)))) (q (q (ReplayFast.packedGroup 6 0x243b38eba802f3b547aa82792009005680e8e4109024062008c0110051003e11d80c68017002c00780472009004e1598047097e3b62008c71b00ea046a007c00b008e0a2480d400b9d763b9c13f8ed4801309f41418f46800f000c004400582ca158c850817d2c5605dc00185e302060014b18801b003e0cc4237813b01823d848af80f101d615fc2889539050a16641878231044601fc175814b1da203ec1088007085210840324007859e476c0bf4005800a0334a3f8de3291a09140018177030a158c00d801f01d610f41dd80e7000e1e8c0d180099df21c4c03f4007862a025a002c005003e0594001817702fa4284090846f00220c540608f6100ae01aa002c01f0036000c0bb90a1000a001c23781bb22be01fc3d181a2800f007c0bb8005007e0ce40b283090ac6001c0088182800f18f402d8053051500160bb90a1072a001434f8114800b007c0018177030a428477c800528fe026c0758039014d00161ca817721421a7a001c003001600243df80132aca4a0c00380050352142c00794ca800b0054003801300121efc94186d90782005c011800500421e0c3da856f0afe00942e89497003a0aea012c0210012004c3df86072506559400380250d71008e00b80150f7e002400992832aca001c0128023004e0324b159108804f001c00980090f7e4a0cab283c109e61474013806880470054003801300121efc36c928300160f0401080230f061ed42b7857f005601643e685d1292e027a015c3c1075a00d2010c00900261efc00a92832aca001c0d2962b0479005e3df8013001200549419565000e0094001800b26d21ca40078317020e46b200ac7bf0012004c9419565000e009414b8003001600549b486390c660aba00ac013052e002c31b863d055d001e00980090f7e1b642e392830006002c2f481652182101c04a8fad077a3224169873d0e8216ec2e5878301a6035c2258159000e00f4136846f2ab201e2003c7bf000d004e00980fd002e00bc005800300121efc00f81770206003401880210086470c0278515011210dc0cd828d0322005200bc017000600243df8431005648b401d87810e7a1ed4020801a8077000c004802b245a1efc00b84310016006c0df81bb10b60c5a015c7bf0012005c218802b080a00ec9b38176807700243df8003002e10c401584050f021cf43da803b27c601060dd8112807700243c087bf0e7a1ed40018017086200ac202800b1202044c05e8f8f052900ae0d784a50789005e005801701fa1efc004803b05f60f0402c87cd0055005e1e0800b01fa1efc004803b05f601643e68017065a158c00d8177238605e4027956b05460bf201dc0fd005e066c9d78014804300ec5a08040802f008408e40078a46001a007c025024a28cc0078016805f002c0178132806b002c3e88034805f1f340b3402782323334183823c8007000c00640158016074c3e681d88007009c00183650029009e3df8009003e0154001800b004e03f43df80090782015400580590f9a0864033802f2182017e9d7809e805f01541e08009003e002c3df8243079a00bc03b826304da0cfa017c179005e065202cc1b90762079a01ac7d31abd009e9d78035050a13741e2802701d5015607e8054806314b401840558f7e00240058431016a002c3df80090862007c02080432506090c0b587cd0b1e086409992bd0e5e04ac1ec80b9009e01540449541013d015623385ac808707cc0f482ad03f5010694184490dae4d1c293835f04d6016437e82930af6485416a403b8dae4d1c11285270dfa18c413a400380760d94001403b801600ec006800907821efc00f8043008208cc1168227010e01bc1be836b00aa1bfc07481772c56475c18987b510ee15fc3a083bf0d5e3a24746874d0169015600487bf268e0e5434b8089003e002c2f486e908ee00c49df80a5009e146404684dd02aa0f140d281510a7627f42d2828d0b02113c22d90871e2a405c9c98fae809f0a743e9934c8083002c020404380160a1411680419e7a041201dc00b001a00243df956521824a0c1e0801f1e7a0414116806f072a05dc2378069049500be2908d090729005e97b80bd0df1002e01780fd0f7e0024005803b0e6e4574044911b0782010400b81ab0352047428594cb043607bc388810325ae224c43c804321d608749b5812280871984340821d00c62da4110854d0412146407140418f7e002401d831d008219dc10f87610dca1b6421c89010179010600487bf00821b4463240418ed61c9413d86cb08c900ee010879f0da21cdc365861503c609ea005c1490013002412387bf0086002c044867f001a138c35e852f11de1a4c25780310366021c27480548017002400585110a3202cc00680318062013c1ca82850a4a49c42fb400b80860f043df84270076002c00680cf0ac60cb415f80b3052205dc08184368077066c9d7828e8017412403940098f7e091c00489bb003500261e087bf048e0024005804300820a3c01d8425052e1c4439287230e4e1b3c36982910dfe180c35285110166003417385270d7a20fc15f80890fee144c25c884909a901062d1838123b20104049403b8076010c00580090f7e091c3a4805f00460f2416b829100da182436a84530cbe1b4c37f8603046a1c4490f86a52af6144405981ed0112135418890191eea07f47a3406d8016) (ReplayFast.packedGroup 5 0x16c006806300261bd47b1907f1dca005c7894015850a006c02980350de6013402a4011808a002e008800b00524ebc00280a90762015a008c03f0042000c00591b7002a00c400880428063002c0d84015807e46dc9008015000d0086010800b050a1bd40d8400b8016001e01f8003000e09a2005c03f275e007c002803100861bd400d8285021600d401693990286002c0be844f0bc6003a018d3af000a02a401883b1003600d40bb800d0d3e0122018c03f275e001409c801b007e000400293af005a52ec00f80350056050c01191ad001e113c3b64023807e276200ec01d004600c401b9565009500de011801d034658acab3403182ee007400f801b008a03dc03081b10dba55c2011c177003a006c0eb868106e649d41848315046d0076002801d029e4ebc0cd816e803b007401f8005041e066c9d781dc803b007c0028037003a02fc00d401d8046006c2cc962b00361d0c27984dd2a72007400681bb00c9008e01e8023000a00c4354800107620162011c6f500721464011403d807e1d0c00f80210b2e000c0b9863d02ad00de01e803702ed00f60218039809e006a01bc1030006007c0028037275e175c06e851918aa22a48a98039025e058c68f80568073066c0e895ab03a500de01e81b1020600bca3380370bce001401c801b006a050cb15818513fa000c020cc55001d00de002803703e6066c9d781f4806f00bc0018005006e011c152804103a1011e28a85d7096a1b042af937b24421dec1ef8132806f000c01b88811152037201ec043007a00bc001800501ba22a4440803703e6006c023805c806f51e492880b9006d00be00280b4803b007401740158dea1bc400a404b807e0aac0d18006804700fc011808d2402012a024c10d009100be017804880cb0e3430c4063871a09ba02cd2390091004e1c6807680230044005807f09061bdc009403f807e016200bc62f27ed0056014801504ca005a030c03508dd0026046800908fe4dba02dc24f0091016600f801b0362014c3984057a46a012202ac2390035014e01a81b0803b0fe40244017826a007400b404f805606c2020c041111d01260278053275e01240d34053800a0182027d3af00930014166404786e6168c0129254801b03c4006404381ca0032015c02b00190106042800c807f14b4006403d8a4e003201dc07b001900d6037800c800b001400640338b120122018c003038100be246868c8057021c0444027876600a2012c0830019008e14c827104fa0994754402180063be200ecb1108fe121471740179fda3fa42408e32802b12ac0448015002e00cc71f401788fe121471e4015895600540444009802e)) (q (ReplayFast.packedGroup 2 0x2c00d962b030a4ebc025803b005600d40168139013e17a40a183b313fa003c2278032801b00fc00f8005003605dc081800d007600ac0128035005a050c0be85e3008100360758177003606eca5d8111002a00641ca400b807e0074002801f001605dc0018011050a0e54a5d946522ca0054237869f01ee) (q (ReplayFast.packedGroup 1 0x7c002800b001a009c1d98007027200ec01580010dea008c004830f00a10046002805e801f00bc002800b001a003c013805e801f00fc006801f000a) (ReplayFast.packedGroup 0 0xc9d7803f001e006c34081770022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33537 : (runProg 6 (evenMask 217) (s33537,get4 s33537 0) p33537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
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
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h48 h70 h78 h88 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u112 := (R u48 Z2435 48)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R Z7651 u88 88),(R u1 Z3 1)⟩,⟨Z995,Z4514,Z995,Z995⟩,⟨Z1615,Z5250,Z1615,Z1615⟩,⟨(R u113 Z2508 113),(R Z6727 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3680,Z7808,Z182⟩,⟨Z1111,(R Z4744 u8 8),Z1111,Z1111⟩,⟨Z1850,Z5379,Z1850,Z1850⟩,⟨(R u120 Z2672 120),(R (R Z6937 u70 70) u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨Z1306,(R Z4865 u8 8),Z1306,Z1306⟩,⟨Z2026,Z5531,Z2026,Z2026⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7109 u88 88) u94 94),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z4206,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R u90 Z1455 90),Z4996,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2241 107),(R Z5777 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3143 109),(R Z7511 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R Z7678 u88 88),(R u65 Z32 65)⟩,⟨Z1017,Z4564,Z1017,Z1017⟩,⟨(R u16 Z1637 16),(R Z5275 u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2525 49),Z6801,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1153,(R (R Z4782 u8 8) u126 126),Z1153,Z1153⟩,⟨Z1881,Z5428,Z1881,Z1881⟩,⟨(R u113 Z2726 113),(R Z6961 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4007 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1360,(R (R Z4892 u8 8) u126 126),Z1360,Z1360⟩,⟨Z2079,Z5569,Z2079,Z2079⟩,⟨Z2975,(R (R Z7229 u88 88) u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4266,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1509,(R Z5019 u126 126),Z1509,Z1509⟩,⟨(R u107 Z2277 107),Z5820,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3234 u47 47),(R Z7537 u94 94),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R Z7740 u94 94),(R u65 Z70 65)⟩,⟨Z1044,Z4624,Z1044,Z1044⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5301 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6824 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z3795,Z328,Z328⟩,⟨Z1187,(R Z4804 u8 8),Z1187,Z1187⟩,⟨Z1939,(R Z5462 u126 126),Z1939,Z1939⟩,⟨Z2807,(R (R Z6978 u70 70) u88 88),Z2807,Z2807⟩⟩,⟨⟨Z565,(R (R Z4044 u8 8) u126 126),Z565,Z565⟩,⟨Z1407,Z4937,Z1407,Z1407⟩,⟨Z2175,Z5697,Z2175,Z2175⟩,⟨(R u107 Z3042 107),(R Z7424 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u90 Z923 90),Z4336,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1577,Z5044,Z1577,Z1577⟩,⟨(R u109 Z2320 109),(R (R Z6068 u70 70) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3265,(R (R Z7569 u88 88) u94 94),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z141,Z3614,(R Z7781 u94 94),Z141⟩,⟨Z1095,Z4690,Z1095,Z1095⟩,⟨Z1781,Z5328,Z1781,Z1781⟩,⟨Z2628,(R Z6853 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z349,Z3860,Z349,Z349⟩,⟨Z1212,(R Z4841 u8 8),Z1212,Z1212⟩,⟨Z1983,(R Z5486 u126 126),Z1983,Z1983⟩,⟨Z2833,(R (R Z7008 u70 70) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,⟨(R Z1435 u26 26),Z4960,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2222 43),Z5751,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3092,Z7464,Z3092,Z3092⟩⟩,⟨⟨Z972,Z4400,Z972,Z972⟩,⟨Z1599,Z5212,Z1599,Z1599⟩,⟨(R u109 Z2360 109),Z6545,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,(R Z7603 u94 94),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R (R Z7655 u88 88) u94 94),(R u65 Z19 65)⟩,⟨Z999,Z4528,Z999,Z999⟩,⟨Z1619,Z5257,Z1619,Z1619⟩,⟨(R u113 Z2512 113),Z6779,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z187,Z3688,Z7828,Z187⟩,⟨Z1115,(R Z4750 u8 8),Z1115,Z1115⟩,⟨Z1859,Z5394,Z1859,Z1859⟩,⟨Z2681,(R Z6941 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z3976 u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1341 90),(R Z4869 u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2044,Z5541,Z2044,Z2044⟩,⟨(R u113 Z2921 113),(R Z7139 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z732 16),Z4216,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1459,Z5002,Z1459,Z1459⟩,⟨(R u43 Z2245 43),(R Z5788 u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3151 109),Z7523,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,(R Z7684 u88 88),(R u1 Z37 1)⟩,⟨Z1024,Z4580,Z1024,Z1024⟩,⟨(R u16 Z1642 16),Z5282,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2529 49),(R Z6806 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3758,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1157,(R Z4789 u8 8),Z1157,Z1157⟩,⟨Z1885,Z5444,Z1885,Z1885⟩,⟨Z2754,(R Z6965 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R u43 Z522 43),(R Z4012 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1382,(R (R Z4903 u8 8) u126 126),Z1382,Z1382⟩,⟨(R u120 Z2087 120),(R Z5584 u126 126),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z2993 u126 126),(R Z7264 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4276,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1516 u94 94),Z5023,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),(R Z5835 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3238,Z7543,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3557,Z7753,(R u1 Z91 1)⟩,⟨Z1070,Z4640,Z1070,Z1070⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5312 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6830 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z332,Z3811,Z332,Z332⟩,⟨Z1191,(R Z4810 u8 8),Z1191,Z1191⟩,⟨Z1949,Z5466,Z1949,Z1949⟩,⟨(R Z2812 u56 56),(R (R Z6983 u70 70) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u16 Z577 16),Z4056,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1411,Z4944,Z1411,Z1411⟩,⟨Z2194,Z5714,Z2194,Z2194⟩,⟨Z3052,(R Z7428 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u90 Z929 90),Z4358,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1581,Z5055,Z1581,Z1581⟩,⟨(R u109 Z2324 109),Z6160,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3271,(R Z7573 u88 88),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3620,(R Z7787 u94 94),(R Z166 u8 8)⟩,⟨Z1099,Z4728,Z1099,Z1099⟩,⟨Z1807,(R Z5338 u126 126),Z1807,Z1807⟩,⟨(R Z2651 u56 56),(R Z6887 u70 70),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z386,Z3868,Z386,Z386⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4848 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z1993 u70 70),(R Z5492 u126 126),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2869 120),(R Z7023 u70 70),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4096,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1443 90),Z4967,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2226 107),Z5755,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3099,(R Z7492 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z982,(R Z4416 u126 126),Z982,Z982⟩,⟨Z1603,Z5216,Z1603,Z1603⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6580 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3328,Z7613,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R (R Z7659 u88 88) u94 94),(R u65 Z23 65)⟩,⟨Z1003,(R Z4548 u126 126),Z1003,Z1003⟩,⟨Z1623,Z5265,Z1623,Z1623⟩,⟨(R u113 Z2517 113),Z6788,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z191,Z3710,Z7852,Z191⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R Z4772 u8 8),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z1867,Z5416,Z1867,Z1867⟩,⟨(R u49 Z2694 49),(R (R Z6947 u70 70) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z3986 u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1348 90),(R Z4877 u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2049,Z5548,Z2049,Z2049⟩,⟨Z2946,(R Z7144 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z772 u80 80),Z4232,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1471,Z5009,Z1471,Z1471⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z5794 u126 126),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z3176,Z7527,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R Z7701 u94 94),(R u1 Z41 1)⟩,⟨Z1031,Z4588,Z1031,Z1031⟩,⟨Z1647,Z5289,Z1647,Z1647⟩,⟨(R u113 Z2549 113),Z6812,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3762,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1161,(R Z4793 u8 8),Z1161,Z1161⟩,⟨Z1889,Z5448,Z1889,Z1889⟩,⟨(R u120 Z2763 120),(R Z6969 u70 70),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4020 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1387,Z4926,Z1387,Z1387⟩,⟨(R Z2097 u112 112),Z5662,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u43 Z3011 43),Z7406,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z883,Z4314,Z883,Z883⟩,⟨Z1528,Z5030,Z1528,Z1528⟩,⟨(R u45 Z2311 45),(R Z5862 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3252,Z7548,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R Z7770 u94 94),(R u65 Z117 65)⟩,⟨Z1077,Z4648,Z1077,Z1077⟩,⟨Z1754,Z5317,Z1754,Z1754⟩,⟨(R u113 Z2603 113),Z6842,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z336,Z3818,Z336,Z336⟩,⟨(R Z1195 u88 88),(R Z4816 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1962,Z5472,Z1962,Z1962⟩,⟨(R u120 Z2818 120),(R Z6997 u70 70),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z593,Z4068,Z593,Z593⟩,⟨Z1420,Z4951,Z1420,Z1420⟩,⟨Z2201,Z5722,Z2201,Z2201⟩,⟨Z3067,(R Z7433 u88 88),Z3067,Z3067⟩⟩,⟨⟨Z958,Z4366,Z958,Z958⟩,⟨Z1585,Z5198,Z1585,Z1585⟩,⟨(R u109 Z2328 109),(R Z6316 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u48 Z3280 48),(R Z7577 u88 88),(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩⟩,⟨⟨⟨Z174,Z3649,(R Z7792 u94 94),Z174⟩,⟨Z1103,(R Z4735 u8 8),Z1103,Z1103⟩,⟨(R u107 Z1827 107),Z5357,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2660 120),(R Z6898 u70 70),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3876,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1276 u26 26),(R Z4853 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2002,(R Z5506 u126 126),Z2002,Z2002⟩,⟨(R u120 Z2877 120),(R Z7036 u70 70),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4113 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1447,Z4973,Z1447,Z1447⟩,⟨(R u107 Z2230 107),Z5762,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3103,(R (R Z7503 u88 88) u94 94),Z3103,Z3103⟩⟩,⟨⟨Z986,Z4476,Z986,Z986⟩,⟨Z1607,Z5223,Z1607,Z1607⟩,⟨(R u49 Z2490 49),(R Z6588 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,(R (R Z7634 u88 88) u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7668 u88 88),(R u65 Z27 65)⟩,⟨Z1007,Z4557,Z1007,Z1007⟩,⟨Z1630,Z5269,Z1630,Z1630⟩,⟨(R u113 Z2521 113),Z6795,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1149,(R Z4776 u8 8),Z1149,Z1149⟩,⟨Z1876,Z5421,Z1876,Z1876⟩,⟨(R u113 Z2718 113),(R Z6956 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z3995 u8 8),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4883 u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u48 Z2060 48),Z5560,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2958,(R Z7193 u94 94),Z2958,Z2958⟩⟩,⟨⟨Z776,Z4252,Z776,Z776⟩,⟨Z1490,Z5013,Z1490,Z1490⟩,⟨(R u107 Z2270 107),Z5801,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3182,(R Z7533 u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R Z7735 u94 94),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),Z4600,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1674 u80 80) u94 94),Z5295,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2553 113),(R (R Z6820 u88 88) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z320,Z3769,Z320,Z320⟩,⟨Z1168,(R Z4799 u8 8),Z1168,Z1168⟩,⟨(R u109 Z1924 109),Z5454,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2776 120),(R (R (R Z6973 u70 70) u88 88) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4028 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1394,Z4931,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5673,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3033 107),Z7415,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z908 u26 26),Z4328,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1573,Z5036,Z1573,Z1573⟩,⟨(R u109 Z2315 109),(R Z6044 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,Z7556,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7777 u94 94),(R u65 Z127 65)⟩,⟨Z1090,(R Z4668 u126 126),Z1090,Z1090⟩,⟨Z1775,Z5321,Z1775,Z1775⟩,⟨(R u113 Z2614 113),(R Z6849 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z344,Z3848,Z344,Z344⟩,⟨(R Z1199 u88 88),(R (R Z4824 u8 8) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,Z5478,Z1972,Z1972⟩,⟨(R u120 Z2822 120),(R (R Z7004 u70 70) u94 94),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4080,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1430,Z4956,Z1430,Z1430⟩,⟨Z2205,Z5731,Z2205,Z2205⟩,⟨Z3075,(R Z7456 u94 94),Z3075,Z3075⟩⟩,⟨⟨Z968,Z4384,Z968,Z968⟩,⟨Z1589,Z5207,Z1589,Z1589⟩,⟨(R u48 (R u45 Z2332 45) 48),(R (R Z6458 u88 88) u94 94),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨(R u120 Z3299 120),(R Z7599 u94 94),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨Z178,Z3656,(R Z7796 u94 94),Z178⟩,⟨Z1107,(R Z4740 u8 8),Z1107,Z1107⟩,⟨Z1837,Z5373,Z1837,Z1837⟩,⟨(R u120 Z2666 120),(R (R Z6908 u70 70) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1284 90),(R Z4859 u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2018 u47 47),Z5522,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7087,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4120,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u90 Z1451 90),Z4991,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2237 107),Z5771,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3115 45),(R Z7507 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z991,Z4492,Z991,Z991⟩,⟨Z1611,Z5232,Z1611,Z1611⟩,⟨(R u49 Z2499 49),Z6620,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3375,(R Z7646 u88 88),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,(R (R Z7652 u88 88) u94 94),(R u1 Z4 1)⟩,⟨Z996,Z4516,Z996,Z996⟩,⟨Z1616,Z5252,Z1616,Z1616⟩,⟨(R u113 Z2509 113),(R Z6739 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z184,Z3682,Z7814,Z184⟩,⟨Z1112,(R Z4745 u8 8),Z1112,Z1112⟩,⟨Z1853,(R Z5380 u126 126),Z1853,Z1853⟩,⟨(R u120 Z2673 120),(R Z6938 u70 70),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z459,(R Z3895 u8 8),Z459,Z459⟩,⟨(R u90 Z1335 90),(R (R Z4866 u8 8) u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2032,Z5532,Z2032,Z2032⟩,⟨Z2893,(R Z7114 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z724,Z4208,Z724,Z724⟩,⟨Z1456,Z4999,Z1456,Z1456⟩,⟨Z2242,Z5778,Z2242,Z2242⟩,⟨(R u109 Z3145 109),(R Z7513 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z7680 u88 88),(R u65 Z34 65)⟩,⟨Z1018,Z4566,Z1018,Z1018⟩,⟨(R u16 Z1639 16),Z5276,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2526 49),Z6802,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3737,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1154,(R Z4783 u8 8),Z1154,Z1154⟩,⟨Z1882,(R Z5429 u126 126),Z1882,Z1882⟩,⟨Z2731,(R (R Z6962 u70 70) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z503 78),(R Z4008 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1362,(R Z4893 u8 8),Z1362,Z1362⟩,⟨(R u120 Z2081 120),(R Z5570 u126 126),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u90 Z2976 90),(R Z7234 u88 88),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4268,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1513 u94 94),Z5020,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2278 107),Z5825,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3235 u47 47),(R Z7538 u94 94),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,Z7744,(R u65 Z71 65)⟩,⟨Z1063,Z4626,Z1063,Z1063⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5302,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6825 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,Z3799,Z329,Z329⟩,⟨Z1188,(R Z4805 u8 8),Z1188,Z1188⟩,⟨Z1943,Z5463,Z1943,Z1943⟩,⟨(R Z2809 u56 56),(R (R Z6979 u70 70) u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4046 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1408,Z4938,Z1408,Z1408⟩,⟨Z2176,(R Z5705 u126 126),Z2176,Z2176⟩,⟨(R u107 Z3044 107),(R (R Z7425 u88 88) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u90 Z924 90),Z4340,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1578,(R Z5045 u126 126),Z1578,Z1578⟩,⟨(R u109 Z2321 109),(R Z6124 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u48 Z3267 48),(R Z7570 u88 88),(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩⟩,⟨⟨⟨Z161,Z3616,(R Z7782 u94 94),Z161⟩,⟨Z1096,Z4692,Z1096,Z1096⟩,⟨Z1782,Z5329,Z1782,Z1782⟩,⟨Z2648,(R Z6854 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z350,Z3861,Z350,Z350⟩,⟨(R Z1223 u56 56),(R Z4843 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1986,Z5487,Z1986,Z1986⟩,⟨Z2839,(R Z7012 u70 70),Z2839,Z2839⟩⟩,⟨⟨(R u45 Z634 45),Z4089,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1440 90),Z4963,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2223 43),(R Z5752 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3093,Z7467,Z3093,Z3093⟩⟩,⟨⟨Z979,Z4411,Z979,Z979⟩,⟨Z1600,Z5213,Z1600,Z1600⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6565,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3321,(R Z7604 u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R (R Z7656 u88 88) u94 94),(R u65 Z20 65)⟩,⟨Z1000,Z4532,Z1000,Z1000⟩,⟨Z1620,Z5258,Z1620,Z1620⟩,⟨(R u113 Z2513 113),(R Z6781 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z188,Z3690,Z7832,Z188⟩,⟨Z1128,(R Z4768 u8 8),Z1128,Z1128⟩,⟨Z1862,(R Z5395 u126 126),Z1862,Z1862⟩,⟨(R u49 Z2682 49),(R Z6942 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z3982 u8 8),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),(R Z4870 u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2046,Z5542,Z2046,Z2046⟩,⟨(R u113 Z2924 113),(R Z7140 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z750 u47 47),Z4220,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1464,Z5003,Z1464,Z1464⟩,⟨(R u43 Z2246 43),Z5789,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3153 u126 126),Z7524,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7687 u88 88),(R u1 Z38 1)⟩,⟨Z1025,(R Z4582 u126 126),Z1025,Z1025⟩,⟨Z1643,(R Z5283 u126 126),Z1643,Z1643⟩,⟨(R u49 Z2530 49),(R Z6809 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3759,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1158,(R Z4790 u8 8),Z1158,Z1158⟩,⟨Z1886,Z5445,Z1886,Z1886⟩,⟨(R Z2755 u56 56),(R Z6966 u70 70),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4015 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1383,Z4921,Z1383,Z1383⟩,⟨Z2088,Z5585,Z2088,Z2088⟩,⟨Z2999,(R Z7399 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4302,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1517 u94 94),Z5026,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2307 45),(R Z5837 u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3244,Z7544,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3560,Z7755,(R u1 Z100 1)⟩,⟨Z1071,(R Z4642 u126 126),Z1071,Z1071⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5313,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6839 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z333,Z3813,Z333,Z333⟩,⟨Z1192,(R (R Z4811 u8 8) u126 126),Z1192,Z1192⟩,⟨Z1955,Z5467,Z1955,Z1955⟩,⟨(R u120 Z2815 120),(R (R Z6992 u70 70) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z579,Z4060,Z579,Z579⟩,⟨Z1413,Z4946,Z1413,Z1413⟩,⟨Z2196,(R Z5715 u126 126),Z2196,Z2196⟩,⟨Z3061,(R Z7429 u88 88),Z3061,Z3061⟩⟩,⟨⟨Z932,Z4360,Z932,Z932⟩,⟨Z1582,(R Z5056 u126 126),Z1582,Z1582⟩,⟨(R u109 Z2325 109),(R Z6302 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u48 Z3274 48),(R Z7574 u88 88),(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3633,(R Z7788 u94 94),(R Z167 u8 8)⟩,⟨Z1100,(R Z4730 u126 126),Z1100,Z1100⟩,⟨(R u107 Z1815 107),Z5339,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2653 u56 56),(R (R Z6889 u70 70) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3873,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4849 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z1994 u70 70),Z5496,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2871 120),(R Z7027 u70 70),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4098,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1444,Z4968,Z1444,Z1444⟩,⟨(R u107 Z2227 107),Z5758,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3100,Z7493,Z3100,Z3100⟩⟩,⟨⟨Z983,Z4420,Z983,Z983⟩,⟨Z1604,Z5219,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6582 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3351,Z7617,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R Z7660 u88 88),(R u65 Z24 65)⟩,⟨Z1004,Z4552,Z1004,Z1004⟩,⟨Z1624,(R Z5266 u126 126),Z1624,Z1624⟩,⟨(R u113 Z2518 113),Z6792,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z192,Z3712,Z192,Z192⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4773 u8 8),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1870,(R Z5417 u126 126),Z1870,Z1870⟩,⟨(R u113 Z2708 113),(R Z6949 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z492 78),(R Z3988 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1349 90),(R Z4880 u8 8),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2050,(R Z5549 u126 126),Z2050,Z2050⟩,⟨Z2949,Z7151,Z2949,Z2949⟩⟩,⟨⟨(R Z773 u80 80),Z4244,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1472,(R Z5010 u126 126),Z1472,Z1472⟩,⟨(R u43 Z2250 43),Z5796,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3179,Z7530,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R Z7704 u94 94),(R u1 Z42 1)⟩,⟨Z1035,Z4592,Z1035,Z1035⟩,⟨Z1658,(R Z5290 u126 126),Z1658,Z1658⟩,⟨(R u113 Z2550 113),Z6813,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3763,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1164,(R Z4796 u8 8),Z1164,Z1164⟩,⟨Z1890,Z5451,Z1890,Z1890⟩,⟨(R u120 Z2764 120),(R Z6970 u70 70),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4023 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1388,Z4927,Z1388,Z1388⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5663,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),Z7410,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z904 u26 26),Z4316,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1534,Z5033,Z1534,Z1534⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z5872 u126 126),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3255,Z7553,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R Z7772 u94 94),(R u65 Z118 65)⟩,⟨Z1082,Z4652,Z1082,Z1082⟩,⟨Z1755,Z5318,Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z6843,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z3823,Z340,Z340⟩,⟨(R Z1196 u88 88),(R Z4818 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1964,Z5473,Z1964,Z1964⟩,⟨(R u120 Z2819 120),(R (R Z7001 u70 70) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z605,Z4074,Z605,Z605⟩,⟨Z1421,Z4952,Z1421,Z1421⟩,⟨Z2202,Z5726,Z2202,Z2202⟩,⟨Z3070,Z7448,Z3070,Z3070⟩⟩,⟨⟨Z959,Z4368,Z959,Z959⟩,⟨Z1586,Z5202,Z1586,Z1586⟩,⟨Z2329,(R Z6356 u88 88),Z2329,Z2329⟩,⟨(R u48 Z3283 48),(R Z7588 u94 94),(R u48 Z3283 48),(R u48 Z3283 48)⟩⟩⟩,⟨⟨⟨Z175,Z3652,(R Z7793 u94 94),Z175⟩,⟨Z1104,(R Z4736 u8 8),Z1104,Z1104⟩,⟨(R u107 Z1828 107),Z5360,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2661 120),(R Z6900 u70 70),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3878,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1278 u26 26),(R Z4856 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2003,Z5507,Z2003,Z2003⟩,⟨(R u120 Z2878 120),(R Z7073 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4114 u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1448,Z4976,Z1448,Z1448⟩,⟨(R u107 Z2233 107),Z5765,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3104,(R Z7504 u88 88),Z3104,Z3104⟩⟩,⟨⟨Z988,Z4480,Z988,Z988⟩,⟨Z1608,Z5224,Z1608,Z1608⟩,⟨(R u49 Z2491 49),(R Z6592 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3359,(R (R Z7643 u88 88) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7669 u88 88),(R u65 Z28 65)⟩,⟨Z1008,Z4558,Z1008,Z1008⟩,⟨(R u16 Z1631 16),Z5270,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2522,Z6796,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z200 1),Z3721,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1150,(R Z4777 u8 8),Z1150,Z1150⟩,⟨Z1877,Z5423,Z1877,Z1877⟩,⟨(R u113 Z2719 113),(R Z6958 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z498 78),(R Z3996 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4886 u8 8),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R (R Z2072 u8 8) u56 56),Z5563,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨Z2960,(R Z7206 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4254,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1503,Z5014,Z1503,Z1503⟩,⟨(R u107 Z2271 107),(R Z5814 u126 126),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3184,(R Z7534 u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R Z7736 u94 94),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),Z4612,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R Z5296 u126 126),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2554 113),(R Z6821 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3773,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1173,(R Z4801 u8 8),Z1173,Z1173⟩,⟨(R u109 Z1925 109),Z5455,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2779,(R (R Z6975 u70 70) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z556 107),(R Z4039 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1395,Z4934,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5681,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3035 107),Z7418,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u90 Z920 90),Z4330,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1574,Z5039,Z1574,Z1574⟩,⟨(R u109 Z2316 109),(R (R Z6054 u70 70) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3262,Z7561,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3601,(R Z7778 u94 94),(R u65 Z128 65)⟩,⟨Z1091,Z4672,Z1091,Z1091⟩,⟨Z1778,Z5324,Z1778,Z1778⟩,⟨(R u113 Z2616 113),(R Z6850 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z346,Z3854,Z346,Z346⟩,⟨Z1202,(R Z4825 u8 8),Z1202,Z1202⟩,⟨Z1975,(R Z5479 u126 126),Z1975,Z1975⟩,⟨(R u120 Z2823 120),(R (R Z7005 u70 70) u94 94),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z615,Z4082,Z615,Z615⟩,⟨Z1431,Z4957,Z1431,Z1431⟩,⟨Z2206,Z5735,Z2206,Z2206⟩,⟨Z3077,(R Z7457 u94 94),Z3077,Z3077⟩⟩,⟨⟨Z969,Z4388,Z969,Z969⟩,⟨Z1590,Z5208,Z1590,Z1590⟩,⟨(R u45 Z2334 45),(R (R Z6460 u88 88) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u120 Z3308 120),(R Z7600 u94 94),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨Z179,Z3671,Z7797,Z179⟩,⟨Z1108,(R Z4741 u8 8),Z1108,Z1108⟩,⟨Z1838,Z5374,Z1838,Z1838⟩,⟨(R u120 Z2667 120),(R Z6913 u70 70),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1286 90),(R Z4860 u8 8),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2020 u47 47),Z5526,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7091,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4194,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u90 Z1452 90),Z4992,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2238 107),(R Z5772 u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3117 45),(R Z7508 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z992,Z4504,Z992,Z992⟩,⟨Z1612,(R Z5233 u126 126),Z1612,Z1612⟩,⟨(R u49 Z2505 49),(R (R Z6719 u70 70) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3378,(R Z7647 u88 88),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3415,(R (R Z7653 u88 88) u94 94),(R u1 Z8 1)⟩,⟨Z997,Z4520,Z997,Z997⟩,⟨Z1617,Z5255,Z1617,Z1617⟩,⟨(R u113 Z2510 113),(R Z6755 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z185,Z3683,Z7816,Z185⟩,⟨Z1113,(R Z4748 u8 8),Z1113,Z1113⟩,⟨Z1856,Z5381,Z1856,Z1856⟩,⟨Z2674,(R Z6939 u70 70),Z2674,Z2674⟩⟩,⟨⟨Z474,(R Z3974 u8 8),Z474,Z474⟩,⟨(R u90 Z1336 90),(R Z4867 u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2038,Z5539,Z2038,Z2038⟩,⟨(R u49 Z2902 49),(R Z7117 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z727 16),Z4212,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1457,(R Z5000 u126 126),Z1457,Z1457⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z5786 u126 126),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨(R u109 Z3147 109),Z7514,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R Z7682 u88 88),Z35⟩,⟨Z1019,Z4568,Z1019,Z1019⟩,⟨Z1640,Z5278,Z1640,Z1640⟩,⟨(R u49 Z2527 49),Z6804,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1155,(R Z4784 u8 8),Z1155,Z1155⟩,⟨Z1883,Z5430,Z1883,Z1883⟩,⟨Z2734,(R Z6963 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4010 u8 8),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1365,(R (R Z4901 u8 8) u126 126),Z1365,Z1365⟩,⟨Z2082,Z5574,Z2082,Z2082⟩,⟨(R u90 Z2987 90),(R Z7258 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4272,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1514 u94 94),Z5021,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2294 u112 112),(R Z5826 u126 126),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R Z3236 u47 47),Z7540,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩⟩,⟨⟨⟨Z88,Z3551,Z7748,Z88⟩,⟨Z1064,Z4628,Z1064,Z1064⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5310 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2575,(R Z6827 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z330,Z3800,Z330,Z330⟩,⟨Z1189,(R Z4806 u8 8),Z1189,Z1189⟩,⟨Z1944,Z5464,Z1944,Z1944⟩,⟨(R Z2810 u56 56),(R (R Z6980 u70 70) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z568,(R Z4047 u8 8),Z568,Z568⟩,⟨Z1409,Z4941,Z1409,Z1409⟩,⟨Z2177,(R Z5707 u126 126),Z2177,Z2177⟩,⟨(R u107 Z3045 107),(R Z7426 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u90 Z926 90),Z4346,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1579,Z5046,Z1579,Z1579⟩,⟨(R u109 Z2322 109),(R Z6136 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3268,(R Z7571 u88 88),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3618,(R Z7783 u94 94),(R Z162 u8 8)⟩,⟨Z1097,(R Z4724 u126 126),Z1097,Z1097⟩,⟨Z1784,Z5334,Z1784,Z1784⟩,⟨(R Z2649 u56 56),(R Z6855 u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z351,Z3863,Z351,Z351⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4846 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z1991 u70 70),Z5488,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2867 120),(R Z7015 u70 70),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4090,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1441 90),(R Z4964 u126 126),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2224 43),Z5753,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3097,Z7473,Z3097,Z3097⟩⟩,⟨⟨Z980,Z4412,Z980,Z980⟩,⟨Z1601,Z5214,Z1601,Z1601⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6568,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3322,Z7608,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R (R Z7657 u88 88) u94 94),(R u65 Z21 65)⟩,⟨Z1001,Z4544,Z1001,Z1001⟩,⟨Z1621,Z5260,Z1621,Z1621⟩,⟨(R u113 Z2515 113),Z6783,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z189,Z3707,Z7839,Z189⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),(R Z4769 u8 8),(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z1863,Z5400,Z1863,Z1863⟩,⟨(R u49 Z2687 49),(R Z6944 u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u78 Z486 78),(R Z3983 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1343 90),(R (R Z4874 u8 8) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2047,Z5543,Z2047,Z2047⟩,⟨(R u113 Z2928 113),(R Z7141 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z764,Z4224,Z764,Z764⟩,⟨Z1466,Z5004,Z1466,Z1466⟩,⟨(R u48 (R u43 Z2247 43) 48),Z5790,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z3169,Z7525,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7691,(R u1 Z39 1)⟩,⟨Z1029,(R Z4584 u126 126),Z1029,Z1029⟩,⟨(R u16 Z1644 16),Z5284,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2531 49),Z6810,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3760,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1159,(R Z4791 u8 8),Z1159,Z1159⟩,⟨Z1887,Z5446,Z1887,Z1887⟩,⟨(R Z2757 u56 56),(R Z6967 u70 70),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z533,(R Z4016 u8 8),Z533,Z533⟩,⟨Z1384,Z4922,Z1384,Z1384⟩,⟨(R u120 Z2091 120),(R Z5586 u126 126),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u43 Z3005 43),Z7401,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4304,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1521,(R Z5027 u126 126),Z1521,Z1521⟩,⟨(R u45 Z2308 45),(R Z5850 u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3246,Z7545,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,Z7758,(R u65 Z115 65)⟩,⟨Z1072,(R Z4644 u126 126),Z1072,Z1072⟩,⟨Z1731,Z5315,Z1731,Z1731⟩,⟨(R u49 Z2588 49),Z6840,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z334,Z3816,Z334,Z334⟩,⟨Z1193,(R Z4812 u8 8),Z1193,Z1193⟩,⟨Z1956,Z5470,Z1956,Z1956⟩,⟨(R u120 Z2816 120),(R Z6994 u70 70),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u16 Z582 16),Z4062,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1418,Z4949,Z1418,Z1418⟩,⟨Z2198,Z5716,Z2198,Z2198⟩,⟨Z3063,(R Z7430 u88 88),Z3063,Z3063⟩⟩,⟨⟨Z936,(R Z4362 u126 126),Z936,Z936⟩,⟨Z1583,Z5193,Z1583,Z1583⟩,⟨(R u109 Z2326 109),(R Z6304 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u48 Z3276 48),(R Z7575 u88 88),(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨Z172,Z3635,(R Z7790 u94 94),Z172⟩,⟨Z1101,(R Z4732 u126 126),Z1101,Z1101⟩,⟨(R u107 Z1818 107),Z5352,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2654 u56 56),(R (R Z6892 u70 70) u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3874,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1254,(R Z4851 u8 8),Z1254,Z1254⟩,⟨(R Z1995 u70 70),(R Z5497 u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2872 120),(R Z7032 u70 70),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4100,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1445,Z4969,Z1445,Z1445⟩,⟨(R u107 Z2228 107),(R Z5759 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3101,Z7494,Z3101,Z3101⟩⟩,⟨⟨Z984,Z4472,Z984,Z984⟩,⟨Z1605,(R Z5220 u126 126),Z1605,Z1605⟩,⟨(R u48 (R u16 Z2455 16) 48),(R Z6585 u94 94),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨Z3352,Z7618,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R Z7666 u88 88),(R u65 Z25 65)⟩,⟨Z1005,Z4554,Z1005,Z1005⟩,⟨Z1625,Z5267,Z1625,Z1625⟩,⟨(R u113 Z2519 113),Z6793,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z193,Z3713,Z193,Z193⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R Z4774 u8 8),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z1873,Z5419,Z1873,Z1873⟩,⟨(R u113 Z2712 113),(R (R Z6950 u70 70) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z495 90),(R Z3990 u8 8),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1353 90),(R (R Z4881 u8 8) u126 126),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u48 Z2051 48),Z5550,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2952,Z7152,Z2952,Z2952⟩⟩,⟨⟨(R Z774 u80 80),(R Z4246 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1473,Z5011,Z1473,Z1473⟩,⟨(R u43 Z2251 43),Z5799,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3180,(R Z7531 u94 94),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R Z7733 u94 94),(R u1 Z44 1)⟩,⟨(R Z1036 u88 88),Z4594,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u94 94),Z5291,(R (R (R Z1672 u80 80) u88 88) u94 94),(R (R (R Z1672 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2551 113),(R Z6818 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3764,Z300,Z300⟩,⟨Z1166,(R (R Z4797 u8 8) u126 126),Z1166,Z1166⟩,⟨(R u45 Z1892 45),(R Z5452 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2772 120),(R (R Z6971 u70 70) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4024 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1391,Z4928,Z1391,Z1391⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5670 u126 126),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u107 Z3028 107),(R Z7411 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z905 u26 26),Z4322,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5034 u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2313 109),(R Z5996 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3258,Z7554,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R Z7775 u94 94),(R u65 Z125 65)⟩,⟨Z1083,Z4663,Z1083,Z1083⟩,⟨Z1756,Z5319,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z6844,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z341,Z3825,Z341,Z341⟩,⟨(R Z1197 u88 88),(R Z4820 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,Z5474,Z1969,Z1969⟩,⟨(R u120 Z2820 120),(R (R Z7002 u70 70) u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4076,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1422,Z4954,Z1422,Z1422⟩,⟨Z2203,Z5729,Z2203,Z2203⟩,⟨Z3072,(R Z7454 u94 94),Z3072,Z3072⟩⟩,⟨⟨Z960,Z4376,Z960,Z960⟩,⟨Z1587,Z5205,Z1587,Z1587⟩,⟨(R u48 (R u45 Z2330 45) 48),(R Z6368 u94 94),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨(R u120 Z3295 120),(R Z7597 u94 94),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨Z176,Z3653,(R Z7794 u94 94),Z176⟩,⟨Z1105,(R Z4737 u8 8),Z1105,Z1105⟩,⟨(R u107 Z1830 107),Z5362,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2663,(R Z6904 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3880,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u90 Z1281 90),(R (R Z4857 u8 8) u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2006,(R Z5508 u126 126),Z2006,Z2006⟩,⟨(R u120 Z2880 120),Z7081,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4115 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1449,(R Z4977 u126 126),Z1449,Z1449⟩,⟨(R u107 Z2234 107),(R Z5766 u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3105,(R Z7505 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z989,Z4484,Z989,Z989⟩,⟨Z1609,Z5225,Z1609,Z1609⟩,⟨(R u49 Z2492 49),(R Z6598 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3372,(R Z7644 u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3491,(R Z7673 u88 88),(R u65 Z29 65)⟩,⟨Z1009,Z4560,Z1009,Z1009⟩,⟨(R u16 Z1633 16),Z5271,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2523 49),(R Z6797 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3722,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1151,(R Z4778 u8 8),Z1151,Z1151⟩,⟨Z1878,Z5424,Z1878,Z1878⟩,⟨(R u113 Z2720 113),(R (R Z6959 u70 70) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4003 u8 8),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4888 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2076,(R Z5564 u126 126),Z2076,Z2076⟩,⟨Z2963,(R Z7215 u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4256,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1506,Z5015,Z1506,Z1506⟩,⟨(R u107 Z2272 107),(R Z5816 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3211,(R Z7535 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R Z7737 u94 94),(R u65 Z65 65)⟩,⟨(R Z1041 u88 88),(R Z4616 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1676 u80 80) u88 88),Z5297,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z6822 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3793,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1185,(R Z4802 u8 8),Z1185,Z1185⟩,⟨(R u109 Z1930 109),Z5456,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2785 u126 126),(R (R Z6976 u70 70) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4040 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1397,(R Z4935 u126 126),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5685 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3037 107),Z7419,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z921,Z4332,Z921,Z921⟩,⟨Z1575,(R Z5040 u126 126),Z1575,Z1575⟩,⟨(R u109 Z2317 109),(R (R Z6056 u70 70) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,Z7562,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3604,(R Z7779 u94 94),(R u65 Z130 65)⟩,⟨Z1093,Z4684,Z1093,Z1093⟩,⟨Z1779,(R Z5325 u126 126),Z1779,Z1779⟩,⟨(R u113 Z2617 113),(R Z6851 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,Z3858,Z347,Z347⟩,⟨Z1203,(R Z4838 u8 8),Z1203,Z1203⟩,⟨Z1980,Z5480,Z1980,Z1980⟩,⟨Z2828,(R (R Z7006 u70 70) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R Z616 u80 80),Z4084,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1432,Z4958,Z1432,Z1432⟩,⟨(R u43 Z2212 43),Z5737,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3078,(R Z7459 u94 94),Z3078,Z3078⟩⟩,⟨⟨Z970,Z4392,Z970,Z970⟩,⟨Z1591,Z5210,Z1591,Z1591⟩,⟨(R u45 Z2335 45),(R Z6464 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3313 u112 112) u126 126),(R Z7601 u94 94),(R (R Z3313 u112 112) u126 126),(R (R Z3313 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨Z180,Z3672,Z7801,Z180⟩,⟨Z1109,(R Z4742 u8 8),Z1109,Z1109⟩,⟨Z1843,Z5375,Z1843,Z1843⟩,⟨Z2669,(R Z6933 u70 70),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z437 65),Z3884,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1287 90),(R Z4861 u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2021 u47 47),Z5529,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7094,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z4196,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R u90 Z1453 90),Z4993,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2239 107),Z5773,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3119 45),(R Z7509 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z993,(R Z4508 u126 126),Z993,Z993⟩,⟨Z1613,Z5247,Z1613,Z1613⟩,⟨(R u113 Z2506 113),(R Z6721 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3380,(R Z7648 u88 88),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3418,(R (R Z7654 u88 88) u94 94),(R u1 Z18 1)⟩,⟨Z998,Z4524,Z998,Z998⟩,⟨Z1618,(R Z5256 u126 126),Z1618,Z1618⟩,⟨(R u113 Z2511 113),Z6758,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z186,Z3684,Z7818,Z186⟩,⟨Z1114,(R (R Z4749 u8 8) u126 126),Z1114,Z1114⟩,⟨Z1858,Z5391,Z1858,Z1858⟩,⟨Z2678,(R Z6940 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z3975 u8 8),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1337 90),(R Z4868 u8 8),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2043,(R Z5540 u126 126),Z2043,Z2043⟩,⟨(R u49 Z2908 49),(R Z7138 u94 94),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z729 16),Z4214,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1458,Z5001,Z1458,Z1458⟩,⟨(R u43 Z2244 43),Z5787,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3150 109),(R Z7522 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R Z7683 u88 88),(R u1 Z36 1)⟩,⟨Z1023,Z4578,Z1023,Z1023⟩,⟨(R u16 Z1641 16),Z5279,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2528 49),Z6805,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3756,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1156,(R Z4785 u8 8),Z1156,Z1156⟩,⟨Z1884,Z5443,Z1884,Z1884⟩,⟨Z2752,(R Z6964 u70 70),Z2752,Z2752⟩⟩,⟨⟨Z512,(R Z4011 u8 8),Z512,Z512⟩,⟨Z1381,(R Z4902 u8 8),Z1381,Z1381⟩,⟨(R u120 Z2085 120),Z5576,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u90 Z2988 90),(R Z7261 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4274,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1515 u94 94),Z5022,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),Z5827,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3237 u47 47),Z7542,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3555,Z7750,(R u1 Z89 1)⟩,⟨Z1065,Z4639,Z1065,Z1065⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5311,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6828 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,Z3810,Z331,Z331⟩,⟨Z1190,(R Z4807 u8 8),Z1190,Z1190⟩,⟨Z1946,Z5465,Z1946,Z1946⟩,⟨(R Z2811 u56 56),(R (R Z6981 u70 70) u88 88),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4048 u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1410,Z4942,Z1410,Z1410⟩,⟨Z2178,Z5710,Z2178,Z2178⟩,⟨Z3047,(R Z7427 u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u90 Z927 90),Z4348,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1580,(R Z5054 u126 126),Z1580,Z1580⟩,⟨(R u109 Z2323 109),Z6140,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u48 Z3270 48),(R Z7572 u88 88),(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3619,(R Z7786 u94 94),(R Z164 u8 8)⟩,⟨Z1098,Z4727,Z1098,Z1098⟩,⟨(R u43 Z1789 43),Z5337,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2650 u56 56),Z6856,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z352,Z3866,Z352,Z352⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4847 u8 8) u126 126),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z1992 u70 70),Z5491,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u120 Z2868 120),(R Z7018 u70 70),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4092,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1442 90),Z4965,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R (R u43 Z2225 43) u47 47),Z5754,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3098,Z7491,Z3098,Z3098⟩⟩,⟨⟨Z981,(R Z4414 u126 126),Z981,Z981⟩,⟨Z1602,Z5215,Z1602,Z1602⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6576 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3326,Z7612,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R (R Z7658 u88 88) u94 94),(R u65 Z22 65)⟩,⟨Z1002,(R Z4546 u126 126),Z1002,Z1002⟩,⟨Z1622,Z5262,Z1622,Z1622⟩,⟨(R u113 Z2516 113),(R Z6784 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z190,Z3708,Z7842,Z190⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4770 u8 8),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1866,(R Z5415 u126 126),Z1866,Z1866⟩,⟨(R u49 Z2688 49),(R Z6945 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u90 Z488 90),(R Z3984 u8 8),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1347 90),(R Z4875 u8 8),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2048,Z5545,Z2048,Z2048⟩,⟨Z2942,(R Z7142 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z767,Z4228,Z767,Z767⟩,⟨Z1469,Z5006,Z1469,Z1469⟩,⟨(R u48 (R u43 Z2248 43) 48),Z5793,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨Z3171,Z7526,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3510,(R Z7699 u94 94),(R u1 Z40 1)⟩,⟨Z1030,Z4586,Z1030,Z1030⟩,⟨(R u16 Z1645 16),Z5286,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2532 49),Z6811,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3761,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1160,(R Z4792 u8 8),Z1160,Z1160⟩,⟨Z1888,Z5447,Z1888,Z1888⟩,⟨(R Z2760 u56 56),(R Z6968 u70 70),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4019 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1385,Z4925,Z1385,Z1385⟩,⟨(R u120 Z2094 120),Z5653,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u43 Z3009 43),(R Z7402 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4310,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1523,Z5028,Z1523,Z1523⟩,⟨(R u45 Z2309 45),(R Z5860 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3250,Z7546,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R Z7769 u94 94),(R u65 Z116 65)⟩,⟨Z1076,Z4646,Z1076,Z1076⟩,⟨Z1742,Z5316,Z1742,Z1742⟩,⟨(R u113 Z2602 113),Z6841,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z335,Z3817,Z335,Z335⟩,⟨Z1194,(R Z4814 u8 8),Z1194,Z1194⟩,⟨Z1959,(R Z5471 u126 126),Z1959,Z1959⟩,⟨(R u120 Z2817 120),(R Z6995 u70 70),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z589,Z4064,Z589,Z589⟩,⟨Z1419,(R Z4950 u126 126),Z1419,Z1419⟩,⟨Z2200,Z5718,Z2200,Z2200⟩,⟨Z3065,(R Z7432 u88 88),Z3065,Z3065⟩⟩,⟨⟨Z941,(R Z4364 u126 126),Z941,Z941⟩,⟨Z1584,Z5197,Z1584,Z1584⟩,⟨(R u109 Z2327 109),(R Z6314 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3277,(R Z7576 u88 88),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z173,Z3641,(R Z7791 u94 94),Z173⟩,⟨Z1102,(R Z4734 u8 8),Z1102,Z1102⟩,⟨(R u107 Z1819 107),Z5355,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2659 120),(R Z6897 u70 70),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3875,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1275 u26 26),(R Z4852 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1996,Z5498,Z1996,Z1996⟩,⟨(R u120 Z2874 120),(R Z7033 u70 70),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u109 Z659 109),Z4112,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1446,Z4971,Z1446,Z1446⟩,⟨(R u107 Z2229 107),Z5760,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3102,(R Z7502 u88 88),Z3102,Z3102⟩⟩,⟨⟨Z985,Z4474,Z985,Z985⟩,⟨Z1606,Z5221,Z1606,Z1606⟩,⟨(R u48 (R Z2456 u47 47) 48),(R Z6586 u94 94),(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨Z3353,Z7629,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R Z7667 u88 88),(R u65 Z26 65)⟩,⟨Z1006,Z4556,Z1006,Z1006⟩,⟨(R u16 Z1628 16),Z5268,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2520 113),(R Z6794 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z194,Z3716,Z194,Z194⟩,⟨Z1148,(R Z4775 u8 8),Z1148,Z1148⟩,⟨Z1875,Z5420,Z1875,Z1875⟩,⟨(R u113 Z2714 113),(R Z6955 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z496 78),(R Z3992 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4882 u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u48 Z2054 48),Z5556,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2957,Z7167,Z2957,Z2957⟩⟩,⟨⟨(R Z775 u80 80),(R Z4248 u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1477,Z5012,Z1477,Z1477⟩,⟨(R u43 Z2252 43),(R Z5800 u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3181,(R Z7532 u94 94),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R Z7734 u94 94),(R u1 Z45 1)⟩,⟨(R Z1037 u88 88),Z4596,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5292,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2552 113),(R Z6819 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z317,Z3767,Z317,Z317⟩,⟨Z1167,(R Z4798 u8 8),Z1167,Z1167⟩,⟨(R u109 Z1918 109),Z5453,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2773 120),(R (R Z6972 u70 70) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4026 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1393,Z4929,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5671,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3031 107),(R Z7414 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z906,Z4326,Z906,Z906⟩,⟨Z1572,Z5035,Z1572,Z1572⟩,⟨(R u109 Z2314 109),(R Z6042 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,Z7555,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3587,(R Z7776 u94 94),(R u65 Z126 65)⟩,⟨Z1089,Z4664,Z1089,Z1089⟩,⟨Z1772,Z5320,Z1772,Z1772⟩,⟨(R u113 Z2613 113),Z6847,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,Z3830,Z343,Z343⟩,⟨(R Z1198 u88 88),(R Z4823 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1970,Z5475,Z1970,Z1970⟩,⟨(R u120 Z2821 120),(R (R Z7003 u70 70) u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4078,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1423,Z4955,Z1423,Z1423⟩,⟨Z2204,(R Z5730 u126 126),Z2204,Z2204⟩,⟨Z3073,(R Z7455 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z967,Z4380,Z967,Z967⟩,⟨Z1588,(R Z5206 u126 126),Z1588,Z1588⟩,⟨(R u48 (R u45 Z2331 45) 48),Z6372,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3297,(R Z7598 u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z177,Z3654,(R Z7795 u94 94),Z177⟩,⟨Z1106,(R Z4739 u8 8),Z1106,Z1106⟩,⟨Z1833,Z5372,Z1833,Z1833⟩,⟨(R u120 Z2665 120),(R (R Z6905 u70 70) u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨(R u90 Z1283 90),(R Z4858 u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2017 u47 47),Z5521,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u120 Z2883 120),(R Z7086 u94 94),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R Z4116 u126 126),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R u90 Z1450 90),Z4978,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2236 107),Z5767,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3108 45),(R Z7506 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z990,Z4488,Z990,Z990⟩,⟨Z1610,Z5229,Z1610,Z1610⟩,⟨(R u49 Z2495 49),(R Z6600 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3373,(R Z7645 u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7674 u88 88),(R u65 Z30 65)⟩,⟨Z1010,Z4562,Z1010,Z1010⟩,⟨Z1634,Z5274,Z1634,Z1634⟩,⟨(R u49 Z2524 49),Z6798,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1152,(R Z4781 u8 8),Z1152,Z1152⟩,⟨Z1879,Z5425,Z1879,Z1879⟩,⟨(R u113 Z2725 113),(R Z6960 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4004 u8 8),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4891 u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u120 Z2078 120),Z5565,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R Z2971 u26 26),(R Z7218 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z4260,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1507,Z5018,Z1507,Z1507⟩,⟨(R u107 Z2276 107),Z5817,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3232 u47 47),(R Z7536 u94 94),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R Z7738 u94 94),(R u65 Z69 65)⟩,⟨Z1042,Z4620,Z1042,Z1042⟩,⟨(R (R (R Z1677 u80 80) u88 88) u94 94),Z5300,(R (R (R Z1677 u80 80) u88 88) u94 94),(R (R (R Z1677 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2556 113),(R Z6823 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3794,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1186,(R Z4803 u8 8),Z1186,Z1186⟩,⟨(R u109 Z1931 109),Z5457,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,(R (R Z6977 u70 70) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4043 u8 8) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1403,Z4936,Z1403,Z1403⟩,⟨Z2155,Z5686,Z2155,Z2155⟩,⟨(R u107 Z3041 107),Z7422,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z922,Z4334,Z922,Z922⟩,⟨Z1576,Z5041,Z1576,Z1576⟩,⟨(R u109 Z2319 109),(R (R Z6066 u70 70) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3264,(R Z7567 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z139,Z3613,(R Z7780 u94 94),Z139⟩,⟨Z1094,(R Z4688 u126 126),Z1094,Z1094⟩,⟨Z1780,Z5326,Z1780,Z1780⟩,⟨Z2626,(R Z6852 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z348,Z3859,Z348,Z348⟩,⟨Z1206,(R Z4839 u8 8),Z1206,Z1206⟩,⟨Z1981,Z5481,Z1981,Z1981⟩,⟨Z2831,(R (R Z7007 u70 70) u94 94),Z2831,Z2831⟩⟩,⟨⟨(R Z617 u80 80),Z4086,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1433,Z4959,Z1433,Z1433⟩,⟨(R u43 Z2213 43),(R Z5750 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3083,(R Z7460 u94 94),Z3083,Z3083⟩⟩,⟨⟨Z971,Z4396,Z971,Z971⟩,⟨Z1592,Z5211,Z1592,Z1592⟩,⟨(R u45 Z2337 45),(R Z6484 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,(R Z7602 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z181,Z3675,Z7802,Z181⟩,⟨Z1110,(R Z4743 u8 8),Z1110,Z1110⟩,⟨Z1849,Z5376,Z1849,Z1849⟩,⟨(R u120 Z2671 120),(R (R Z6934 u70 70) u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,(R Z4862 u8 8),Z1293,Z1293⟩,⟨(R Z2022 u47 47),(R Z5530 u126 126),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7098 u94 94),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4200,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u90 Z1454 90),Z4994,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2240 107),Z5776,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3121 45),(R Z7510 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z994,Z4512,Z994,Z994⟩,⟨Z1614,Z5248,Z1614,Z1614⟩,⟨(R u113 Z2507 113),(R (R Z6722 u70 70) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,(R Z7650 u88 88),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33537 ok33537)
