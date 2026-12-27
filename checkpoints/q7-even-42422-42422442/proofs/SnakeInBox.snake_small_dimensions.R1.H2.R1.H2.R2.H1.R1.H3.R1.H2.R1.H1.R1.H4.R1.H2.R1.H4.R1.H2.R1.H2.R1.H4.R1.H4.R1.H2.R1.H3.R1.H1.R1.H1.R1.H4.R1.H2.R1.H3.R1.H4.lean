import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s35980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 3959676955) (lf 954842294161932304) (lf 3959676955) (lf 3959676955)) (node (lf 101717040857256) (lf 7822257255745224917044) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389402717) (lf 76973196574732) (lf 8389402717) (lf 8389402717))) (node (node (lf 79790579942186610048679940) (lf 878288798956634136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 756691601501437980) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 112156629106752) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 765702107344224292) (lf 16846250155) (lf 16846250155))) (node (node (lf 7527046280383705464964) (lf 107213926957100) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228210703) (lf 954875276826345500) (lf 4228210703) (lf 4228210703)) (node (lf 1679437) (lf 116011094556710) (lf 1679437) (lf 1679437)) (node (lf 2056379) (lf 846770199440212004) (lf 2056379) (lf 2056379))) (node (node (lf 83418980840616371454885892) (lf 116561319559252) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702591025301) (lf 7379517376979811090472) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 747672311913824264) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326245) (lf 104466221760574) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3228009) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777399822) (lf 6641539518842936737816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911276715) (lf 954862083492184116) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457348688) (lf 7010501416418004992014) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92919001391241) (lf 107214463729692) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999369) (lf 92363272028188) (lf 57728185999369) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 116556554829908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577880243) (lf 91270203408422) (lf 16577880243) (lf 16577880243))) (node (node (lf 113810124955787) (lf 927848737836482614) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439284441139) (lf 774706001621647390) (lf 32439284441139) (lf 32439284441139)) (node (lf 120960038027404) (lf 116010422960178) (lf 120960038027404) (lf 120960038027404)) (node (lf 3227907) (lf 6789167522324991524902) (lf 3227907) (lf 3227907))) (node (node (lf 2080579607) (lf 79169132396560) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407855654) (lf 7600959370658021179432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777815) (lf 882780299124572168) (lf 1777815) (lf 1777815)) (lf 3506487))) (node (node (node (lf 11074084997) (lf 3309941) (lf 11074084997) (lf 11074084997)) (node (lf 88521290481808) (lf 774702705234247704) (lf 88521290481808) (lf 88521290481808)) (node (lf 12685099180) (lf 900819987475267638) (lf 12685099180) (lf 12685099180)) (node (lf 1990819) (lf 103363623321614) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 10939531292) (lf 11476770955) (lf 11476770955)) (node (lf 3959775243) (lf 819754091852234780) (lf 3959775243) (lf 3959775243)) (node (lf 1646665) (lf 116007872856076) (lf 1646665) (lf 1646665)) (node (lf 134706416615636) (lf 103366442352696) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 79724190736521) (lf 954870335869190202) (lf 79724190736521) (lf 79724190736521)) (node (lf 6863008549520194945170) (lf 819742001921966110) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 116011630723140) (lf 44535523156041) (lf 44535523156041)) (node (lf 3293453) (lf 7231952432688632627242) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 7600815242275805528080) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 7600878308063751618604) (lf 105015642742935) (lf 105015642742935)) (node (lf 729161) (lf 882793497290637324) (lf 729161) (lf 729161)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 837753097870065688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 900822188377571386) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 87970863185940) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 86867861331998) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 918836583665713180) (lf 59926403915789) (lf 59926403915789)) (node (lf 118760746303684) (lf 116009483894820) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986913385) (lf 107762877825092) (lf 7986913385) (lf 7986913385))) (node (node (lf 7748434236364146507923) (lf 116561319460928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741415444) (lf 86869740879902) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1728707) (lf 747685508200841224) (lf 1728707) (lf 1728707)) (node (lf 3391773) (lf 103366039273522) (lf 3391773) (lf 3391773))) (node (node (lf 119307817394313) (lf 7822239221555506102288) (lf 119307817394313) (lf 119307817394313)) (node (lf 3825655849) (lf 918828888426643500) (lf 3825655849) (lf 3825655849)) (node (lf 1007643) (lf 6789203536828359393292) (lf 1007643) (lf 1007643)) (lf 3440975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550627475) (lf 774702701744455704) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 918833285130879028) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 828750301896310798) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605869320014209030) (lf 89620398735384) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486322021408760414342) (lf 837756396002066460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 113258019799104) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792233005) (lf 882795697656070180) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 107213927219244) (lf 1171471) (lf 1171471)) (node (lf 7449403407) (lf 113258019799068) (lf 7449403407) (lf 7449403407)) (node (lf 44535388872717) (lf 950357389318963242) (lf 44535388872717) (lf 44535388872717)) (node (lf 1711436586065756268) (lf 846777896021721124) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 117110136283283) (lf 684626310076760080) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 819747499480105000) (lf 134702322458773) (lf 134702322458773)) (node (lf 974937) (lf 801715505831755784) (lf 974937) (lf 974937)) (node (lf 3326247) (lf 1098982775300456510) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 105014166282383) (lf 711652310450946072) (lf 105014166282383) (lf 105014166282383)) (node (lf 102816351084699) (lf 7379535399074901999670) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 7231871352502177021966) (lf 1892581) (lf 1892581))) (node (node (lf 6198790635083801870468) (lf 107214866432028) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 92365419511836) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 950360685572194312) (lf 1630279) (lf 1630279)) (node (lf 8389566579) (lf 828755800662409258) (lf 8389566579) (lf 8389566579))) (node (node (lf 927828394321764490) (lf 100062001020963) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 63225878470707) (lf 6862999530218191224862) (lf 63225878470707) (lf 63225878470707)) (node (lf 61028331806735) (lf 855785089840693304) (lf 61028331806735) (lf 61028331806735)) (node (lf 3293443) (lf 828753596270444582) (lf 3293443) (lf 3293443))) (node (node (lf 2080563207) (lf 954842291477118992) (lf 2080563207) (lf 2080563207)) (node (lf 105015777091763) (lf 927833888658145320) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023623) (lf 1098953083654373384) (lf 2023623) (lf 2023623)) (lf 3473723))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 810731500105793560) (lf 352291) (lf 352291)) (node (lf 35738356244535) (lf 927841585239539766) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852597349) (lf 855762001774231566) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 13087244316) (lf 13624270987) (lf 13624270987)) (node (lf 129205167038635) (lf 98962489376796) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 950352989393338382) (lf 57729796874309) (lf 57729796874309)) (node (lf 1103514964915290292) (lf 101165808025656) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10805715087) (lf 107214866972730) (lf 10805715087) (lf 10805715087)) (node (lf 8929061901273685835922) (lf 837756400431480862) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 134154579509356) (lf 44535523123217) (lf 44535523123217)) (node (lf 3522833) (lf 855787294702420010) (lf 3522833) (lf 3522833))) (node (node (lf 10330573011789929414664) (lf 774698305040252944) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 837764092986343468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 87970326364172) (lf 14564368537) (lf 14564368537)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 107212047613968) (lf 13355835527) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 837753101896597528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028280) (lf 927843784262795322) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577781927) (lf 738671708118220820) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 107212987924510) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12684992683) (lf 102262903357468) (lf 12684992683) (lf 12684992683)) (node (lf 118760746303624) (lf 12617777235) (lf 118760746303624) (lf 118760746303624)) (node (lf 1693418338862825528) (lf 10738303080) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 29139004465171) (lf 10939760704) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025331) (lf 774711499179786280) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 87970057682952) (lf 64327135043605) (lf 64327135043605)) (node (lf 3522845) (lf 855787295641944120) (lf 3522845) (lf 3522845))) (node (node (lf 7969714099905612644488) (lf 7822257235954015617040) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543157) (lf 954857687324721196) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 7231952416195958210572) (lf 2056413) (lf 2056413)) (lf 3293521)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 10478164980977407000588) (lf 900803493189877784) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104751532957909018) (lf 98964368523316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832804045) (lf 87970460532750) (lf 14832804045) (lf 14832804045))) (node (node (lf 110510650499207) (lf 107212585041944) (lf 110510650499207) (lf 110510650499207)) (node (lf 22542605918217) (lf 927828389891653660) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 7822338331533634011208) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960527) (lf 90170691797028) (lf 7449960527) (lf 7449960527))) (node (node (lf 2080497675) (lf 98966985769012) (lf 2080497675) (lf 2080497675)) (node (lf 1360147564766511118) (lf 6346436652957855711262) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 100344237589254090412032012) (lf 950367284923760682) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1711436585663037532) (lf 855787294299766820) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 117110136283269) (lf 684626312492679184) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 837761897989619752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778311) (lf 828737105475076104) (lf 778311) (lf 778311)) (node (lf 3359023) (lf 12617318480) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 855771900802187414) (lf 6715371531134182948888) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9224227824150620029082) (lf 900819985864589366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 846770197963816974) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399558) (lf 109964249595932) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416524453) (lf 837764092583575580) (lf 12416524453) (lf 12416524453)) (node (lf 98531217785703672605851654) (lf 950350790235832332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389566549) (lf 93469226434602) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361898509) (lf 107214598537270) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031301390908245950482) (lf 810734800788160542) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 116010825613368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 3547567) (lf 103365233737766) (lf 3547567) (lf 3547567))) (node (node (lf 10671562903) (lf 711647910256951312) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091751) (lf 810742495222071340) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 639588120282644492) (lf 1777753) (lf 1777753)) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 810731504132325400) (lf 1400995) (lf 1400995)) (node (lf 35738356211743) (lf 900822184887844922) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315693637) (lf 78072574181390) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 878301993499017246) (lf 1155085) (lf 1155085)) (node (lf 1053944578930204834) (lf 900819985864507420) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57730333745161) (lf 116008007090190) (lf 57730333745161) (lf 57730333745161)) (node (lf 974951) (lf 107764757299268) (lf 974951) (lf 974951))) (node (node (lf 10805715081) (lf 112161125400640) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864371) (lf 954849988058808350) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395921) (lf 630578719991365640) (lf 53331750395921) (lf 53331750395921)) (node (lf 3293461) (lf 103365502402602) (lf 3293461) (lf 3293461))) (node (node (lf 88520954929301) (lf 810727102059282448) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953558581) (lf 900814488306450476) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 846766899294666764) (lf 1007709) (lf 1007709)) (lf 3424585))) (node (node (node (lf 1122313) (lf 79169132453904) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 954846689523925016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 21475369016) (lf 102262903668794) (lf 21475369016) (lf 21475369016)) (node (lf 7047274537) (lf 846777894947979284) (lf 7047274537) (lf 7047274537))) (node (node (lf 95117487743115) (lf 92363473551400) (lf 95117487743115) (lf 95117487743115)) (node (lf 12684992677) (lf 116553870213148) (lf 12684992677) (lf 12684992677)) (node (lf 7181295691) (lf 116011228725310) (lf 7181295691) (lf 7181295691)) (node (lf 1693417238545760312) (lf 134151156957292) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 29139004497941) (lf 109964250021960) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 6715425583125804515368) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 6125057697579801018376) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3473695) (lf 103366441943096) (lf 3473695) (lf 3473695))) (node (node (lf 7969822190145161560200) (lf 918813493921579024) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362543145) (lf 7379517383576880857140) (lf 4362543145) (lf 4362543145)) (node (lf 1728667) (lf 855787292689154060) (lf 1728667) (lf 1728667)) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 1279072873654419468) (lf 83569326391320) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 105016045559987) (lf 900818889842688052) (lf 105016045559987) (lf 105016045559987)) (node (lf 778271) (lf 6125057700878335901710) (lf 778271) (lf 778271))) (node (node (lf 84122371432581) (lf 107213658325020) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 774711497837576220) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 954875277631717452) (lf 125908377247941) (lf 125908377247941)) (node (lf 111830139851395719213236274) (lf 103365234393126) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 113809185431691) (lf 878304194132918326) (lf 113809185431691) (lf 113809185431691)) (node (lf 1417361) (lf 756691605259616286) (lf 1417361) (lf 1417361)) (node (lf 121509793800333) (lf 116009886138410) (lf 121509793800333) (lf 121509793800333)) (node (lf 16779231422) (lf 103365099765796) (lf 16779231422) (lf 16779231422))) (node (node (lf 7822230218758660702340) (lf 774698303697944592) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772796967) (lf 954855485616947240) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038938879508502) (lf 103363220668424) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3424565) (lf 12617351272) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 88521357598865) (lf 756688306724732952) (lf 88521357598865) (lf 88521357598865)) (node (lf 103916399665325) (lf 100062001102902) (lf 103916399665325) (lf 103916399665325)) (node (lf 1990891) (lf 846777894545326094) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 116559171977244) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 927836086473162780) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 116011094343692) (lf 15503843527) (lf 15503843527)) (node (lf 68727329169461) (lf 828760198708920370) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035389073414974177288) (lf 107214866481210) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133602945179827) (lf 7527091324072197799966) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813011087502) (lf 14161510480) (lf 113813011087502) (lf 113813011087502)) (node (lf 3293449) (lf 91266445082662) (lf 3293449) (lf 3293449))) (node (node (lf 12282159251) (lf 6862945479326081286160) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 6863008545114027376684) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 765699906978791436) (lf 5973385241) (lf 5973385241)) (lf 3506497))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 88253503491431971867082756) (lf 7527091320773662916632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 102261024358458) (lf 4228341791) (lf 4228341791)) (node (lf 6778560549) (lf 765699907515662356) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932939) (lf 900827138461597726) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417261) (lf 100062001020956) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 116011094409236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577880247) (lf 12617777262) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 113262784528448) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 918821191845249054) (lf 31339638464533) (lf 31339638464533)) (node (lf 680003) (lf 639585919246123016) (lf 680003) (lf 680003)) (node (lf 3424537) (lf 846777896961245234) (lf 3424537) (lf 3424537))) (node (node (lf 101715631349909) (lf 819734301314039824) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953558569) (lf 94564442964012) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007699) (lf 6567806579146423091212) (lf 1007699) (lf 1007699)) (lf 3457357))) (node (node (node (lf 22541666230281) (lf 79171279937552) (lf 22541666230281) (lf 22541666230281)) (node (lf 3691307015) (lf 7822320290746845429784) (lf 3691307015) (lf 3691307015)) (node (lf 614467) (lf 109957605818432) (lf 614467) (lf 614467)) (node (lf 13282128667113555558440) (lf 103364026007572) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552868493) (lf 878304193461829676) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 927851479636181020) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 950352990869733412) (lf 15772262603) (lf 15772262603)) (node (lf 8389615675) (lf 747687703466000420) (lf 8389615675) (lf 8389615675))) (node (node (lf 46731190509573) (lf 113262784675918) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916265447573) (lf 810740298346299432) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206549) (lf 738665112659066888) (lf 134705007206549) (lf 134705007206549)) (node (lf 3195173) (lf 882806689282687032) (lf 3195173) (lf 3195173))) (node (node (lf 1946378251) (lf 79173159223312) (lf 1946378251) (lf 1946378251)) (node (lf 101717107974297) (lf 819754096549871668) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126020867216195738) (lf 103363489153036) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3424599))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 10671579283) (lf 79173159485456) (lf 10671579283) (lf 10671579283)) (node (lf 101717040857240) (lf 837768493180338228) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321693) (lf 738678309348737038) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760533807327459983364) (lf 878301993096364056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819747502366670982) (lf 774706000279355420) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 46734412161093) (lf 112158508154944) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772246187) (lf 828752502127525924) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891648401546) (lf 927848737165393964) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449600043) (lf 112156629106716) (lf 7449600043) (lf 7449600043)) (node (lf 59928551710789) (lf 855775194236043302) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315707) (lf 7010528450110397169700) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371656237060) (lf 8322285603) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915996881045) (lf 7527091329569755938856) (lf 103915996881045) (lf 103915996881045)) (node (lf 9002984002601856041108) (lf 6789167505832317108232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162407) (lf 104466221957182) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777367054) (lf 6715326495137909162008) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138001528610995) (lf 954862085371232308) (lf 138001528610995) (lf 138001528610995)) (node (lf 1585320401457315920) (lf 738668411462385678) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110511187435657) (lf 100066497314844) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920940896786378440712) (lf 918826688060915740) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8412634141899923931268) (lf 950340894362599432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846315699) (lf 91270203424806) (lf 16846315699) (lf 16846315699))) (node (node (lf 113810124955783) (lf 954863182198259747) (lf 113810124955783) (lf 113810124955783)) (node (lf 30240126951443) (lf 774706003769131038) (lf 30240126951443) (lf 30240126951443)) (node (lf 990904631520952460) (lf 116010422992946) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3252619) (lf 846770199574429734) (lf 3252619) (lf 3252619))) (node (node (lf 1677910023) (lf 900799095143366672) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 7822320299542938452008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 74773770665992) (lf 1728711) (lf 1728711)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 10805772432) (lf 774702707113295896) (lf 10805772432) (lf 10805772432)) (node (lf 103916332548268) (lf 7822338321638029361206) (lf 103916332548268) (lf 103916332548268)) (node (lf 8929278100447367282850) (lf 103363623354382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 6442999836) (lf 13624254603) (lf 13624254603)) (node (lf 7181131819) (lf 837768490630152220) (lf 7181131819) (lf 7181131819)) (node (lf 44535120453701) (lf 1098994316951322636) (lf 44535120453701) (lf 44535120453701)) (node (lf 134706416615604) (lf 855785095008075832) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731956877) (lf 102261024309283) (lf 9731956877) (lf 9731956877)) (node (lf 8929061901273753084066) (lf 837756396404949022) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412365) (lf 116011630952516) (lf 53331750412365) (lf 53331750412365)) (node (lf 3375377) (lf 828755795293700138) (lf 3375377) (lf 3375377))) (node (node (lf 31337759301641) (lf 7822176171160722800656) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 7822239236948668891180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 87970326118412) (lf 5973286937) (lf 5973286937)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 7527109335172172431384) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 7822338323837052616762) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 87970863218708) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888517) (lf 89620801650718) (lf 24740957888517) (lf 24740957888517)) (node (lf 1351104630041640972) (lf 927843783054671900) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 972888033719779464) (lf 116009886548010) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7852597305) (lf 1098986071956291652) (lf 7852597305) (lf 7852597305))) (node (node (lf 1220629) (lf 10939531328) (lf 1220629) (lf 1220629)) (node (lf 103916265447603) (lf 6641602578033813061672) (lf 103916265447603) (lf 103916265447603)) (node (lf 1990867) (lf 765699906710355976) (lf 1990867) (lf 1990867)) (node (lf 3440925) (lf 103366039289906) (lf 3440925) (lf 3440925))) (node (node (lf 119309428072601) (lf 819734303461523472) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825655833) (lf 918828890305691692) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608356753915930) (lf 801717706734059532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 12550627467) (lf 819738698689249304) (lf 12550627467) (lf 12550627467)) (node (lf 34638576115755) (lf 927840484519837748) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369933) (lf 103364831592462) (lf 8389369933) (lf 8389369933))) (node (node (lf 79791760605869320014209028) (lf 83567380529176) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035927981061849222) (lf 86865713807388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 116554675683392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13429788191944845590604) (lf 90170691551268) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2080514063) (lf 94568939749420) (lf 2080514063) (lf 2080514063)) (node (lf 7449600015) (lf 116554675683356) (lf 7449600015) (lf 7449600015)) (node (lf 59928820162573) (lf 950360687853895722) (lf 59928820162573) (lf 59928820162573)) (node (lf 1711436586065756252) (lf 7010591500505180471332) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 99516071190661) (lf 5829855753602429288464) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 837761893963087912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729111) (lf 846777894142672904) (lf 729111) (lf 729111)) (node (lf 3457321) (lf 107764756643908) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 105014032031895) (lf 711652312329994264) (lf 105014032031895) (lf 105014032031895)) (node (lf 138001260109995) (lf 7822257256844736544822) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 747675610717143054) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 4295254044) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416524455) (lf 92367298560028) (lf 12416524455) (lf 12416524455)) (node (lf 5302198343) (lf 116011094310920) (lf 5302198343) (lf 5302198343)) (node (lf 7852679253) (lf 103365502828586) (lf 7852679253) (lf 7852679253))) (node (node (lf 927828394321764486) (lf 100066497658934) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 63225610002451) (lf 810734798640676894) (lf 63225610002451) (lf 63225610002451)) (node (lf 61028197556295) (lf 855785090645999672) (lf 61028197556295) (lf 61028197556295)) (node (lf 3318163) (lf 828753597881057318) (lf 3318163) (lf 3318163))) (node (node (lf 3691241495) (lf 79171279880208) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957927) (lf 954855486422417448) (lf 101717107957927) (lf 101717107957927)) (node (lf 1630359) (lf 720654015100207116) (lf 1630359) (lf 1630359)) (lf 3506491))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 7379508360984463310872) (lf 417827) (lf 417827)) (node (lf 4362592315) (lf 954863183003811894) (lf 4362592315) (lf 4362592315)) (node (lf 7047258181) (lf 882783597659455502) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 878294296917508126) (lf 11476885643) (lf 11476885643)) (node (lf 129204227498123) (lf 98964368424988) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535120437257) (lf 103363623149582) (lf 44535120437257) (lf 44535120437257)) (node (lf 134705476960436) (lf 101165808058424) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 88520417976457) (lf 109962102112320) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 900806791725056030) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 720652915320127496) (lf 53331750412305) (lf 53331750412305)) (node (lf 3358995) (lf 882808892466692138) (lf 3358995) (lf 3358995))) (node (node (lf 10330573028832560988180) (lf 774698307187736592) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651826838) (lf 7822257251347178405932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 1098966279404814348) (lf 14564270233) (lf 14564270233)) (lf 3293511))) (node (node (node (lf 11208417415) (lf 878288798419763216) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113757855906) (lf 900803493190172696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028280) (lf 927843786141843514) (lf 175926223028280) (lf 175926223028280)) (node (lf 15503777959) (lf 6789167512429386874900) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 878304193193394216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234445) (lf 109955995140124) (lf 11611234445) (lf 11611234445)) (node (lf 118760746287240) (lf 14161510560) (lf 118760746287240) (lf 118760746287240)) (node (lf 1693418338862694456) (lf 10738319464) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 46731190509587) (lf 8322048064) (lf 46731190509587) (lf 46731190509587)) (node (lf 103915996995749) (lf 7822194198753371848744) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632900) (lf 87970057879560) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3359007) (lf 103366441697336) (lf 3359007) (lf 3359007))) (node (node (lf 7969822190145161576596) (lf 837748701971038224) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825639465) (lf 94566322274348) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 828739304229896204) (lf 1810587) (lf 1810587)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1597573) (lf 1597573)) (node (lf 1279072873654468628) (lf 918817891967795224) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11585104751532957843482) (lf 7527172400960118521908) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832795852) (lf 87970460565518) (lf 14832795852) (lf 14832795852))) (node (node (lf 92919001325703) (lf 107212585271320) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241189) (lf 954849988058529820) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 954873078608461896) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927759) (lf 1098968479770247204) (lf 7449927759) (lf 7449927759))) (node (node (lf 2080497671) (lf 107214463828020) (lf 2080497671) (lf 2080497671)) (node (lf 1360147564766478350) (lf 6715371534432717832222) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 100344827939109294114947084) (lf 116009885892650) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056439) (lf 103365099520036) (lf 2056439) (lf 2056439))) (node (node (lf 810731505810817156) (lf 7822104113566684741648) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 900812289283194920) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974919) (lf 855787292420718600) (lf 974919) (lf 974919)) (node (lf 3162419) (lf 12617351248) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483134469) (lf 3211631) (lf 2483134469) (lf 2483134469)) (node (lf 855771900802187406) (lf 756688304577249304) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9224227824150619963546) (lf 918834384642506806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 765690009226657806) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399556) (lf 113260637044764) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342749833) (lf 94562295316508) (lf 11342749833) (lf 11342749833)) (node (lf 13893181639) (lf 950352989259120652) (lf 13893181639) (lf 13893181639)) (node (lf 8389566517) (lf 93469226631210) (lf 8389566517) (lf 8389566517))) (node (node (lf 44531361898505) (lf 102258876825635) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319405306755432466) (lf 810734802667208734) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644899552838074382) (lf 116010825646136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 3358983) (lf 103365233934374) (lf 3358983) (lf 3358983))) (node (node (lf 10268893319) (lf 7822131135164449013776) (lf 10268893319) (lf 10268893319)) (node (lf 105015777091735) (lf 7527082324569524437036) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288981) (lf 720657313635139596) (lf 6510288981) (lf 6510288981)) (lf 3408193))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 6863008534118911098904) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 918836583665762362) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 78072708399118) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559947) (lf 878304192522305566) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053936882281627786) (lf 918834384642424860) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877828) (lf 950350790772703252) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 974903) (lf 12617777232) (lf 974903) (lf 974903))) (node (node (lf 720655664502898824) (lf 112155286855744) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 29140480991253) (lf 86867861569566) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 720654014831771656) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326229) (lf 103365502418986) (lf 3326229) (lf 3326229))) (node (node (lf 88520954929289) (lf 810727104206766096) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339772813353) (lf 918828887084367916) (lf 31339772813353) (lf 31339772813353)) (node (lf 761883) (lf 7010501415318493364236) (lf 761883) (lf 761883)) (lf 3457353))) (node (node (node (lf 13745036271623) (lf 89619861864464) (lf 13745036271623) (lf 13745036271623)) (node (lf 1368103) (lf 83569326686232) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 918844280247222336) (lf 1597507) (lf 1597507)) (node (lf 7047258185) (lf 7010591491709087449108) (lf 7047258185) (lf 7047258185))) (node (node (lf 112709673787531) (lf 107213658521640) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611185293) (lf 6442975260) (lf 11611185293) (lf 11611185293)) (node (lf 5302214667) (lf 10738098256) (lf 5302214667) (lf 5302214667)) (node (lf 2056315) (lf 6272640672762163413028) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 927853686511222860) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 810740296198815784) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 6789140484234552836104) (lf 119311307415701) (lf 119311307415701)) (node (lf 3490079) (lf 1098981675520393272) (lf 3490079) (lf 3490079))) (node (node (lf 1269787) (lf 927820693310537744) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 7600878312461798129716) (lf 4362543129) (lf 4362543129)) (node (lf 2056395) (lf 103363488907276) (lf 2056395) (lf 2056395)) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 1302559) (lf 83571205439512) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 918833286473154612) (lf 105016045559979) (lf 105016045559979)) (node (lf 12986944728738600517712) (lf 6272631653468280750094) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499205) (lf 94568939094044) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833158153) (lf 810740295393411100) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 954875279510765644) (lf 117111747289221) (lf 117111747289221)) (node (lf 16846332147) (lf 855775199403425830) (lf 16846332147) (lf 16846332147))) (node (node (lf 87420906365063) (lf 100066497396790) (lf 87420906365063) (lf 87420906365063)) (node (lf 1384593) (lf 756691607138664478) (lf 1384593) (lf 1384593)) (node (lf 120960038027460) (lf 1098994318964588586) (lf 120960038027460) (lf 120960038027460)) (node (lf 3162371) (lf 1098981674178215972) (lf 3162371) (lf 3162371))) (node (node (lf 954862087049461892) (lf 810727101253779472) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772796951) (lf 92365419708456) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777875) (lf 103363220701192) (lf 1777875) (lf 1777875)) (node (lf 3359031) (lf 12617367656) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (node (lf 88521290481808) (lf 6715389545532692463640) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916332548268) (lf 100063880151094) (lf 103916332548268) (lf 103916332548268)) (node (lf 1925315) (lf 828740404009959438) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 116553870237724) (lf 2885804043) (lf 2885804043)) (node (lf 3959791659) (lf 954857684640038940) (lf 3959791659) (lf 3959791659)) (node (lf 13893165191) (lf 950363984375562252) (lf 13893165191) (lf 13893165191)) (node (lf 112434676543674628493180980) (lf 103366039699506) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1225023080250851340) (lf 900827140340645946) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 102816485367955) (lf 7600878300367170224158) (lf 102816485367955) (lf 102816485367955)) (node (lf 13893189774) (lf 14161510504) (lf 13893189774) (lf 13893189774)) (node (lf 3326217) (lf 801734199408476202) (lf 3326217) (lf 3326217))) (node (node (lf 10671546503) (lf 756683906530738192) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 819749694476828716) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 828750301762093068) (lf 6510288969) (lf 6510288969)) (lf 3522881))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414894044227608610) (lf 7822239225953552613400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309023) (lf 102262903406650) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 801728704534691860) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559941) (lf 918841536971112478) (lf 15944059559941) (lf 15944059559941)) (node (lf 24741897609229) (lf 100063880069148) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 950367283447365652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023655) (lf 134153036365940) (lf 2023655) (lf 2023655))) (node (node (lf 82814444134824463330082835) (lf 116553870213155) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864357) (lf 927828391100006430) (lf 64325255864357) (lf 64325255864357)) (node (lf 942163) (lf 639585921259388936) (lf 942163) (lf 942163)) (node (lf 3490073) (lf 828760195219259442) (lf 3490073) (lf 3490073))) (node (node (lf 101715094446217) (lf 7379517363785671557136) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 94566322012204) (lf 35737953558553) (lf 35737953558553)) (node (lf 679963) (lf 6789167508031340363788) (lf 679963) (lf 679963)) (lf 3490125))) (node (node (node (lf 40133852274697) (lf 79171280199696) (lf 40133852274697) (lf 40133852274697)) (node (lf 6912663591) (lf 954846690329395224) (lf 6912663591) (lf 6912663591)) (node (lf 1614019) (lf 109959484866624) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 1098981673104474132) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 94562295316515) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228210727) (lf 954873077803057180) (lf 4228210727) (lf 4228210727)) (node (lf 13758980235) (lf 116011094540324) (lf 13758980235) (lf 13758980235)) (node (lf 8255266875) (lf 747687705076613156) (lf 8255266875) (lf 8255266875))) (node (node (lf 46732801187861) (lf 113262784905294) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859493557) (lf 810740300225347624) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470204565) (lf 6789149491433807593480) (lf 134704470204565) (lf 134704470204565)) (node (lf 3227941) (lf 101162318364728) (lf 3227941) (lf 3227941))) (node (node (lf 3959660571) (lf 7822320286348798918672) (lf 3959660571) (lf 3959660571)) (node (lf 101717107875993) (lf 837768491032854580) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810525) (lf 855760901994168332) (lf 1810525) (lf 1810525)) (lf 3473751))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 10671579275) (lf 711652306021744664) (lf 10671579275) (lf 10671579275)) (node (lf 101717040758936) (lf 837768495059386420) (lf 101717040758936) (lf 101717040758936)) (node (lf 6241820749) (lf 747685508603494414) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760605864921497911300) (lf 878304192119652376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981128999074) (lf 810734797835190300) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 55531042054213) (lf 954876376337989696) (lf 55531042054213) (lf 55531042054213)) (node (lf 137454725709994) (lf 103365100175396) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 918828891447050372) (lf 94564442800163) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449436175) (lf 112158508154908) (lf 7449436175) (lf 7449436175)) (node (lf 59928551710733) (lf 91266445107238) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250171) (lf 846774597486788644) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516071190675) (lf 8322285635) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460773) (lf 7822239234749645635624) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002017000365523092) (lf 846770197561163784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211559) (lf 104466221989950) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 6862900447727854010392) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911211163) (lf 98964368785460) (lf 105015911211163) (lf 105015911211163)) (node (lf 942183) (lf 738668411596603406) (lf 942183) (lf 942183))) (node (node (lf 110512261177481) (lf 107214597963804) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766245) (lf 927833887449874460) (lf 11342766245) (lf 11342766245)) (node (lf 8412670170696942895236) (lf 950352988990685192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224480056519836713138) (lf 1098969579281874982) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 711647915559436422) (lf 954863182198366262) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 63225610018867) (lf 774706005648179230) (lf 63225610018867) (lf 63225610018867)) (node (lf 120960037978252) (lf 103366441721912) (lf 120960037978252) (lf 120960037978252)) (node (lf 3260675) (lf 846777896155938854) (lf 3260675) (lf 3260675))) (node (node (lf 3691192343) (lf 918813493921284112) (lf 3691192343) (lf 3691192343)) (node (lf 93696104703966975552176150) (lf 900812290893873192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023635) (lf 74774039101448) (lf 2023635) (lf 2023635)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 6715425574329711493144) (lf 303139) (lf 303139)) (node (lf 12685050028) (lf 918834385984782390) (lf 12685050028) (lf 12685050028)) (node (lf 1876069) (lf 103363623370766) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 13087014940) (lf 10403045515) (lf 10403045515)) (node (lf 90068884532266470469812234) (lf 98960341893148) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259987013) (lf 116009215311886) (lf 57729259987013) (lf 57729259987013)) (node (lf 134706416484532) (lf 882806692772347960) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 88520417992841) (lf 102261024383034) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929043885775664726162) (lf 7822257243650597011486) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 14160855120) (lf 44535523155985) (lf 44535523155985)) (node (lf 3408145) (lf 828755796904312874) (lf 3408145) (lf 3408145))) (node (node (lf 31337759285257) (lf 756683908678221840) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 819749696624312364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729113) (lf 87970326315020) (lf 729113) (lf 729113)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 13086752803) (lf 13355786375) (lf 13355786375)) (node (lf 99517145063557) (lf 7822257240352062128152) (lf 99517145063557) (lf 99517145063557)) (node (lf 105015844192414) (lf 918836585008037946) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047274535) (lf 1098966279941685268) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932933) (lf 86867861594142) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351139264859242508) (lf 954865381221548060) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 110514207752328) (lf 101165807853624) (lf 110514207752328) (lf 110514207752328)) (node (lf 7852466233) (lf 10738270288) (lf 7852466233) (lf 7852466233))) (node (node (lf 15944596496403) (lf 13087014976) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740197) (lf 6715389554328785485864) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 828750301493657608) (lf 1728659) (lf 1728659)) (node (lf 3473693) (lf 1098981675117740082) (lf 3473693) (lf 3473693))) (node (node (lf 119309428007049) (lf 819734305340571664) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953542185) (lf 927836089560449068) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 846777894411108364) (lf 1810643) (lf 1810643)) (lf 3539279)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 15944730714125) (lf 837753097467166744) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834533905444192282) (lf 954862082686713908) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241755165) (lf 855771899660582926) (lf 6241755165) (lf 6241755165))) (node (node (lf 84122371432583) (lf 107212584779800) (lf 84122371432583) (lf 84122371432583)) (node (lf 1384489) (lf 900806791724777500) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 116556554731584) (lf 117111747322053) (lf 117111747322053)) (node (lf 13429788191944845590572) (lf 90170691747876) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 43432789811215) (lf 107213927448620) (lf 43432789811215) (lf 43432789811215)) (node (lf 1360121175145234446) (lf 116556554731548) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 59928551661581) (lf 116011094589482) (lf 59928551661581) (lf 59928551661581)) (node (lf 1711436586065690716) (lf 828752498369429540) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 117108257235077) (lf 6715299469142098378768) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 7822257249148155150376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 680007) (lf 828737103596027912) (lf 680007) (lf 680007)) (node (lf 3162411) (lf 107764756840516) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 105014032031887) (lf 6346436649659320827928) (lf 105014032031887) (lf 105014032031887)) (node (lf 7010609527555859234970) (lf 837769592691966006) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 747675610851360782) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 10939269148) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11342766217) (lf 810742494416699420) (lf 11342766217) (lf 11342766217)) (node (lf 5302181895) (lf 116007604420616) (lf 5302181895) (lf 5302181895)) (node (lf 7852679221) (lf 855777398426681386) (lf 7852679221) (lf 7852679221))) (node (node (lf 1187857) (lf 100062001127478) (lf 1187857) (lf 1187857)) (node (lf 92484965266054652776169490) (lf 7600869293167915466782) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929465414) (lf 950367285863284792) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 3326211) (lf 828753598149492774) (lf 3326211) (lf 3326211))) (node (node (lf 3691175943) (lf 79173158928400) (lf 3691175943) (lf 3691175943)) (node (lf 101717107957911) (lf 92367299018792) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023575) (lf 6051171644292049518604) (lf 2023575) (lf 2023575)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 7822230218754297856024) (lf 1351843) (lf 1351843)) (node (lf 35738356244511) (lf 954863184882860086) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047258149) (lf 882783599270068238) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 878300893987373086) (lf 13624500363) (lf 13624500363)) (node (lf 129205167022219) (lf 837769590141796380) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729259970569) (lf 116011094360078) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023543) (lf 1098979474886524984) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 109964249595968) (lf 9731940489) (lf 9731940489)) (node (lf 31339638579237) (lf 918821190502973470) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 6789032397843495747592) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178773) (lf 103365502173226) (lf 3178773) (lf 3178773))) (node (node (lf 10330573028832560988168) (lf 774698309066784784) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653868811560468630) (lf 837764095133827116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 6567779557548658819084) (lf 761939) (lf 761939)) (lf 3375433))) (node (node (node (lf 13356032135) (lf 878301992559493136) (lf 13356032135) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 918817891968090136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 21475369022) (lf 954865382027067450) (lf 21475369022) (lf 21475369022)) (node (lf 135255433986214) (lf 846774596413046804) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 81000834017453136398098442) (lf 92363272028195) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460059301) (lf 112155286831132) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 12617777247) (lf 1663051) (lf 1663051)) (node (lf 13872483031964266987576) (lf 134151156957288) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 46732801122323) (lf 13087244352) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996995733) (lf 774711501327269928) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762089264516544363790356) (lf 87970057912328) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3408159) (lf 103366441893944) (lf 3408159) (lf 3408159))) (node (node (lf 7969822186296669536392) (lf 837748703850086416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825639449) (lf 6863008549512073887796) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 828739304498331660) (lf 1728715) (lf 1728715)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 1138823) (lf 1138823)) (node (lf 1279072873654468620) (lf 927825091356753944) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 11585104749883086422042) (lf 7822320306140008218676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 794719) (lf 87970460581902) (lf 794719) (lf 794719))) (node (node (lf 110511187370119) (lf 89620801110044) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174537) (lf 86867861291036) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 954873080487510088) (lf 117111478853765) (lf 117111478853765)) (node (lf 1648378493627318350) (lf 765703206855852070) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 5301854223) (lf 927848737702264884) (lf 5301854223) (lf 5301854223)) (node (lf 11611218065) (lf 6862945487022662680606) (lf 11611218065) (lf 11611218065)) (node (lf 100344827939107644646129676) (lf 116009886089258) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056383) (lf 103365099716644) (lf 2056383) (lf 2056383))) (node (node (lf 954846693886673028) (lf 684626314640162832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857885867424645268) (lf 918826688061112360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 581655) (lf 882808890184990728) (lf 581655) (lf 581655)) (node (lf 3309875) (lf 12617367632) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 855771900802154638) (lf 7379454317788934766616) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9224218816401005428890) (lf 927841584031465526) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1990887) (lf 765690009360875534) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 113262784528412) (lf 1006739467) (lf 1006739467)) (node (lf 12416524425) (lf 900814488306286620) (lf 12416524425) (lf 12416524425)) (node (lf 15503794375) (lf 950357387305697292) (lf 15503794375) (lf 15503794375)) (node (lf 7852564565) (lf 93469226663978) (lf 7852564565) (lf 7852564565))) (node (node (lf 44531361882121) (lf 102265520652346) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619602099) (lf 6863008537417445982238) (lf 102816619602099) (lf 102816619602099)) (node (lf 113813078204559) (lf 116011631607876) (lf 113813078204559) (lf 113813078204559)) (node (lf 3178761) (lf 103365233967142) (lf 3178761) (lf 3178761))) (node (node (lf 12282175639) (lf 711647912404434960) (lf 12282175639) (lf 12282175639)) (node (lf 135802505339063) (lf 810742497369554988) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385289) (lf 738678309214519308) (lf 5973385289) (lf 5973385289)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 819738699360550936) (lf 1351717) (lf 1351717)) (node (lf 4228341815) (lf 927843783054721082) (lf 4228341815) (lf 4228341815)) (node (lf 7852564549) (lf 78072708431886) (lf 7852564549) (lf 7852564549))) (node (node (lf 42332338626571) (lf 89620801388574) (lf 42332338626571) (lf 42332338626571)) (node (lf 8633913990596238000266) (lf 927841584031383580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 950352989795991572) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986896951) (lf 12617777256) (lf 7986896951) (lf 7986896951))) (node (node (lf 1204243) (lf 112163272884288) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 86869740617758) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396576851988690042896) (lf 6051171642093026263048) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3375385) (lf 1098981674580869162) (lf 3375385) (lf 3375385))) (node (node (lf 101715094462601) (lf 810727106085814288) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813337) (lf 927836086473326636) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 6789149493632830849036) (lf 778267) (lf 778267)) (lf 3162443))) (node (node (node (lf 22541666164743) (lf 79169334018064) (lf 22541666164743) (lf 22541666164743)) (node (lf 3691323431) (lf 83571205734424) (lf 3691323431) (lf 3691323431)) (node (lf 565315) (lf 927851479636181056) (lf 565315) (lf 565315)) (node (lf 7047258153) (lf 828743702544842772) (lf 7047258153) (lf 7047258153))) (node (node (lf 112711552835723) (lf 92365419733032) (lf 112711552835723) (lf 112711552835723)) (node (lf 12684992653) (lf 8322023452) (lf 12684992653) (lf 12684992653)) (node (lf 99740291179273090748661770) (lf 134154579869812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389615731) (lf 6789149506826970382372) (lf 8389615731) (lf 8389615731))) (node (node (lf 46732801155093) (lf 112163273048140) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 7527082322370501181480) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206597) (lf 846766899026231304) (lf 134705007206597) (lf 134705007206597)) (node (lf 3522847) (lf 855785091518414904) (lf 3522847) (lf 3522847))) (node (node (lf 2080612379) (lf 954842291477413904) (lf 2080612379) (lf 2080612379)) (node (lf 3825541145) (lf 7822239241346715402292) (lf 3825541145) (lf 3825541145)) (node (lf 1663131) (lf 103363489103884) (lf 1663131) (lf 1663131)) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 10551960965571011592206) (lf 6198817661073102192664) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001528627387) (lf 918833288352202804) (lf 138001528627387) (lf 138001528627387)) (node (lf 12986944728738600517712) (lf 6789140487533087719438) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325701) (lf 107213926793244) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 819747494782369820) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377182341) (lf 112158508318796) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443662515) (lf 91270203179046) (lf 16443662515) (lf 16443662515))) (node (node (lf 113809185431687) (lf 107214598045750) (lf 113809185431687) (lf 113809185431687)) (node (lf 11544101008) (lf 6715389548831227346974) (lf 11544101008) (lf 11544101008)) (node (lf 990904631520952460) (lf 116011094655026) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3187075) (lf 855774096402137124) (lf 3187075) (lf 3187075))) (node (node (lf 954862087250813060) (lf 819734300642738192) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638441930791) (lf 92367298756648) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777863) (lf 103363220717576) (lf 1777863) (lf 1777863)) (node (lf 3408183) (lf 12617367660) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 10805821592) (lf 6862963498122637312024) (lf 10805821592) (lf 10805821592)) (node (lf 103916332548268) (lf 7527172402059630149686) (lf 103916332548268) (lf 103916332548268)) (node (lf 1925283) (lf 855787292823371790) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 116561319460892) (lf 9597722763) (lf 9597722763)) (node (lf 3020251147) (lf 94564442800156) (lf 3020251147) (lf 3020251147)) (node (lf 15503777927) (lf 950367282910494732) (lf 15503777927) (lf 15503777927)) (node (lf 134706483601589) (lf 97867273142322) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1225023080250851336) (lf 918841538850160698) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 133603213615283) (lf 7822239229252087496734) (lf 133603213615283) (lf 133603213615283)) (node (lf 13893157006) (lf 14161510508) (lf 13893157006) (lf 13893157006)) (node (lf 3195149) (lf 846777896424374314) (lf 3195149) (lf 3195149))) (node (node (lf 12282224791) (lf 7379454313390888255504) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 7379517379178834346028) (lf 105015642841239) (lf 105015642841239)) (node (lf 794713) (lf 103364831576076) (lf 794713) (lf 794713)) (lf 3547567))) (node (node (node (lf 79187223900077411688054791) (lf 3441021) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 88255274378863047984037892) (lf 819738701508034584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309471) (lf 7822320309438543102010) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443547813) (lf 828750302298963988) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 927848736225869854) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 102258876825628) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 116008409694228) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023607) (lf 1098982773421408318) (lf 2023607) (lf 2023607))) (node (node (lf 10403094675) (lf 116559171977280) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864341) (lf 954849988864278558) (lf 64325255864341) (lf 64325255864341)) (node (lf 679955) (lf 666607517010395144) (lf 679955) (lf 679955)) (node (lf 3522841) (lf 855787295239290930) (lf 3522841) (lf 3522841))) (node (node (lf 119307280490633) (lf 7527091316375616405520) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543159) (lf 7822320301741961707564) (lf 4362543159) (lf 4362543159)) (node (lf 1007691) (lf 846770197829599244) (lf 1007691) (lf 1007691)) (lf 3359055))) (node (node (node (lf 40134926016521) (lf 107212048171024) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120682653817520134) (lf 954846692208443416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 927853678659469376) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 1098959680724369428) (lf 7315742795) (lf 7315742795))) (node (node (lf 774698310208405636) (lf 94568939257900) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2886000655) (lf 109957605818396) (lf 2886000655) (lf 2886000655)) (node (lf 15772278987) (lf 90165524168740) (lf 15772278987) (lf 15772278987)) (node (lf 2056435) (lf 6567806592340562624548) (lf 2056435) (lf 2056435))) (node (node (lf 83417800140907063963435012) (lf 116554675683363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 6863008542915004121128) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 846767998537875464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260709) (lf 1098979471933669432) (lf 3260709) (lf 3260709))) (node (node (lf 2080595987) (lf 918813495263854608) (lf 2080595987) (lf 2080595987)) (node (lf 101716973658265) (lf 7527109350565335220276) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321749) (lf 855760902262603788) (lf 6510321749) (lf 6510321749)) (lf 3359067))))) (node (node (node (node (node (lf 155659) (lf 3440993) (lf 155659) (lf 155659)) (node (lf 12550660251) (lf 756688302966538264) (lf 12550660251) (lf 12550660251)) (node (lf 101716906541208) (lf 900818886352961588) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389369941) (lf 765699907113009166) (lf 8389369941) (lf 8389369941))) (node (node (lf 79791760605869319544422404) (lf 83567178965016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035920284480454790) (lf 819741997224149020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 113256140750912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478797) (lf 855774099891798052) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891648401540) (lf 94564442988588) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600039) (lf 113256140750876) (lf 7449600039) (lf 7449600039)) (node (lf 59928820162629) (lf 116009617686566) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727732084845) (lf 801730900873592868) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 117108257235091) (lf 13087244384) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 819747497601056808) (lf 134702859460757) (lf 134702859460757)) (node (lf 729159) (lf 765686708812726280) (lf 729159) (lf 729159)) (node (lf 3309863) (lf 104466222006334) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 88521357582479) (lf 711652308303462424) (lf 88521357582479) (lf 88521357582479)) (node (lf 138001528610987) (lf 837769590544482358) (lf 138001528610987) (lf 138001528610987)) (node (lf 106994141370981130044981282) (lf 846767998940528654) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261243017) (lf 102265520603164) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 954855485616750620) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 950357387037261832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007157) (lf 801734202898137130) (lf 2007157) (lf 2007157))) (node (node (lf 927820697673220230) (lf 954870335600754742) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 32439284424723) (lf 6715425577628246376478) (lf 32439284424723) (lf 32439284424723)) (node (lf 1695823) (lf 116011094704184) (lf 1695823) (lf 1695823)) (node (lf 3285391) (lf 7010591501604692099110) (lf 3285391) (lf 3285391))) (node (node (lf 2080563219) (lf 927820693310242832) (lf 2080563219) (lf 2080563219)) (node (lf 93696104730989123407757334) (lf 918826689403387944) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728663) (lf 74774173319176) (lf 1728663) (lf 1728663)) (lf 3440955))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 6862999526919656341528) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 7822347328837284118582) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1098981672701820942) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 10939760668) (lf 11476787339) (lf 11476787339)) (node (lf 102815948431499) (lf 954862082686615580) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259986953) (lf 950349690858405902) (lf 57729259986953) (lf 57729259986953)) (node (lf 1103514964915290292) (lf 101165807829048) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9731956873) (lf 107214866743354) (lf 9731956873) (lf 9731956873)) (node (lf 8929061900174174208146) (lf 837756398552432670) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412361) (lf 14160855144) (lf 53331750412361) (lf 53331750412361)) (node (lf 3457297) (lf 828755797172748330) (lf 3457297) (lf 3457297))) (node (node (lf 10330428896601853558792) (lf 6715389541134645952528) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651925142) (lf 819749698503360556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 87970326347788) (lf 14564368585) (lf 14564368585)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 89619861569552) (lf 11208351879) (lf 11208351879)) (node (lf 125906229436549) (lf 837753100017549336) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028280) (lf 7822347331036307374138) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449927719) (lf 846766899831537684) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 107212987695134) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234469) (lf 102261024309276) (lf 11611234469) (lf 11611234469)) (node (lf 972888033719779464) (lf 116010826072120) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1693418338862825560) (lf 134151156957264) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 46730922074131) (lf 8322023459) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716973740181) (lf 6862963506918730334248) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 103364831543304) (lf 1744981) (lf 1744981)) (node (lf 3490077) (lf 1098976173398786098) (lf 3490077) (lf 3490077))) (node (node (lf 6789122479188201341064) (lf 837748699823554576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953542169) (lf 954857685445673004) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 7010591487311040937996) (lf 1810635) (lf 1810635)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 1279038238836817932) (lf 83567178907672) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532957909034) (lf 98962489475124) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8389369885) (lf 87970460336142) (lf 8389369885) (lf 8389369885))) (node (node (lf 92918464454791) (lf 927848735823216664) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833174565) (lf 918821190502694940) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 8322285632) (lf 125907840344261) (lf 125907840344261)) (node (lf 13429720636300764741676) (lf 90170691780644) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5301739535) (lf 878304193998700596) (lf 5301739535) (lf 5301739535)) (node (lf 1360147564766511142) (lf 8322285596) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 100344827939109294114947140) (lf 950363986388828202) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 14020088513050675347548) (lf 828752498637864996) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 117110136316053) (lf 6862873421732043227152) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 837761896110571560) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 679959) (lf 828737105206640648) (lf 679959) (lf 679959)) (node (lf 3457325) (lf 107764756873284) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 720663361889681550) (lf 6641584554839210524696) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9224227824150620029098) (lf 837769594571014198) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 6789167509130851991566) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793297612932) (lf 13086752796) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 819749693805658140) (lf 101716168335497) (lf 101716168335497)) (node (lf 6912794631) (lf 950340894631034892) (lf 6912794631) (lf 6912794631)) (node (lf 8389566565) (lf 882798996190953514) (lf 8389566565) (lf 8389566565))) (node (node (lf 9346855575561) (lf 107214598307894) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319406406334308386) (lf 7822230222052832739358) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100948774286038799349235726) (lf 101160640446520) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 3350935) (lf 855787294433984550) (lf 3350935) (lf 3350935))) (node (node (lf 10268893331) (lf 6715326490739862650896) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669491) (lf 6715425585324827770924) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108004269683425430) (lf 846754804666581004) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 810731502253277208) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 100063880413238) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 78072708202510) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 819744752982736926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837764100167843978) (lf 100059853537308) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729796874249) (lf 116008007073806) (lf 57729796874249) (lf 57729796874249)) (node (lf 974963) (lf 104466222415934) (lf 974963) (lf 974963))) (node (node (lf 10805715085) (lf 112155286831139) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579221) (lf 927828389891932190) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 846753704886501384) (lf 44535388905489) (lf 44535388905489)) (node (lf 3277077) (lf 103365502369834) (lf 3277077) (lf 3277077))) (node (node (lf 10330573028832560971784) (lf 6715425569931664982032) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1515577) (lf 837764097012875308) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 6789140486433576091660) (lf 761931) (lf 761931)) (lf 3408201))) (node (node (node (lf 7305658333200028598407) (lf 878304191582781456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 927825091357048856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028280) (lf 954865383906115642) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274569) (lf 801722104780570644) (lf 7047274569) (lf 7047274569))) (node (node (lf 81000834017453136398098436) (lf 92369916002344) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 95119232770189) (lf 113254932676636) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 104464342736958) (lf 5302231115) (lf 5302231115)) (node (lf 1693418338057388088) (lf 10738319468) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 15944596496389) (lf 109964249792584) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702859460787) (lf 774711503206318120) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632852) (lf 1098966279136378888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3440927) (lf 103366441926712) (lf 3440927) (lf 3440927))) (node (node (lf 7969822190145161576584) (lf 900799095143661584) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953443865) (lf 819754092523339828) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 828739304632549388) (lf 2056403) (lf 2056403)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 1204359) (lf 1204359)) (node (lf 10478164980977407000588) (lf 954846689523630104) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124557991190806554) (lf 900818887963639860) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778319) (lf 1098966279539032078) (lf 778319) (lf 778319))) (node (node (lf 110512261111943) (lf 107212987154460) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999399) (lf 86869740339228) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907571875973) (lf 109959485063240) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852679219) (lf 828753601639153702) (lf 7852679219) (lf 7852679219))) (node (node (lf 87420906365067) (lf 107214464090164) (lf 87420906365067) (lf 87420906365067)) (node (lf 1417385) (lf 756691603112132638) (lf 1417385) (lf 1417385)) (node (lf 112713566560397) (lf 116009886122026) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023615) (lf 103365099749412) (lf 2023615) (lf 2023615))) (node (node (lf 954862087250813074) (lf 711647907975233552) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499191) (lf 927833887450071080) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 103363220471816) (lf 974871) (lf 974871)) (node (lf 3326259) (lf 134153036005456) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 855771350710796430) (lf 7822176175558769311768) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227823600260169882) (lf 954863182198341686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 846774596010393614) (lf 1892515) (lf 1892515))) (node (node (lf 2885787659) (lf 116553869975580) (lf 2885787659) (lf 2885787659)) (node (lf 828755251310133384) (lf 918828887084204060) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512007) (lf 950360685840629772) (lf 13490512007) (lf 13490512007)) (node (lf 7852433461) (lf 1098971778305130538) (lf 7852433461) (lf 7852433461))) (node (node (lf 1224988445433233416) (lf 102259078201402) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617462112403) (lf 819741997895434270) (lf 100617462112403) (lf 100617462112403)) (node (lf 13893189830) (lf 12617146448) (lf 13893189830) (lf 13893189830)) (node (lf 3211529) (lf 103365233983526) (lf 3211529) (lf 3211529))) (node (node (lf 10671546515) (lf 6715371526736136437776) (lf 10671546515) (lf 10671546515)) (node (lf 101717107859607) (lf 810742499248603180) (lf 101717107859607) (lf 101717107859607)) (node (lf 729173) (lf 747685508469276684) (lf 729173) (lf 729173)) (lf 3473729))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 29140078370853) (lf 7379517368183718068248) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576148511) (lf 954865381221597242) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852564517) (lf 738678309751390228) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888523) (lf 107212987432990) (lf 24740957888523) (lf 24740957888523)) (node (lf 1053944578863022218) (lf 954863182198259740) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527523827993837576) (lf 950360686377500692) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2023667) (lf 12617777260) (lf 2023667) (lf 2023667))) (node (node (lf 1543675923) (lf 113260637044800) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412501) (lf 900806793335734302) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 846754804398145544) (lf 696403) (lf 696403)) (node (lf 3408153) (lf 855777394937020458) (lf 3408153) (lf 3408153))) (node (node (lf 88520954912905) (lf 6863008529720864587792) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825655861) (lf 954857684640202796) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 846767998806310924) (lf 680011) (lf 680011)) (lf 3391821))) (node (node (node (lf 40133852209159) (lf 107212047908880) (lf 40133852209159) (lf 40133852209159)) (node (lf 30239321546759) (lf 7527172385566955733016) (lf 30239321546759) (lf 30239321546759)) (node (lf 581699) (lf 954873077803057216) (lf 581699) (lf 581699)) (node (lf 7047028777) (lf 855787293226024980) (lf 7047028777) (lf 7047028777))) (node (node (lf 112709673787525) (lf 107213658783784) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460010125) (lf 918844280247222300) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 747687703667327012) (lf 13893214411) (lf 13893214411)) (node (lf 8389615723) (lf 846768000416923684) (lf 8389615723) (lf 8389615723))) (node (node (lf 29139004465157) (lf 954876383787122766) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447589) (lf 7822230227550390878248) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 738665111048454152) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178789) (lf 855785091652632632) (lf 3178789) (lf 3178789))) (node (node (lf 1946378259) (lf 79171280175120) (lf 1946378259) (lf 1946378259)) (node (lf 101717107974313) (lf 819754094670823476) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056347) (lf 103363489136652) (lf 2056347) (lf 2056347)) (lf 3408215)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399830) (lf 6346391613663047041048) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103916399648939) (lf 927840487606960180) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585320401457348696) (lf 846766899428884494) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187370117) (lf 98966985670684) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 837761893560287260) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 113258019946574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846348531) (lf 91270203375654) (lf 16846348531) (lf 16846348531))) (node (node (lf 113810124972175) (lf 900827140072210486) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 6862963501421172195358) (lf 1466419) (lf 1466419)) (node (lf 112713499443340) (lf 950367285460631602) (lf 112713499443340) (lf 112713499443340)) (node (lf 3195139) (lf 90166933454884) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 837748699420655632) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 7527172394363048755240) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023641) (lf 855758701360300040) (lf 2023641) (lf 2023641)) (node (lf 3424567) (lf 134153036005484) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3277173) (lf 10000343173) (lf 10000343173)) (node (lf 10805821584) (lf 774702703086764056) (lf 10805821584) (lf 10805821584)) (node (lf 12685099188) (lf 7822320307239519846454) (lf 12685099188) (lf 12685099188)) (node (lf 1990851) (lf 103363623125006) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 6442737692) (lf 10403029131) (lf 10403029131)) (node (lf 7181017131) (lf 94566321848348) (lf 7181017131) (lf 7181017131)) (node (lf 8486430125394151096454) (lf 116007872626700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705544077493) (lf 97867273175090) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1225023080250834952) (lf 927848738104918074) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 102816619585683) (lf 819742000042917918) (lf 102816619585683) (lf 102816619585683)) (node (lf 113813011087502) (lf 134154580099188) (lf 113813011087502) (lf 113813011087502)) (node (lf 3244301) (lf 7010591503803715354666) (lf 3244301) (lf 3244301))) (node (node (lf 12282159239) (lf 7527028265980833103888) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 7527091331768779194412) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288921) (lf 855771899526365196) (lf 6510288921) (lf 6510288921)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 819738703387082776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325111) (lf 900822186498523194) (lf 12819325111) (lf 12819325111)) (node (lf 15369543845) (lf 103364831641620) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 954870333990141982) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964941) (lf 900822184887795740) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 116008409726996) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781943) (lf 107762877792324) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 116553870237760) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 954849990743326750) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745107) (lf 738678308946083848) (lf 1745107) (lf 1745107)) (node (lf 3375389) (lf 103366039044146) (lf 3375389) (lf 3375389))) (node (node (lf 101715631349897) (lf 7600878292670588829712) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339772715033) (lf 900814491796176940) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 7010528436916257636364) (lf 614427) (lf 614427)) (lf 3408207))) (node (node (node (lf 40134926082057) (lf 107212584484888) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707719) (lf 83571205996568) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 954875276826345536) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 747687708834709540) (lf 7315742763) (lf 7315742763))) (node (node (lf 918813498284261508) (lf 94562496806956) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449436199) (lf 109959484866588) (lf 7449436199) (lf 7449436199)) (node (lf 13893197963) (lf 950352991003951142) (lf 13893197963) (lf 13893197963)) (node (lf 2056427) (lf 6789167521225479897124) (lf 2056427) (lf 2056427))) (node (node (lf 83418980840614172431630340) (lf 116554675683395) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 819747495453573160) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 747672310303211528) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3309861) (lf 882809993186279486) (lf 3309861) (lf 3309861))) (node (node (lf 2080595979) (lf 954842292282884112) (lf 2080595979) (lf 2080595979)) (node (lf 833265998702641304) (lf 7600896326860307644468) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321741) (lf 76972793921548) (lf 6510321741) (lf 6510321741)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p35980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42361908f5ca117218c40150898ed6087a843c205022e08ba832c5b90aae4192842cfad210711ac840c80b20ff20343dc507d866a0f1a834c17b20d141ee22e81bd1f7141e62df861ea0ef1be430c81ab0642115c20887a510b61db410f50759fa61c2a839c85b10b141c630c844d0402087a837c85d0fde15ba836c8051f591f3e3f6885b0f9d41ae3858fd31f591fbe42587eea0d31824833c5570b6615bc7ec8faca0cb15bc0e587ed10b61d5a831c56f0fde212c3b18212a0c31c2c30f8fd39fa6216282fc1b503d541762f0870aa0b71a9c3855059901a1dca82bc447043d41567ea8212a0a7216c3b0504f8dd64126405880d109d40de2288fbb206b11ac811c76b10c61ec280dc1b50dba0f1a802c2131b4f1dac431875e9b4b06c47dc425d807609726c6c611091a15fa6c3c3f30b8a07323c1c0850f06214c39a4d7f8cd619a42d74d51849e19ac8114815849e10041dc85af0cd6412231ec63d0c66018c143478d909e1d6e406875a8a4b050c07e4107902a041c6c69054820f099c6bb8d7f1aa200cc0838815048a401420484210a4a361c12c80b70eee214c3c682c50cfe36926cfc0cb0bf135fe1299053102a367c81a8d871b4e406c05e8d5905fa35fc1dd9028a037094c8298d9f206a361c82790530286406c00580fca03720540a1901a9b3f20546c6c4191b2d041e81b8d8d04ce35dc14e8da28207040c0068106902b20546c38d9f0606369a40ac815200b40146cb5055a06e36341338d7706b20d6c6ae904d1b51414e6cb82e91b0e0bd46a880b705b2099c6bb82451b4a19fc0198653206e36346d1829d04ba1ddc429878d058a1024802c43f1b2e40dc6c690051b450ef60d883bd08c94136129904ca0a3196c361504f860a3562802c36f200941360af83751ff5412e1148464a09301b41435047818e0b4a81bd0371b2d40ee026819aa07311d4286848aa06f40ec1d58d7f0752367c81b841f207140ee81b82531b2e107c20c903aa037406c09250458bf2030c28b8104a077361c81d8d9ea087094c1b4869d068940ee18082fb207635640338d7e8f8f20043e3452584ce35dc16d8524a083402c3bb503f896a13a281ec2931afd40ee17d8d7f05560a0a81bd037087e365a81cc2fb1b0d40de1b18d96a06b030416750338a3217e2818c2eb05a940be25b8024a05b11d42b48488a057094c31986390516005c1a4502984a6005400e828b0c6a0d22813c5c70b5d4096026857b0335408e03682889043210c410502184160824012473d90aa1cf238dc71b0011407e03382d30c660a2a80ec20908611c7e38f8008a03708a46b450198d0217e280bc8431055195623a86550ad2122a3c9c24d00960e0c138475d90a61e4a398c7310eb940562f9852090831aec0c0883f8e562102253c47b094d1c9e41b883e8e3b056434b824b0f7e1f1438e87270f261d3c19883e302fd0bde126804705ee09a2809c067050d20be1418285002a18cc16b472f8e5e20ba805c8530f05401e126804f0cbe09ba5d9c6270e5e206a292c8151b0d110e126865d0d3a09c4007834484cf093480384431b1a14946ae8bb306960d3c1ae82671b12365c6d482a50cba35fc138800f1ff610648054bb3a00e110c6c68bb3054a099c6d18d97070a4012804c2a5049a368413686290c5640226d0c00b001a0a1c31982d284cf401c7fc8da1049a09ac1338268865b05641964bb39afe2ecc805cd9f060e369a5d9d00b1b52365c6d2865d200e09341c28271001a011c0278d511b42147c2868bb305be361c20d82ce9fe309341b58ff0a02311ec027865f0945403e23d804f0cbe12923a8c17f0e571cac3a8500ba00e110c805500d8c22146a805cd8d0dc6368a804c287002a0b4a292c5250706365a292c04b200e110c6c6824d04e219748028da28a3f14942f3851ea00f0bc46cb50058dc636a2801c4fb0a414006416874190021d027ffc73f10861f0a7fec8270d1d3fee34e834688870ac41268ff91b423ff41338ffb04d5099e0258d5d008e3544013800d08ea093431586450cba099c6d28da90a1a15a424587bf0e3a1e341698d87049219fc05b82df058a10242218d969ffb0ac412682691ff70ddc6cb4ff9849a013c32f826c9fef20ac3bdc8430ef53fd634180cd05a9205620f8d968e471c8c40a86269fe71a3c3c68853104d3fc620c83410686003c31682709fdf1d0c095c8630ed504a6094801502553fb61b986c69fd70fc41ee83f314613fa61f083f514a93f9e2378fe59092212c3da47d390721f4a7f1c0c105d603f265dccbb0b5d3f8634082d28d3f16bc2fc869f0dfe190a381c7050e06190a7efcfbf046e13ae102802489cb13ac2ce84e49fbb172c0f64fdb8b9607ba7ecc8051faf216c3f64fd58ec23f4e42d88049fa313bc2884fcf85623a227e6c2b11b693f2e2d787130bf13f261fe818f03d93f1e27b85389f8b12cc29e4fc389ee146a7e0c7010d460d1a3f3c76b10c61d520f8c1fb0821079e0f885a103cd10be3e088550fcd10b621785f708593efe0db8203046d3ef61f4846a9f7718640fa8fb09f73081c1184fb786420e8a7dac0a709cd3ece2e283e30dd53ec62288faa9f5f0ff40f64fad8c2a16cc2fe861e9f5706ac10f4fa98bfe15442884fa78b7e186a061c0bf018617e27d2c63d0c56012c1384fa382be0d127d0c24504b9) (ReplayFast.packedGroup 6 0x27245e891d5239943ae88090eaa2cb45145dd50eb97b616f430786150c3e201442d87d70ec2200c431876b23862f5c2af91cf22ca1a9c3598bb1031e4514856858317762f4c24091d521d627228eac23923a72c848e8c1f51f5545965ed85bd0c1e185430f880b101a213c40188630ed6470c5eb855f0dd61bc42cb86d322ca19dc5dd8bd1228a12cc5d88bd522862d9459085e1022a08728e7cbdb0b7a183c30a861f1016203442791c317ae472437586ef0d4e1acc33b8bb117a2063c856916d239b028c0f491cb8b5613a28e4c7010d9a1b4c8e3cbbb238b117c38c51bb8b7a46ea8e1c5bd0c2a183c358861f100a202c42d880d0fda213c8b18bb1237e2f248a28bbb23830f8436986eaa37f1be4830478d8b8a0fd403f8677039a1e3437751bd8cb61b028ddc6eb108e46e642d88590e1546de42386e6a36b0fe40c7910ea36718640d0821ea36318240b9909ea307151c8c151af889611b28d6c163215546ae0b181eaa353162c8c447d190961f428d3d0bf038d46963ac884b0f6a11aa8d1c80f213e1da63de8768a2bf1b4c8af5187a30e07328d0c1b10472028c0f4519f87b243928ced0490ddd45b68b689c8a33715942d75199840613aa857c4b3215d465e1f091958da61bba8c9c67700fa120c26d47cd8fba1f328c8c0f7004915b62ab856ca31f037c5e9518d8d6e41928c5c60902e641928c4c61908de1ec43da886310961dac424821f230f165c3775185a0a61eca3cfc76f10961e7c89b5183895613628c0c7dd0e85458e3049162a0c71824831517f82f6418a8bec17b042545ee1ab82128e5300244008728a28b117c8a251798c0607d43bac6190ee945de0d081caa0af186482b5175841613ec2fc50578d9a165c82b83c6a2e7114c89a517180f207328b7c55702c615ba8b6cbd30206037c2a88dc2a2d7152c2a88bd521b62f4a8b4c80510b61d8410a5167a1fe07a2880c3cf07d60f845d891011775459636686d30b5e06d45dd4fab8c323eaa8b1c55702f61adc2b75161896614da3f8c80d0fe11d263de87488fbb218c3ee41cf807a03f20e3c1cf0b16071a8afc1a522bb09d487283a722b71e6c3d851598bc217441095157a17a1ed2404c54b0c06185427791510e861d1c43188390fba202429785870c3945562c58589074d454e2ab85b702f61adc304856e8afb157c2be515181be151409d514f8abe36328a6c6770b8201f4255854909b1452e3dd8470a293185486a9147a1023ef28a2c335225544d630a9134a2871b7485851418f36200a871c5b921c544fe1f8913d8c2a435489dc80b101a1ee4238513987e211ba89bc275074d44d684190d4a26706941d28299039944c60b98212a25f0684896c4532177186485d512b87f2406a867c55f219d44a637583c5878a2162811c44d034211ac8119070a14f186408590a708d9449e7de9113224b41cc3d950cb8c1e05c48659123a136072a890c3ed02e21acc88cc5c5223144762e2860f0aae05cc358856f220f43d43754b6f831e44725b6c55702e6441a5b5c191031200925b4c1bd16cf081c11b4b658d6641825b1c1fb21952c4627b85f8945b2d9436e8a2d08822a6622f911a945b2c445b38b6516da2da430a8a990c064354402880b10b620343b088590f72427c0b18b6f2226423c3588b630d4e2dac88e8a2d223f0fcc881511d8abe0fe42e483951ff2160a588cb650dba2c4488dc7010e31413e2de8fad0d6e413a588cb6508be2d9c2318b110402111c5b68b690c2a2a64301909308d944660e5878d0dd5445e0bd86090d6e418a1e2c85b108d0f0e1e185ad078944563b3880d10bd444e37c91118d661c2a866d0cd0dcd443e0da910d8b9207aa885c5e90bd610c2884c557220f1ac42b751058c1e17143589090a207112c2355101866a117c80d50ff82c6084a87ec5c9215943ee06f8214a0fb117c83e50f988a611aa87bc0a31fb543d67eb8846811b02640468024a0c318542de860120c143ce1d184110f3a1e9642d87a48f37218c3cd50f1908e1baa3fac8630fea1662877c6d70db6190a854c451206a42a23ddc7bd0f751f8e41c87e2a1db05cc3589064a1d7037c7d490e98bbe08525b2cb6d16ca2da41ee8a9921cf185486a880b101a1ee4872c44f08d5438e0b981caa1c307d486fc6190b7a180c30f880310c61dac7d5c45b1f55437635986eaa1b712cc86cc4f70a6d3ede36983d71f6d435e1ee9036a1ab16f4301861ea1a7112423550d188c23ee2867c18f0b0143362c984d8a19705c410950c98b76154c30e50c78c0641e2849c7b10f72218c406876b1016424c10f4775a0f20684407821f0f7a1dd2862cec11db60d6c74250c390961e7a860c6030b7e41e40e590bf900e42f64258758a17740d410f50b990b6216438650b78f621ee4431880d0ed6202c10f85d30c3d422630a82010c3a200c43181a108b24222845d08b0ed542d637f86fd0c8542ce0228193003a041283fc5630dfa1a923b9c77320fe11b2858c70108c21c62857c11f0a7142b62af86110b0142ae2af85808afb12342be50a9835641c2853c7b920b20882852c0d10429428e2af857ca1432034405509f83f6084a84ec2132137414c3ab509983ea0684802821ea12f1f9c0e540b3834241c2058c0b1001602ca84ac6190216088a849c58b0c3d42460b990638aae418a847c6f90e15)) (q (ReplayFast.packedGroup 6 0x1b2e08481528d8b1b2c31686c4a0cb16e435886070ade41947eb859721e1471e277852ea38b177c29751c3821208728ddc64d1f4146862fe86b10c3a3f642b7517f836e0582899c447046d435639487d4a193131c3fa50c78c1e423a860c409088142de0fa860f20a9426618d906aa1271c6c3a650918d623eca844c04f0cbe09c2296c4ef0a5941be3019186a0d7039455950678966138281cc03f008615fa818c1bf203f01942d74fe98d4e058c2c14fc9837200926d0c3df2265218e30b906e90171724405485b8c0246ea42ac60922fd214e300906a9097185486048498c2a42da421c619213120ee304909090731854849471d86a21c7241bc5cb239920c62da90c6905f16fc84448298bfa419a412c6152191097632c825c9033185486a481784a220ba409c251203d20461289030901b194481c480187e23fa2196c24b06591ffe1288da08f7b17247e442218c320882311c6150c450cc61258330865f092c197433384960cca162c2490589121e23a8486891311d4244448b88ea122a12dc24504b5098612282608a5f185c297456f8aae15ba2b5c5570ad515c62ab85708c43185431042258c32089210ec6190439088e30c82228a67185c299452d8c2e14b2298c6170a61097e122825e84b3091412c47ad8f7a1eb23b3c80d0ecd1c8642187208f9721543e5471f90aa1c7a3e0c8550f811de642a87788ffb215441447d990721f623c7c8390f1d1d1e41c87468f1720e43c5473390961cca3fdc84b10911e6642587988d33216c34c474b90b61d2a3ebc85b0fad178e43185e282b7218c0ad405d90c601723d1c8630f451e4643187908f5f1ebc41247c98f5e1f22258c80109611fa640087e88e73200439c474f906e1d3a3fbc8530fed13d642984f48e37214c38d47f990a620c234cc83b0d31189e40b86268fef204431347d59032189a3e5c8130c4d178e3fe85e28e971ffc2f145998ff61662399c7f90b311cb63fb859889eb1f5427a44b18f9612c20adc74b02b50176399805c80131cb400447258e4a0022390c7210011464e332827d848e09f28c6c1ab043f186410f51878b7e187630a861ca2c710841688639059e00741a3457d8b8e18442be5047836208c27d9c6d31f653ec630c8fb0a027172c8d04655807219527fdc251208d3f8612790129f83094c7fd444386e6110a6c4c2511fc135de1298fc084e30934138426f849a09ba24fc47b093d129623d84a48d4b158c35241618aca0582135c24d04d509b6126826c84d309341344289849e0a22145c24f05150b3e12882ce850f093c1434285849e0a12141c24f050516162af85848aff157c2bf45838abe160a250c47b0941128e23d84a2897f11f425f42d784a20b5a168c25105a10b5612882d485a70944169426784ce35da083c1071b110d1e12983468693094c1a4434584a60d121a0c25306810d0e12983429f47094c7d14b6988ba2da283fc6d720fd3fd61288ff4a0130b9c80450c78a9e464a83cc4b50b5d41be10e85df0a5d405e25984e89f4f16fc30a81cd217e3e9a734c03d015136360d283a699fb05d48c64b6f896616ba42cc35d06be3c2240dc7a50ed9202e0f581ef030e02323f6c4810a3d160635c85808f87405c3e147db8c1e427a3b0c6b923851d6642f880d0fb516062ab860f0b01186e3f8885e8b031c2c0bd906e81cb2f6c3078a2d0c3628fc072858117ae171c5ec8bd10e0f185483c880b100e2034425884f0eb2187a2c0cb6d0fda216c4028bd90313185486340e597b6186c51f8bd90c2a431c402885b0fda2db45eb855f145a202c406884f100e212c3ac861f17a221643b0880310c61ff43079163048608f40728441179207ec37c8213042a1c340b18d8d17a614142858d370bc50396516861b147e2f6c30a90c710162034427880710961d6430f8bd1100a216c3f68b6d17ae157c3eb880310c61ff42e283f511f623f447f890116de118410386710cea471437586a70d661aa45d881890b02160c2f384811ff242bc5ea91870c2a183c27785430a22143c07287070d0e189c40d87af0f02098467e8e69041a178a0c4c61502c606240c890c1033e08dc08bc117023600928e2c6cd2161458e5ed861b147e1854863880510b61fb45b68bd70abe28b4405880d109e201c42587590c3e2f4442c87611006218c3fe860f22c611045e481fb0df2084c10a8ce90e1a178c0b18505230f36345e9516397b6186c51f8615218e201442d87ed16da2f5c516880b101a213c403884b0eb20fd48c390c102c6157c5168a3f0c3e2f446c68bd30b8a0fd48e486eb0d4e458c2c05187833e06848688b20a2c71c045168a3f07ea179c8b08bd50a863b1c20286dd23892dbe3808615218e202c406884f0b8a0fd437791970d9a471a5b6c5c50c1e2db230fc5c507ea01fc33b91868c3728b45b7859d0b6217242e58bd917ae2f4433b8bdb0d62155c30a860f0c362f2430f88051016216c40687ed109e465c5dd9163228a2ec230dc6150c1e07ec37c870b10b2215c42d8863100a1ff430d85e30a8e13b429b8bd48ed7218c3b58faaa387183c8bf5101836243425b7cb6f17b143ae30a861e96df28b45ed91c317ae16f430a860f0c3e200c402880b10c6216c406876b0ec2216442790eb08822f240fd91bf2226084c10a86a71762058c5b790ad17762f4c8cb80df0cee) (q (ReplayFast.packedGroup 6 0x115e0d58456a55341643d04fb78d6646fa22bc4571f6d4a9e3009128a54b1bfc38c52a38ef61cfa950c7ef10ba423a94fc6890e1944a63599128a53b1acc3588c20a537012c94cc65d04e14a562de9294a12f068484b91b2a52f01ec7d352958b6e171453d528ba5163b6a949c1a503954a4635b8605245115b6241856ca51f1bac824861ca47f171491f46a18d423e8a946c4311b1210b2945cebb06aa3a12944c2c90c854a1e2db86b10c0e48a288cc1a5223144a68949112a50b060406c8728a50707ec307821497ab16f45ea528188a249fe0d5927d909211aa93dc60310323f5491d5279814e0fec0da8fdaa47f1804359923f21d549de0b8884aa4c31e5c397868ea12b05c4930506d835642527eccfd922a50676829906c832f06740078196a4eb1ac437552738d621c2a938d0c720e61db2937c0df01a6121c936c7c9001149ae02380fca4d3031c0124813818e204a932c17324c9499e3b58802a4cb0f8c83252639faa0622930c3d5039545c61fa9170a4bf1a9c92ec7fb1f65496e06082d29cd3018c734525988fe17e292bd09124ab41247d6525380fa04f2928c19f078d493e085813ca49b16b411b509588b64252925c683019a0b4a924c201248f11641105245808e09c291fd0491f6548ce19a91cb8e0210c287ac10d043943a61008459236542de3e48780a0d707d410f4bdb8ad643d43734bd98df2178a5e9c7fb0fa21ccc37784d9033e0f3c91f4bd187fa07ba5d8c75f02561f74559d0b7043928fe0858220920315a426d48fd8c6a1b0a24fc65b093d1eb620881398f5a2182072c139147e03942e48bd917b618048358bd317a216ec5598bb121d6200c402812b20a623f448081eaa13348ec5eacfd521d52f4e835924517b52ec63008a3f07fa2ec42de86b32396213c5e4d0a121d52eee05e80fc93930f5c375413981ca2f6451f8bdb0c02491c5e885bb21d6200c402812b20a62acc47e81391203058c0c78bb122b22d9247ed099147d04e65ed906b248e2f445ec85bb0c0243ac40387fb17762acc40787490fa2201483987d720a628fc07285c903da01c4050809d0126272411f855321d2431c5e488fd021204e406f8bd517a523f647e890124652f565ec85bb147e03942e486110afe120426a84a9095643645ea50e9947e172435390ad0b062f4c24080df21d214425ddca3f07fa2eec3598bb0a48f41ac922cbd90c0228fc07285c9014e16f48758805100e414c3fd8ab3231e1ef45d886b316ca472c8ac924382c607b2920c5a909d148fe03881eea39728fc1e783fb23961baa8ead05320e6475291ec5dd0a2548ee0fa8212a47313bc2f152378b5a07aa91ac5f50a4148ae02491e18cb612928eec5fd0b66153424191dca2cb47842b74bd78dc63b2a47fc677232d23ee087852e81cb2f640728bd117ae3eb440387fb100a41cc7eb85fd0b6623fc47d8bdb0d6247cc8f484851566454c8638bb117924594373866f245548ce2308fdea457418438886f50dee3ff63fb8ffc8cfb19f42f150cd80fa19dc8664bbb947e0f3c37886eb0cee1b4c51683fb1775489e0848fc6a2cb28fc3699164a44b422c30e51f78142079a8f1c59d0b5607b28e5c6d3177546360cf821c81cb2acc0728a3f014e2f645eb918f231a058c8e551d38cbe129a8e5ca3f014e17f42d984e50902478a8c6ca3f014e46347ee518f8b96472a8c6ca3f079e0ff41fd8bb117761b4c827516d8b5a07ba8b5c1b103dd42de2ca852ea13306d40d891d317752c8622b8201231928fe51f8bd90b7e42644e48ab323ee2f6c8b5906f100a201c82990bd22da2f4403d91ef17762c843ed9227216d2c8651f8bdb17b216fc5599099139245ac8378807217a45b45e8807b23de2eec3e8880520a6200c095922b17ae180c0b18b21179246fc0fd91f5042a18448c74b21947e42644e48ab323ee41ec590516d97b22f6c559909922d647dc8b68a3f15662f6483788070ff62014839922b17ae47dc2e3857d0d4e453c8638163179242dc7d981a1244a2eea590cb21246306840fa9216a45f06941f190e2a45b118c118522b956628fc0b98bd90b7e2f6c8b591a0a453441c2b7516ba13227242a9916b17a1489e0d08bc9244b41ec5905223817a0402910c5ad0461487e3e884d4a43b06f436e8463078d47d62e186a70b0a120426d91f509a9486e02180aaa4331b742318718a42f042c10e521580be02aa909c017032548463f18770a2df1a9c8b7520f87da072c906c5970dd5482e021803d0a3d482602280fca40f454c35b9106a40b1b6419c86a4a407190c900c4fd0a6d47fe19a8b69086210b43828ffa8ffb198c33d86470cf21a3c3fe881ea3fb1314373472d8aae13a427284a909021cb47eb856aa3f700740c951f98c6a1b023e7c7cf0ad547360dc91cc90c71dbc3f08862a3ef426412151f58b2a1b8c0e651ad8d4e46b28cac3e3232947ce24191e8a3e313ec28e51ef834a0f8c0e651ed895614ba7e4c7cb103d06fe0df8fc8a3d706840fa821ca3d317f43588fad23cf3f642b551e58c0643ac0fa8803025608728f1c56d23c33f5c40290eaa3bf1e6c7db51dd8ada3f5c8edc8050c3947662fb8718a16f28fc2df8807217a072c1f18bbb100a414c3ed8bc920f642dc59051d7836e00928ead1590e15473e42e870aa39b0cdc0b051c98cb6128a878c21d01a2) (ReplayFast.packedGroup 6 0x4f26344870899fb0fb467e53c78cee136a9e2c55125f54f0e126838aa7830aec20953bfa2ee42fc26353bd878a16229ddc201214d48ee23590bb0f661784839911099fb48ec2cb8cfca773449423653b78016003409253b58216114c81a8222a353080422691a9275d4ece237915b07454ec68928470a75f080422690baa47b174491e4cfd8c0a33f23f3c44d03424d843f38d86a75b17141f986eea7574eac35986b118194eae60886b719194ea623e85610b5d4e9e19d8161835e05829d2c59b0b4e07aa91bc59f246d4e8e0d9806ea743094c12783c8a71f16942b1834707914cf60da938f03dd22f602f803d015922e645c88bd00491f3e45288a30049022e2e0860b09061ac43e784d28113063c9ce40018112000404546e9836a4cf22c4c6e90b121bc25ecc20117b14e7e0da80a107f607ba9cec3fd23ed23461ca838b0d3a0d22467c8cf11a20092998c6dd0dae0d12948c60b0906441a91dc5c502ea4a42919c2e126611bb61f086eca1f7183487d5095834a42528b8c5c522e147ce2dd91f290a71ae442950a788a6429a1d0c35d0741363e22f8d8ea3d316cc8f451ef88be48ca8cac5c523291a662e291ee8abb180c91d415b8aba056a27ac55b0d3112c623c84f488ef11dc258440f8cb6103a734c2ad1cd137660208dd8a737031c167522d837a48b212ec24504b9203601a880ca5370e2494d50ed8c1e43b29ccc5b727254e5e3b982209eab14f429d84bb1ea9409e2af9026a0fb1b7483e5395836a029c3de537da6fa0e529c9c7610bc216029c8c207045d4e3e2cf83c8a71b11ec31f862f0b9215fc851818f0d854e2e159826ca7134b247ed4425884a17e27dac5cb08f611f47da53838dba4e0a9c3c47b08fa028c2e584e2a70b11fc23e8536a70706d42d75381837a0f2a408c0c1102120ee1f992dc8233046427f85388e1f414c83991590e1d103e2bd84a4881b103c2f0840c8e2316e441d47098e12174438851a18b7a46829bfc621211608829bec38b0d3a1b029bdc9f71902153c63c537996fe19dc618537797321ac45ce537586e210c29b9c25304a210d29b8c14d063939a60a68e68a6df018c054536d8c660b4a9b5c62b04d94da60a7823ea6cf03041675365808e09b2199c69706654d8e00a82d2a6c308048d9535f808209b29aec77f0e7202029adc08526b31ce43bf53578d2e0564198535580ce0a0a9a9c67b0d1d4d4601f80aca69f018c143534d80c60a0a9a5c12f00aa02029a4c5bb18ed4d1e08a8220a68b015c13e5343899e19e29a0c12d02514cfe3318678a67b0fe40f7533b83ea180c10853398c42188c2e785870a5d4cde2de8622a66b141c5cf43a186b23c6a1cfc3a10b2e0e7a7ffc035090e3ffc0745333805a3e82998c653265a4cbe7fb868ea65b00cc7d0532b810a4ca63e4873aa64f12ac2a3852ea5eb00f40a092f4a64b12e429b44998c2213dc24c851aa64716ec2a3861ca64316ec3f1531f8b76188a795ca6b0afa29b277dc06725d5363e21c92328ddb1b4c33b86ec9b03172404c818d03d135e6301908321d50a566c08f0d1df60a546bc4d819b1e0a3c14d8d809b1f363c1488f2aa63b35ac74f82911d194c6e01f80aea6330e540af83489bbb4c649868ddd05ba3742986c2df26194c666fb8f1705b63d4298bc00b002e065298ac019003643ba989c749101d4c4606f813ea61f1974135530d85c23c02985c04704d14c26912821ca3b7414c8ed53078576300a79dc09300493c1e16e8e629dfb498c5b14e9b88aa09d474d43d387a6378e13a8e969bb30acc134476b8ed61d7a6e6cdd91b9a0b7416d8de29b9b3c1c16f8dcc9bb33cec77e82e11bb1448e2df9122a60b030c27580fca22f16dc88b5303808a066a980c60d01ce085a10ccbcd01ba27aa107c20f0ba6086297fc5bd21d54bf60b1872aa5f717fc30e52f98246048401252f780924bd605e80fea5e716fc2a9807b0c4642fc8f752f1904619e27e4cfc90cf14bbe0258584a5db012c027857ea33b467430e52eb85161b6c38c52e98e764b9e3d78678a5cb116c971c02b2366088c2ed81f503fe07f402a8733030211dc84952db8c0217fc60e514f8ff642f496d51198b8e15f48a786a702c64462970c24704960e923f1c6010c391dc63b887e30ede186408684ab0e664b7e2eb852ea5bb17140e552db8b8a3ecc8d681caa2331b4c88c52d98d86196c2bf52d78bd217ac21952978d861612942c00b01fd3e9e6bf828a9eab13fc01247d58a7a14ec2d585f5046d1cae2e3914e89d70114024857e822f4b0408b92c1046a08cc0dd84ea8d0f0aec7aa4511817a049a287c553252d131e2df90ea80ef153430085bf0c2a3e9c0e5802b098e01dc26687f50bae1574288850f0d0e1f543959284a5ab19e4969c7af0f014b460fa92671f594b3e2f9851aa59b081c11952cb82564742964c5a10b56139a963cfb320920622962c4bb023a14e2961c0a509c9206e40d8410a583080c0db8230a57f1ae441451658bfa459285bd0b7090d45fe101917ea0ef080483b52bd834249da937c0db24dd4aee33c92b9810a4ade39c8822a56b20140c4512382e2180c8918b629097069442552b3807a03fa958c543255313bc29852078b6e481a22bc45725522c82957c6a30689475e0dd91d6a20f1ac488352ad83ea46ca955c5c500f647ba883d1070ad5)))) (q (q (ReplayFast.packedGroup 6 0x474610861903ea291c21f8ce90df2526c9dd89d2816704746108605292a3014612844d0b7a17fc8758803025602cc59085c917f24e7c5bd5495823a182ca4a8ac90b7a43ac40787bb18460474a4a949d98422b0aa4ac60b184218640fa843f19d2291c37c9495293716f48758803100a414c839949104295256523844d03ea047409c83191769291e86b8c210c1604743028c0317da16f4875927b101e058c3dd845322f211ac52383cf221d52463058a518bc61414386411d9842294408e8b0f0b7a17fc875880f0f7651dc5744a519842183421f811d291e2942828c57f20a242aa528c3e91d82435c0fa8c71189e1134a278fbd14a23b3a610d491292a2b2461094630c1616f4875880f0f762b04a3ac3dd28e95266229846ca92b5244610860b03ea435ca4a85bd21d62014829821501ce037ca4c9463139d5266a318319175d525e2298220a92b518c5fb5493a22a08525d8c10d09de2ec410a54919842047622986b307d20474a43846aa19707d40d085c52195521e3da94438b16510a610cc210b7a17fc8758803025651f4a438fbb159551f6610947d291f114c8a4547d98424a04a3cd46315b551760fa90a6a89b1eec87c4c21961e435ca318c4e98331b7488d4605a8ba181460c860b184216f4875880f0f7652346008c23889a11b2610cc190c0a5174362843f18421acc76d4c19a8ba18146378c2307d21134100843f161a183486b9479289e3b3c7608c4d14a31ecc1d4905322f63aea302c6c50c0a1ac4a2e843f1db5181630285b728fa43ac40387d1100604aca2e8a51289a30142269071164216545fc948f183249e45bdcacb16f60fc46bc548f8b6e15348ee848309aa058c26980710cee079c1fd8b7aa89b5174a26547da8ba1b1421f947d0d623b6aa3ed45d184a51362db86b7289a33f4574545da8ba16f42ff90eb101e1eeca3e9463290643e2a46c4531f7951f6a2e86c528e651f2a44c453043d51f6a2e85ff0b7a43ac401812b28fa33f47dd9487a8c62fe2a3ecacb28ba1b141f486b7209e1b4ca3e8ada99fb16dc35b8cfca90b07d4897c3f3225d427684e883aa8bb52146109487290a1b14359945d28fa312aa43cca1290b52143629489290e522e5fb90d715915226a4286c50b6e4e4ca438ad928bb0fa4a2e54878d6251f2a42d453184a16dc5878cfd83ea2152528c0b30d6e33f2059ca510166301267eccfd289a29a2a41c3dd07d22fd2a40c3dd07d20fcc522547f87ba0fcc52f547d88be114c76e547b889a11aaa3ccc6f184651de2268fbca8eb114423751c78a86471aa39c6b123d23b9c2838ef0a8e30fc41f48b7aa50316f41ee9280a8df11342288beca8db301c1f58b92a8cf120ca33546b98620f845c9543d89de50f2a06c3fd2819512e085944aa31319dc8c454678b6e18142b553afa8ce162c9d75467889a519aa34c0a7202d519e9d78597288d514ea29929d184941e636f9078a8cb0fc41ee8b86a8c71b7454c5461836a1b741fc902709ba3f72a2fc1b507f607b2a2ec45103560472a2dc4d700e2079aa2cc1b5014e0fec7ee545787f647daa2ac60b253d514e1a5929d0d6e3282a28c5c10c0a120c2b586e309a5513e1f48201089a51342c590baa89b113410083e91f7a42eca2187b497b716dc5ed544b84021134a24d0350441511e7f386eaa24b1134847912508d53f462a28fd0a88b1c0c2fc54438ff64832a20c48109a550fe3ac8514a87b1514297543b8f1e1eda1d6c3ad0b5d50e61f981a1276950de1318404a05f11f4817543587da0f8c5f75433825643a239bc73d0e6d05f6084813a80b7016c0fe81ff0e4a1d3c0be54318da60f74375542f87ba06ac85d53d58c164f52971c3f30342171430c846b21761ec43d987b50bc204ac839927325c542e6305868908d642ec3d985e12171023e047802482731be4305813884ff11448d2411d8c1648ea047c1bf04fe023c08e84bb00dd50b627787dd0bc61634296542b9916113463654298c621904361542794e61134533542588a6116462c542380fe073247ec62911f950866078a4f1806507e1f99022a83b3c247ac83531ce11eb63d6908ea83729fc6389023191d50661f08bf6a45316dc914541780160402a0ac2b327e5504e0da83ca946f017c0924993946e01f44c951d3809e474aa08c37d281f012c13744178f360e9a125c2490496105aa06c26307294c6698c838ca81702f4092540982be0d1aa03c283050a01ac6bf5405819a0b5aa01c4b7204d500618f8414a7ff16dc88452f18b42167c1e493a125e14ff625b809709cd4fee31586390d854fe6086852ea7ef017c05453f1a7e23b2a9fac62b0c721b029f9c65d05e64d929f8ce63038a35b21b0c2eb06c14fbe0d090f497b318645ec4c938b6e170464953eda74202329f5c4b709d14fa62e39016a79f1acc9e747998a864bea1b0c0c10201095e9e4825710ba1e641b042c7858e10ca9f3c12500be405a9f2c65d04dd497692e885ca7c704ac83653e187c61b4c3fd90c31f660e8c353831f071d4f7e25d853ea7bb12cc81352f184fe009223bc47725e14f6e1f586eaa7b33f4c84753d78d621acc5fa4139a7aa0aec09c53d58df24a7a9e9c2a1027904e609c8412a7a31a240708512a79f16f487588070ff642f490749c98da627229e6c0630159479e2a6848323ce18729e5c65d0d85) (ReplayFast.packedGroup 6 0x79c2e5807115564e7464a8fad100604ac110810b135932562268201192a2804085855304423fbc09e4c1b816646d402d87630402113458685fd10a320e42374763a28a2ba213fc27f1032203c3dd8803025607d402d80b30ec60f3c1f98c2314d241f40cf94888ec71b742de805b14c61d8c54c8a688ec711346bc427fa8c6016c13f83f3143509fe2de805b04fe016c8118a1a84ff29a40d0845324f9055e303811d8d62423a02dc27f1836055c059805b03ea435c08e8163031e312c2db86b120c5047602d90d704fe306c0ab811d079e0fc40f38b87014242a208ecc1b04fe016c86b81f5023a312c2db86b10ec61baca2688508ec7165c896411d80b607d408e8762a15351744f1411d8d4e114c08e846a8ec7055c2e48c1b04fe016c86b81f52156179c22993970212045429d8c4880b709fc60d8157038202cc1a58ad900b62c2c1ee80b302ae306c13f8ad90da606ac3b18089276a26aa3b1cad9155206ac228915c84ff055c05991b518364514892860f04fe058c8548763250e1fbc9ff8c6c84ff451413f83f1284e1ac4a1292a1273a4b6ca2e89eaa543509496d8b8e84ff183c0fa83f9236a07041a58e5d1d8209fc22390bb08d6069c0d487b10f661ed409590530ff6088410a8605016a00c4358817f12fe25f4849427fa28a0fe48da912b1d860dbc13f942aa24b055c0599145236a306c892816316162b9c30386b125424ffa892c0b302ae451460d912507e22aa49ce8ae7277626aaa13d145236a31b45d5939d277627fa892c157016645148da8c1b1616181c358912515cd4b8e800868ea41b0cb43a8c1590ea144be2de914b101e1eeca3a50f98cde435213fc6b11d99055e0ab827f03ea435c87c912f14b943e613f860f21ae07d40ab85bd2296201440790530f76085453190f91fd6483418b8a3aa41b037418d898c94c7114c8bc427f82ae02cc5318a1906960fcc0d085c515b222fc369845104fe45dc6c381a107e642ec2e992e294c748342de914b101e1eec0ab94751415055e0ab8a63241a518c1f9902315cd48362e283f3229651344074a63a90a055a51cc60f20a641cc10a870d0a0a142c679874a82af518ca4581f50c1e055c2db86b114c6452c8f491bf100a1204a108a3894c71ac4533942725b5055e60d81569473183c0fa85bd22962014829821514c6039c06f8a3d0632263a0abc60f03ea0e5c059834b14ce509c37c9287042a42a4018815702fe1d343ae920d07e228e4a3d8a4101ba0c6c4ca547b862e28e2906c1f50df24a1c85481570c1e51ec89287b10d521e8c198841082af055c0ac920ca9231b7438c548b943216f48a5880f0f76308c5065487900620148399490a50f414c3d98c2280b71ac430385b70aae186436983dd08a206aca189107250e211423a803902561e6c3fa8fb104464b8402d505f87f2417a3a8c7510f2951be2868a12a843414ca0dc21527af034428f53af87ee41f2976c0dd042913ae033812480a3125481c84eb25da014296dd3b9218d1dce3b9821ea53b363c1698436a41b206c83851ab8b7a452a854c1f52419425e30393fe983f19dc2c44c1d891a028c2724b798b4617e221ec48d0b8e40bc04884e28167506c21e80b317f20f7422881ab184a16f493e40b3887a506c0598c1d28c630142268201272e042408a8c1f148b13dc29d46e587e6425a21ed41b0dca10f45228b790df242a45fb93d720c12de66018c0117da16f43589486948b51bc5bc8201283e42a45228bf70b9216f4300914b1072200c402947b0256414c1e791aa96f32fb486b8ac2887b1b94a0d8b7925b6080422686f9277610f460b929c887b1b148308edb13a60c6421e51a98b7a2ff68a5880f0f7611b25bcc0b328361b945fe92db040211349dd93af0d4e15f45bc8c178c0251da5bcd42113a6305c2e4939f16f20fc433b91a8a75f4eec37c90612842274c2e4939f16f20fc49d752dba8361b946018c1b8b7a452c40787bb29312ff660d8bfd25b60804a3ec44d28ef20e423650a987ba42a2424c6f927721c2a372d41b08a6518c42486b128fa0f3c1ee83f30dca520c5fb9477148951f6a4589cf8b7a513a424d47d10920f3c1f883dd07e6520c5b88bf7148a16dc3038fad100a203c7eb87490ade058c0f391f700e2029c4e78bf12937154c927547d90920f3c1ee83f317ee29142de94778c02452c2e48803100a04ac82991ab958207d410f8213033e46aa424c8492915513e2359081229521262de8848a8372deca3e944f08a6506c2de91492936527c1f4843f15d20804a3b902321763b043da8a1b0b2e0fec3fd86ef0cee2aaaa4dcb7b28fa513c229941b0166452435b86a7160a2c342be8afea8370fa40598c712836526ca4e820128ee170485d87b5087e165c3fd8ec10dde0fec33b8baca89f51f45bd944f18e2114c8a48ae8a43f487c403547d96f651f2a4fd28115b5527662790d7161d526e3538c9d192e15f4a2954959fce50c2424c46b0f6a510c4245487a8622114427812b21423ec42e990eaa51f17cc2f4923b891a146a906c60f0425452e30090ea984316f49474b7b88a62752523d14b10a1275635983e908d61ed43fd86052476174c85d46058b16483208ed487217502ce610811d0c0a301410080b3214e2752302c11d0c16181456485bd21d6203c3dd8c23023a5274302c60b0166)) (q (ReplayFast.packedGroup 6 0x444c5c546f18de251ec26b542598a2444c60346cba8c61b2a51cd3db0f1a016c51c942528ea51fe5398c3901120f845cd54758f1a4f6c51c9425079e07d42de914b100604aca3a947f0b92063c0f59237033e087c223911aa8ff4f6c3c694250b7a452c401812b03ea016c9f654758b7a452c401812b0f1a016ca20808928ea2c841f08b8aa8eb30cc8c68c26a88329b48c68a60a84b016c8da8a6d14e6509c8c6c5bd229620140fa861928fd28e651c93db03ea1e3402d9463231a29cc61c80890da62e6c3cfc1ab08b61e7c7d5518da7b628e4a3181f50b7a452c401812b1f5616f48a588070fa21fec3c6805b14aa30cc2e48089031e2dfc8548c310a9a19dc37886ef0d4e164ca208582a153201482988030256183c0fa80a3277607a4672c109231928e69ed81f500b6186436591b519ca320462c8c390df228e45904ce583ea16f48a5880302563eac2de914b100a41cc619831921511b2e3c6805b14da29cc53085bd0d96452c6729474a7b71e3402d93bf141e16f48a58805100e41cc3fd85c90c0216f44558ac50d66444c4e48add159e4e7c550912527b522ae04491b5031e2a8456788ff106e2baa3c6c05b0f1a22ac64753ff808a0652865c60f29151e3602d88ab27fe432c61c81a107c643b4645912d0abe016c4558c390da60f8c0d081c1051a1e342028c790b8e378e1468c39280e378a9b0c6110bf1432ea3190ca87031cac1c0857ca19722ac02d90cb07ea44b618d8b9aa1975224455805b27fe07d462c91051916184437c860f0c32432c607936117360fdc6728ec1290e11043b680f9225a1d2a9b0cc59284a210c9b081630ede1cac3fd90bd0c3e31e2a44c8ab00b6320402d88ab27fe518ca44548b8d12023c88a870c947328e43b6548998b21be40fa861914721db4a43d42526c14ffe45593bf80b62bca972c45918b548fe7d58c3a915748fc02d88ab03ea180c0c4880520a642940d08803025608740848807217a45e422385c502a601c418d8699039a0fd460c8b7ea47f016c45581890342201c85e91790b8a48fc03881cd07ea0c6c22c8b8aa47f07d40d08189100604ac10e8109100a414c30193ba9157016c57a805b277e17148a58807217a1fec401812b00b622ac0d08619039607349ff8acf247e424497253ffa8c617148a588030256016c8748adca77f0fd48e1c31b15411b2e02d83cf277e1b2a892c6cd15311b2e89286cb290e4ffc2de914b100a414c401812b03ea180402d9463080a295405281ab23864eea954c543022a4aa2a43c5bd224a452c40281f500b618649ff8a6d14c251fe37c8a38a7ff44941e785bd2296201c85e880520a6200c095860127fd51ee24094778d4e160aa3ac80520a607d430c86f9290e4a0a9ffc1f5214a4ffa892c6cb079e18042de805b141e06842638807217a0734038912515e247a4a19c48109c944962de83cf00b6283c0d08601098e201c85e81cd100604ac89288ab0c32159ca19944d159e4b9636992e4a89b518c56e54338c02016c50784c72866200aa25caf123e62baa9dfc34b0d66100c20393bf219650ae8df9427a8c629829dfc6b30c02016c5768a0f098e201483993c9062a0392365c6cb0636101a365c05b277e1b2c18d8404a7db3eac52a53a79f5630ca365c3cf0c0216f41fb93a70a9a18744018805100e04ac82987fb0fa242f49f681f5214a07d49ff8a330cee1bbc2cb8593043a1b2c26c53ff83ea06840e6821d0d9701c436553ed95421c1c50753bf879e18042de8aeb14d607d40d0818910062014403812b20a642f410e81cd021201c49ddd0a502a54e9e536870717294dae9319282a5b7481442752878aae1acc30085bd0c324a1a950c31901c9307e1f58c1ea50f1b4c1eb81ab13923084883884509861fd293fd0ef0b5d49f61fc81b503ce48dc9f652758a9a31da902d0a1235545ce35891bea2bb123428e46bd8d7a48123bac6010ee942a68548c26a25b13b429051258c024efa854d3d501c9429e02f8024a0c716dc93a4fef87e20f7454e48ff8b8223fa7d8c5b7183532562db8c238d62470260dc6b12861298e2369185042920f610493a684ff02740c581e681671fdc41e408f8c1a039c10a405b811e02cc02d8c4f07ba40dc02d8b0e8167016c04780b328c631c4100844d04fe0fc41f98bad14fe46d46508b0f0c12429c501945702c6084c82989ed8f6611b213fc05b011e518c63880b3204629fc1fc8ec10882512c18c8a02811f023c13f47638c0651da13fc27f00b602cc3b181f51032200c402812b20a63eec2298221021227b41f88b8902162794050939d02c64cec068815293db45cc3b1c05b08a61d8c1ee8ada8ec716f402d927f15b515b602380c105de4dac169427f80b609fc40c880302563eec5318a5e84ff016ca3f8453206a16f402d827f00b6203c3dd947515b509fe87585d323663ec452f408f84fe15b440c880f0f76308c2b68819101e1eec401812b03ea02cc1fc81b50dba4e848a2805b1292114c110846f07e22e4408a810b18d627b4a2b939f031606142ce8119011d15b605983f9036a1b749d091b50b7a016c60d83f10ec608042268c9502c6062c0c288c9161a2aac2fe8fad24f2200c4028aff02563f5c2b68221160a042408a810b161226b404780a101e6054a64ac0b300b6306c1f88763089a08041fc91b520be) (q (ReplayFast.packedGroup 6 0x1bc40a985b70d62016c3748c79272646fc603914518a1089612b86f1277e054c02d872d15d6130c5629287159e29ac2db86b1044a2b748928c1c89871ac4303861919ca2b3c0d586d314d616dc2ab86e717b6211442787f52142130c30e4ce594d608948a28adc983b495437342258b6e1ac430388ab0eda211c40286e726462bbc27b822494d719dc8e142258b2e14ec100810908b20892455c6f90c0e46e2396c6f100b6054c2db86b10c0e028c2e5872d159e06d40f4816322121fbc42e908f28991cb62e585b70d62181c30c91368de3054c12b878d00b6283c0fa85b70c0e29cc8a5820ba3d22014240942082a7016c535820b15e207d464586010b7a452c4029053214a201c3fd880302561bc463b872d186e06ac47f821d1732042405081528e5b29ac105805b19162bc42de914b100a414c3788c77100e1fec39693ab181a307c2ae918d17311cb6535820b00b6322c57885bd22961bc48a28c77191616f48a5880520a62bc462b87db02c6515c5cc86771daa0c6422046f1900a414c2e590f12151082e12b805b0c321bc460e820b0c1e1ba42e0872d1156303c61c86b303561b4c4e48845108e41cc38585d915331fd425484ab21b2321a455c72d0de23394105483786361002396c05b04ae1bc460e820b0dd218442e4878d0112063c855857f090222ac5cd8c3928fe20dc369872c91571a9c2e081f500b6452c4018807025622ac33b8fab16fd22ae3e887fb0b82162437383cf0b26516a374c1f5186231e42de92672295082e12b8c1d0de218449c6855f00b64efc4568acf0c021b4c57586e9158a1acc83b83d715ba30842a38aef09ee1c042fc853b21b2082c10480690b56360401246e9959e1b4c04488ab154221141f086e88de3095c2e4805b236a4e7c6f1860f183a47f42e08cf50de2303c5cd8c1f108e41cc36e908f15323162378c257236a30748fe85c11bc6452c40290530de20f3ca204cf58d4e1acc8568c0f02c633d28fecde30b924e7c8da805b18f251b43784de3836a36042e4939f236a095c308938d0abe016c9df88ad158a2a8430086b31bc62bac60f8847109e41cc850908f26462b7457784f709324c9438185f9258a40826f1c5c90c22157c395848d01464a3c0c384e3205e030c27d915c94d71e3402d8a7100b61e3450781f514e6378c53585c12296200c09593ed04ae016c3c68a0f14e6378c53585c12296201482991fd285629cc35390f1215947f602d878d14e6378c53585c12296201c3fd859f0b4247f48df8a6108be49e45248b650de61c6293cc335078e0f3c1fb85890cee28ca8fec59d04ae016c3c68a0f03ea29cc3008de314d617048a5880520a6429440387d10ff6200c09586a70d66292494891fd0dc619dc51983f71d8e151c86c8a6ea3fb16842ce878d00b629ac2e091fd063649e2948c61121e2161293cc07114d6120424d84d7015e12ac02f8fc714dd47f63c6805b02a6042410e82210b2e11643778a61079e41f26f1c2570f1a016c395816314e6283c2de8cf5a2962014829855c8e5b2114374c79b14711b2e255854109a9095e365805b19ea322c2db86b1277e183c640878d14e6186412b8c3903561b4c37480a30b961cb2374c6d3191616dc6408c7925220f8489642578d62016c3c68a73036a378c63c80a30b9649e487b81e90dd22e6c1e78163181e095c9504de38b6e1ac49df860f00b6120c2b587ef10ba4f249504cf58b7a1b2c02d86191bc633d49ed8aed186631fc0d586d30aae1ac48f4914b1006201c9dd87f50ff647f463953db8c0216f49ed914b2776512ca3986b12726479c60353bb900a3f5c8298803025607d430085bd0146172c9dd90a90212058c10e9109035630daa39c5bd2296201c3fd88051fae1804a2586b123ce4424618816323824e745c9544b8b7a452c401812b03ea3eac61b53db8c0216f430c8af128962b3c35880a30b9644de0d586d30e5933d66f186010b7a1b2c02d81b519ea2bb463f81f50d624e4c8a591bf1812200c402880718a60fe40958fd70ff60cd487b910920ae31cc0b186e723ee19dc5ca4cf5836a18042de805b226e1b149d5914b19ea20147eb86dd27b6028c2e58ee703d22dbc2a18163221232129edd47324ea3b9a8c6c16328ad44de02d81b507f243dca259137237e451462b91f318a144de02d86b1231a451462b4de38b7a1b2c3c6805b14e21ac47d691bf100e298418d87fb1466518c8e08a54947306ac22d9136906f23fc41b8c788d974f6c02d8a390d96378c6728c3907ae303a672c78d00b616f48a58803100a201c09590530ff651d418d8ce49bc71b2c51c878d00b6378c5398c0f0b920fac9cf8b9a9bc71b2c1e793db0f1a16f48a5880520a6378ca20d10f21e3058c2ae4de380b6518ca2046cb94724f6c2af878d00b61b2c8788a730b920c6c2008de3173543c63c6805b0b7a452c4018805100e04ac82987fb28ea3394050947b0c1e07d435982150c0a43c2a3dc1f51f562fba672c60f03ea1004a3d80a321ee33949dd547ba8f61acc4e48b7f183e30c2a3dcc0716e623fc5f7547594aa2924a12c6b313911b2e9ed81f500b61b2c640946318b21be486592a08d9728e49ed86cb0de317249cf81b50abe016c36e85af09522a642e485bd2296201c3e887fb100a41cc829860f0aba058c85481e9284a01c4378867716e6) (ReplayFast.packedGroup 6 0x1a5c19854d98cae0d7c01b825ea9af193412f54d5873252f297bc28f04bd4bd697b92f509c5534e0de949129a317dc11b54cf87b6434a949c3db252553362e5902f004a025427154cb80be1442947c1b30472046c11740518146172c308848d0e5601442718187205e03cc8f8483f82b215a434b817f107e1aea00fc17f251e122a008c01f00220402a64c017003a049aa63c6b910a95316306860f193946762de919ca677180c99d9053100a1882984c1f50b7a180c98454c38b7a47929bfc1f526fd5306a5094bfa62604eaa5ed00b0eba4d143128330a653192c26680012652121aa5dcfd50fb552e604f8024a81f15942af819aa3b7182c06f91db25050e261c4940ea96f0154014812f01094d0e3238665268552d615a81df015152ce06382d6a6eb0e0c9ba52eba5d63bec0dd82368387170c2ca81c309b1433e2e490ce82c3050405e80a9004a28dc1018160a9633d9478d834d1ee53d7e1908f5ea95f3dbc1cc8f60a857200c40787a30f761044235831f285552b62e283f30dd54b662e4861125b242b2189c275062552ae29b853b09760492a54c37f27c9529e05a80ea8553018c15480aea94b3a4c72b85691d11528e34082d0a94317fc2a88620a93b185c2ff9238a30346048a8548982ba064a8e1c55323851d2e2258d788a571634295874a8f0f16ac117471f8762522206ac4750f0a1e1c3e0871f0e72121c06a8084a93300a4323850d291713342435489854e0a0a42ac1fb10a91dce0fa8772a54f16f495354879642422c8d5547580c60ab414354058c0643aa9fcc201089a0882943c3d108cd471630086208ddb152c2c3d1c51006161a19fc5c10dd90826104833ea05716cc9434c938b7a324a45ec14111791a0e3419404a0530eec210902920560b5a5e9c5c117a5453e1f1914ea60b157c98250cd8b824332907c5c5241d1c3e307870ea2330f8c88c47718a921dc29ecc6011049484627c86848b9f18049ec914a8b0f04342a594750c46174c2e78587044248449fc547f818e13aaa3dc553263d51d62a58621238a200a8dcc5e123721eca4e1c9c300f62e8aa39c115264d51b62b285630689516e1ec846e898f1d5485e812b100e131a9efc4f727bd46ce03c945a898f131c2e991b2a8b70f7c0e651c58fba04ac0868223044216548e254518b7e452a5bcc4f716f24362a1ad43514920f5c52a5081a102188aa26c12b22d949e61fe9278a8970ff4a22c0a72593172c96481eca883114c89c542b879e0f1aa10d16118a94fb627d80cea7c7148428f84f9280a0be418b9006a4b3158492c53db93de4f1e2a58c74a787154c2a389f2a77f158c363433f867e05829ddcb9d0cee01f48a684d9191212a486c44f589ea43529c9c25327854b9604a8fdca5a30fcc52952c58c02452c948cfd30e194a3e3a787c4a50f17f42b550dd87d2437293ec4f70a4149e60538fdca4cf4364623525589aa491e03881eca44f0c6c7fc44998abe13dc992849895671f7409585e10bba2aca24dc49b0afd487e2d4806ea3fb19e424391cd8f82207a8b6c20122d9470e03d813ca31b4f8c4014499893251128b6c10b248d426630190989e73151c90f93229e3f368c78f82911e7109fe1fe827e897312e42d74fd99fb23eb28b3c67707d61bba89bc59f22d928e636983e1147144960d7818503d144260b9856ea1ff116461350a988b245e283bd0ab0b0a171c8085057a0ae28cc1f58a48a0af0fb41fa8b729bc70b747554cf587c62dfa672c02d0ca6097a60ec04b0335306686b8a5c97b70f741f98a5c881f01342074bd98f72428498f4bc987ba0fcc5054a9982c6427a535c57f239242aa517c54d28a120f65e487b88fd7012c13447e787d20fc41f98a2e8f1b01fc3f3472d8f6611c2378c18510791ba60d58451044516061ee83e9158101462e5818d00a1130e87f90aa84af094c12783cc844b3eec105d08b1031054e12982510859046602d8153191e016c0a981191876082c64692d115e9046602d81530f1a29d41058c8d191e2bd47d688070fa220147eb915318220fe40da90f718f6089464187fb20a6200c09581f50bfa16dc4b682570ade058c9ce905f03ce2e742ce80710cee1b9c2c9905709b20cdc2a3927d0232322212bc1b522a630441fc90f718f607d42db855d02c6095c9ce86771739095e1fc81630ad2417c0f3859d00e2136c26b85470b2a3224913821c844b16dc8ee854d0906058c9ce81e7173a01c49e3420b80b6054c6478af50c0616f48758803025607d491f815300b61e3453a8af50c0616f487588070ff620148298803025607d42e491b5036a4e7c6088b9d07d6082c63d86770dde165c10f844718324b92105c60303ea028c8b34153844a095c37881530b6e1ac4303855700b61cb4261820b0b0230e436986e9108a1fac47f89c922122e6c607816327391ba60d586191531160602d825702a6089410585b714d6303c2c086f90dd129ae37891450de2095c02d8153044a082c4b285b70d62181c2ab8c59218e215c42f8bd90fe213b4884856b02c6120428f80f324fa47342f5851a841707d4303820b1f591cb611286f102a616dc358860700b6186405185cb0e5a29ac89b8c3894d7159c9dd8fac8e5b1bc42e580a3044a054c2db86b10c0e016c0da81e902c644247eb87ef100a21748638fad0dd3518c62c44c3844a))))) (q (q (q (ReplayFast.packedGroup 6 0x36cc14d832f1b8e00b416e8653069633943bf87c71d7d3c1e28081029de309541978dc705ba194c6f1955906960dec1bc83631de23c1caa78ea729b215a434b877d0efe1c9c3e386bb0d121952774c12d0286381c7588055265653a2197c2d91bc60b74aa78ee903820cbc78381c51d524304778835f29b21ddc3c0875d0f5e55641b18ea702b2536c1cb84050556555c74a93431d6155666f182d908890cce0ac8332a1830dec222432f85b2378c16e82e11b72553c7748049005a194c12a955904be1ddcaad8db3065e3adc1c38444865f1d74aae836d1d4e1a5c1f190c1065d55760e0819302aa057c75383e329b5556e1bc8444aab3378c16c95589dd30b741708db90ca6378c16c8ee92ab30d2c2224ee9809200b416c8ee904bd553e14f8eb29dd31dfc39c8ee9010204b40248bbb1c0e04cc7584ee980aa381c292c0bd0a49398e12a8e629dc33bc437195569d7f53a47584e639b6607141ac829b19ca1dfc39c82dd05c236e4759816300e2079c01b82d91cc6133c7584e6380e2021c0008a4b00aa04b47038bbb009213926e3d5591d1136ce74182dd1d5135b616c930f2536197494c9245051a009c02780411b6635b415282b11b8e3ad47318ee12a9e3ba49f88ea1049202dc23a866500ae021c39a900b0e364d140ac839708863afa6e3c2df1cb23abc7598ea91d2a1334a4c81c500ae1f2439d80869b670a346d98dc71b82352c15282b10ca237146db8dbb099a199402b81c525d2021aaa4d5491b793bc675b82dd1de1556677082dd1d5d3c1e7838e58aaaf3acc16e8ee89bc7378c76b5555856a076c203480d9cb23a9c7548569006a1c744064d6d9ada0b7c6b1538b80824e2aaa9ceab05b63a12aa8c6e31d6d553e77484cd1dc155363718edaaa971b8c7544bd79de22f5c77455499dae0b7c755499b93361acc4d655478dc63acaaa2c2d90205550e1c292989083056434b8357108155061f48470a51f06c411c908704fe4e740b18185042600940f9928ea0cb05cc832553f83ea28fa82dc43904c60cd41fb8431071a1bcc82d553d9ff2160aa9dc1c30c09445688a87daa29f06948a7542b83f650aaa9cc5c701614bbe02792eeaa6f48b42fb9218aa6b090c11f81b116cd54ce8aa856ea7a313bc9e85253a626494a5ecc3dd17b211ba0b0c05f007a058294fc60f253d54c6301952f81ba5472873c3dd21cd54b61f985c50e9554ae11e8118aa531ac48b255278eb21c32a92c08f0bc251529e7c60f02e24f3aa91c3f30e954426304910890770fcc302883aa39f1fbc2f091cea42f04ac91851f58256485a7e8c54923d9072630680df1fa1071e087813c838747d40b181c703921b8c0e15521840e06c411c8230a72306c411c9390aa3f02740f6551da97e1882a45c471027a0f3c9234bb183ea037c2a28bb0a91345b46d39282a2bb067c30283cf03d51d8e0fa8762827f037409f4a3f88a628fa5b5d08f10ae217c09590a120e210f62c5914a82bb08043ba40f781ee17d42f5872b22ba01440ae948901e610f45b546258b52138a07bc5f50bd6124407b851c871319741c443c384a6093c1e143318c96522a003c2070e0211842194005800e00141cc83310c4a09f277cd51d1df20a6478f551d84aa0a7c78f518189de46042974d599ab21334725523b8c2248eaa8dc60f0df207ec22490d30f621ecc3d1905308260b7c10a551987fa029c7ed51a7a34e43aaa8bd083031154560b886b3241d544e82e8214aa23094c1288436aa1f0fa41ee8bf8a887158c1a351df836208ba3d3c6f90d660fa419086d30f4e174c888912910ae162c8ef47a78da6104487994430f4d5436064812696bf1acc35b8b5eaa1718e41a455098c164f42a83c453089e112c59a4fff899a3ffaa82c1b503621192738c14f028608ba30dc6b1218e186c84b48599ce221647b95503aa060d441ad8f04aa073c241aa8f58aa03025404f82c7804a4084163517d8c1245f2a7fc23922014cb60ed932ca08300b49a290411f41539615894e4a9f70bc46ec532d807e0ad40a393f6902b2054a03441f883e0d1a4fac65305c24cb23cfc3e10f3d26a64d489f4a9f3058c82a4fd38b7615349ea8fd325f553de0cd81eca40b19dc2a3919c940307ec9e049ff8df24f024f4c6f903e120f641e846c9367200c0958201089a41c40cf942a935353dc4d989ff140226a440c880f0f7653e4121920513d253cca3189e0a40b06c44ff8819240a1be40fd94faa9f327fc4d48819101e1eec50094f7136653e44f492050df207eca7ec1bd29f71b74231844b285553e683d94f313c153de10d94f5847e016aa79c3dd21c953c60368286a9df07ec209520593c227fc90294ed87ba434aa67c6010b7e20f4a6752a78da64a9a902d2050f711eb637c87ac839706941f181caa49b493438c54eba14220627d7c5a70b363eba79cc5bb09563ce2a4ec0f501f600924fdc54325f6527440149c39cbe3b6c1ae8ec09327264c4e1807f00f227ea4c9c99314f153a628384cb090d3a1e7018e8706023a02205cecf08163aaa40ac3b71029539e0da85cb20f15396178837704d5538e7fb8260a94b0c247094e8f80723a3ca528db50a1a007aa70cc790a92321a7b2c015001a02b278dcf651cce3c6c1ab8f049ecb3d9473683551cf53d961af83531ec9537e00a800d015153760ac817ea9b7) (ReplayFast.packedGroup 6 0xa9474f85991d7a0d441cc86d5032e42cc0c985670a02055424594bd0f7d1b5674f8ec91d7a0e64776835100e212049c4933d17e2132c772459982be3e8ca048193083244dca0943ef85b2011caa18eed1d9200bc73081c506ba007c75e836b0889007e2b4865102b220fc344801e82cf056c393828905be0cbc16c81670b3235ac16c80411b8a3b24aa194fb029a3bb41c1836b1cc20fbc75e459982b60cbc746439d88120d220b3c5991b6a357c15a937082b71c9c14482df065e0b640ad84cd09920e740b3859986ee0ac417b82690082352a0b3cdb51abe059c67244778b92428a1cec32f073a056c2648e8a873b056c2668727073a35b423b94fb0dc6359223bd4fb1add0e760ad84cd09821c9c14482df05b20e1423b8d6f073a372a23bc15b099a130414482df05b21b8c6b28dbb073b0acc020839c87df15a401c865105b21c74783848a82cf05346b4415b82ce1c9c14486d509020b640ad851f008e0bdc9f9826d07060dac1bb8629063a0af4328848108ea09240a6814309ca079c1f782fd08ee0a1c02985991aca3b1c72e8eb9005e53a40ac926c8b331b8c7328d6f038a0a8451a44778b323a5a1f7ce170dc638220adc2bd05be19fc12482d907de0c7423b8db70cca0bf417f8dab028e352c017829902b511de3e28dbf08ee36ac1828dc888ef12049aa81470762352c2728dc308ee36ea3e2c3031b910fbe16c810305b2011c136862905ee0ddc1c18481029a050c0f384e5020a005414387c50a0e2e7c53b8c7307de359414c8e968f8b3a7417e8e0e8dab059c14482df065e0b646da832b0bab380c281c3051d2111de15093348657050c18e416785120b7c19782d902ce009c0178503065636d46af814d17760bf4701432b8a060b7c15982fd0655059e23b86650e4e0a2416f82d90a62059a2ccc6e31d49059e197828905be1c9c23b81670cca140c02a80bb051a19441248db51cfe0aac6d9859929d23a2a2ccc4750f7e1f2438d873b02aa021c0e081c51cae01140c983870dc63a4a0b3c6631d22199416c82a51b6e059c702447788ee1c9c14482df05b214c4197828d0ca247f42838e8a8ab71fe434a453185620a9474b8db70dc6011caa18ea48a07140c6b082a51abd140e15682b31cfd11de146865105120b7c33f8249065e0b6415e82fd05fe056c1958679103e1f042438501056636d4701803d029a488a195c2d91abe352c6a98167808e14920adc65108ea015c3e2881d103e208c80587f70e361f0439c93450ab653a41988489010e02140d2832b0daa140c2dc816702761d0c3a387dd02b614c42ea84770b311f1632886788e4f0a2419782d91d0a55240238727051a0ac415982a51d82359c76a8e99005e133402b866505fa382c05e81430202140419887bf0f92402c39d934507c6021a393c32f1d0a552402382890ca219fc12482d904d24fcc1a58ed51db6203472f954d1d820d9475d87270982381c3df875d05760cca393c69702b200e42b4865108ea2dd470387bf0f8a1d743fb874f0e4e0ccca6d867103021aeca8d8b9296eb1324769480da7e63b6c16c80471daa09a41be86e31d810a267558c131d52371c757880d065e3a0416c83771ada0ac475b83770ca2130413482f704d6002c007804b008236e4314862d1cb2358c2868eb30ad2381c3df900b0eba3ab475b8b7505323a54144839707564d5c7534b7596ea15f45bb4c139d56371c7578651101a13041978e81182635b4aa38eb69c0f00e48164c1398260e0c01c8e589b8f371c754832f1d02013c16c95471d6e550c7554dc7865e3a0402782d90cbe09c41bb8eaa94970564a6a480d865e3a0416c880d1ac6292c14682a505623acc74a8ea91b8e3abc32f804f04e255441a5804f0cbe12942b3840f06e63964753802b038a0564a6e94d50e99371e1978e8114963acc1528e95101a358c02b82b11d520a3416c802f099a371c1a586e31d6e4a6c1b98e591d4e07140ac808729aa1cd26e3c32f1d02292c1588eb31d5235b4aa84c1387060e1472c8eb71b8e40b2525ceb3065e3a0416c8a4b00964a6c1348eb706fa552a525c80d1ac60cbc74082d91ff23abc266802f1cb2381caa48db90a1a52643df900b1cc6003c6e3930f04d63adc31685691496304c756c3571d4e0d141cb83ab1d2a305602b8665053209f2609cc15182618449774a4b9cb2358c75481e7038a0d745254dc7870a371a731cff91d5e09a4aa18dc79d6e15a46e34e079ff23abc328804727e609a475b8569205a3aac6e3c36b06ee3a9c38e8ea8901b0cbc74082d9008237649c582b30cba197c75b8eaf073a55246dc836b07060ddc406439d829a398a197c2d905ba0b846dc832f1ac605341ce8ce5856a0c720eac06103aa02a21cec2dd1bc609546d99559073a00dc72c83871dc10e76aac834b04aa36cc16e832f1ac60b846dc86531bc60b646e387770f02402c3d79557053a0e742608ce50cf10e760a6803d1d620e7405583bd802a03f21cec2ad1d2a053401e80fd017e02f4703805923260e5c1cc839d1d4e3ab420c83bd045e1192758c14d007a398e7b280fc9b8f097c14e8eb299cb198433294751d290cbe16e82e11b72194c12a82d9005a0cbc6e38ef11b660a6c6728e631cb2011475894e909961f1c774877f020603f412f801d09f60d6c0cd851b0af23ada672c2551de2)) (q (ReplayFast.packedGroup 6 0x25dc6da893f0e0235bc103861112e654944818d8f089e24826dacd69111e25e42df895912f6452c6d9c80f0f76447a46ecd6912b223746d3c23d00b535a66b489789157418c35888ab108d35a64ac88b50ac211f440c880f0f7635a449f94ed12424e0c2e4897722e625ea6b4c959116a206440387fb100a3f5c2de847b12f6369c46e8db3122a36d449086d307ba50c48318d689b6b008400d907b16d208e40934db392b21acc86e915313921b344bb89210b9233826d3c97b12b2435c490914516f624526b7c20724b135b62de95289ad325dc6b1c6a719cb17246724d4b9bc63a12670c1bd27512fae2f785ae97d316ec8c1468d8cf6194c3468ff726652f966e78ddb05ba37b25f1d4bf0c392f7e17887c4979f012c1c18268978f19242668e06976f463c7ed4bb185ce4e2a592c0bd250a14423e6c0bd282e1442365c4ab090613bc36587cd0a5d2afe0d283e325ba42fc97f4a43831e44324e6d28d05a618e41a2490d845e17d4857490b834a01ec2e183db234a07323b1c4e909ca124481746bba06240e4054432f865e2faa2c9c5f50a350cbe1978bb10d762f3c2c99143178d1aee55f832f148616fca9180e48b270cbc5218abf17d603942c9844f01c9164e1ed951689b70694369919521921a6226cc6d3074502ce05986ba865f039426d832f17d63eb440787bb09b243945e344db89b20f745e344d9865e2fac7d688051fae136c5928abf22a62edc1fc81b120fa0cbc5f580e51f5a203c3dd84d889b70cbc5f58763139a3eb4401812b19c2136c5e38abf065e2fac8a28fd9176d136e1978beb0ec627348c68fac865f2fac3b189cd065e2f8ca50880520a6136c87d8abe89b7136c59281f5157d0cbe26d8b2517d20cbc5ef8abf17d61cac0c3818d02c61844246890d1216164c6b1933a8b271d8c4e68beb0a963f0c5f244db97d61d8c4e68be9157e136c5e781fb0b262f8c41fc83f2941164e5f58603065e2f7c39581632346352a26dcbeb0ec627345f48abf065e2f7c486890b0b26136c0b1818d030e2ddc5f1848d0c22352c4029053041e358e06891f12999352e40c8bea96ef037ca508fd5041d136e5f48b77088a136a5bbcbeb0ec6273455f81b1065e2f7c0c7872b1fba2f8c038855129424c4c988459381ca2fac3b189cd17d22afc30181b1065e2f7c1e78593031e1cac89a8be3088e154406f8b67021254722c9c44509b6076488044db97d61d8c4e68abf17d20cbc5ef872b17c6040c2a880df1be50cbe3b189cd17d651ec5f58abf065e2f1c87380e489b346bc5e7432f89b228b45bb8b2517d61d8c4e6880f0e92154c26d8071013a024c59281b10ec62734486890b065e3f7c084813c89b70fec0d887bd176e039422283e91ed513665f58763139a201c3e887fb0aa616ec2e4807d0cee136c26c84810b2643348b386a7176e33960c7858296ef1d8c55f821b047e2dda670d16d179d2dde401812b19c22ddc6728bc71f760392672cbeb07f6039489f8a2c96ef1d8c4e685c916ee07aa670cbeb100a414c8784c1382c642623b1c0e50ec62afa5d8cb252a562c9452180e503422ec44e64bf1821647925d8c3f327691d8e5f5876304722c949408bc71762114c8a49145176d1d8e08c8b2529fe206440787bb100a414c3018bcf213e058c89f8a2d0ec64e745e3950f21a52ec65e78bf117622f1a5f8cbcf164204ac4018819157d2ec655f8201089a180c3b18839227228b23b1c76317d217245d8939f0ebe414c11c812b100a2c94875858b20e11d8e486890b1f5a201440790530f76112c7de8bb7157e1d8c9478b2497630284a2f8163213e2afa5bbc1b503622f1c8368b2496eb440422047718d4e433a2edc7710e66176c87a4a3583ea15746d3821e907f3f5487d46d58c0e1b52406c5e90d091f161c2930e8f270694393d1b12136438a198c02f06611c76050823e8dab16d42b7468b8b7e42522eac5bf0b3306948d944998c221262298d0591641140e2859232883b18345d843ef88924232197c46316490cae20c836306850a26a55812882cf0124822415b865e0a2416f81671b6a056c0a185d482b70cbc14482df02ce36d40ad8e8900923a1467082d90a4a040c07e85190186110420e8e8682cf059c0ad828905be0b641f7832b1b823b1402395431dc61b8c76f432b87de059c144804f05b2550c1958ee51d8e1b8c773432b85b23fe4152865f2716013c138836b06960a34aa187930cfe0cac7308eed1d7a35ac7648e9f038a00ac0ac864f1496015c41387350e9a0204043817f0a9e1ac4345432b85b23fe432f938b009e09c41b5834b2a861e4c16f8531051a0cac6b286e31add0cae33284cf00ae4d0c40e882320161d7439c827d05760cac1cc8e5d06663b32195ceb90656396a1f7c16702b60b64aa48ed11d82197c7fc938b248a0a341528d671daa3a6433280571da6133c9a1881d1046402c39c827d07323aec1b88e5f06570714015808682cf056c14482df065e0b640b38e851da20ac47fc416782ce0cac6e08fcd1ff10cae1bb924505ee197c7e741679b6a140c70181671cfe0bfc748416785560caa0adc28905be0cbc393815b02ce3a341bb82b105ee37120b3c15b065e059c74640bb849202ec02a871a82cf059c017807102b61c9c328828905be0b646e28ec9008e550c77683ef0f260e0c31682f7051a) (q (ReplayFast.packedGroup 6 0x53ca441c461040e008400d88971105224e44987011ade17ec2de90eb101e1eec40390bd0ff611ec46688cf11a6247446bc3f32275234e7d98fe90395233e2cf90b0919b2584a79892691271c046b785fb0b7a43ac40390bd100a3f5ca318893245e2db4498489388c2081c010801b1126223644b888c91271c046b785fb0b7a43ac40387fb1196224c60d88829197118410380210036225e0d894ff12ed2206358870890d723a444788e7110221ac01180130036008449088cf0b7a180430e88070ff6235ca1288cd0da611ec1ee943120c61a9c48f486b8a96151c435938711b12206473888f00ee234c47486010b7a220446d861d100e42f400980230042006c44b8921119e4b1c0e586a702c6232a490c07728c6234a46fc45f0e020cd431d80212539232e30085bd11b618744028fd716da237c9e788cd100e42f43fd847b0026008c010801b0b06167c2d085c711b2187c46593af2236233c2238bd911ad236e23d847f0a96150c2a3886b11b6236444b92c311960fd4832923b11bd247e67288de913307d4110487d81463f722c3c4530b0d21a60b192468f270f6c22795168ecf180c898472782c61a9c47940798a8e489203bc07900ee223c3b38727116216f400980230042006c3e784490f2624fc43f47939f6a4e1c44c88690a964204a2d4727918a1d9c23d81fb0e4e1e4c304892f11220f74224938710fa119c3d9905321f608549eb89748f2707ec497889113020f74224938710fa119c3d9905321f602ac4ba47278f2611ec3938981123e24ba393c3f303f61c9c88281a512611e4e2e585c7124223144978bdb11221e4c4c049218026008c010801b124221fc3e7893fa99e2322490c819100a203c82987bb29da220c8d889268ecf248449f894d0b8e22c400980230042006c43f88b90bfa1d9c42f811d119125364a6887f0dba3384a0f8896929b16f440c88030256548c36e93a919c2067c8388880927f231436e81fb112224fc2e38981220a261a49fc3f319c2408c47349218ac211f4432491f916a53b40b187b524be160a48ac239036243da489c44914c523ce88a90c69163215c40c48658b964e0a03cc077111e01e4458896f03f62064401812b10ca2364226934690cb25bc40c880f0f7653b448f86dd037a118c4b886f9089650aa03cc88f00ee01e42a385bb0c46215e407878d8f7646ba07fc2bb1e9901e603b847b00f225d407f8987118a1be40fd867312121e3442b882f8f461f9622593c08f1b11ec23f90c70d6240344c0467381f2147a07fc88f095601dc43e8549021e46bc3d887b50f461f743e8852f229a177c2ee88f708964f0418b8908815718449c64079911e01dc2a0807910fa03fc05584cd021e11ec010801b024e392a055c88f0a8203fc43e847b0026008400d86730156049c0878d588ce7150425583c50b821f843f287d10f7613542418981011653b449743c58a8213bc25588fa81ff150443e85010026008446280ff01be37fa03fc67700fa368a03cc31b11ee19dc2a085c10956158423e80790fc21fec3e890bd232e134c30f892f0906224403f898080f3150427784ab0a5e042403c8981078a24bca768fe511fd0f1604588910f1a36dc473408b8ac211f403fc5c9270501e633b808b130d01de4b285bd111e01fc43b854b00ee23cc6b4861d101e1d241e2807911190f1603f887700ee23cc44789650b7a152c6b4861d100e1f448a6894d08f611f42e584e0815f1ac483183c5218d01fe4b28077111e11ec339882f129a151c03f896d0c024c844029073222646fc8b9897b122501fe479894d0cee004c00d888d015e08f403f8d6a905f19cc46b93872a5519ce4798673129a4e1c44683f5129a16f423d847d12da18048b989610b8e138c03891bf1fd2469a339c8f30a8e19dc4b686012642201440390730ff61f4488988ff17d2244c48e807f111a22bc11c91b5218e1ac44b04077911e20bc43b8077111a259423d92c3129a151c2de86731ad21872339c47b258625342a3867311ae06c4050880520e625b430088af2226431c48986b10f7a2582339c5bd0c46200c0958473822a492203bc82f10ee223c49f896508f64b0c4a68547122a255423d92c3129a151c490847b258625342b3886508e625b445785ff0a8e4c8440290732226201c85e87d710061be4339866f0b8a07ec8df89fb0dc61b84354858f00ed245623d847f115e25b48378915100a1844829851d01a24a0a49fc82f10ee223c23d92c3129a25942e2893f0a8e12ac23d931f100a201c82990730fa2134c457896d0c06431c37c87db25061c3435381630a1a16143088954927f253449f89649b6f118ca694db58e1641cc8db482f92ca223c2a58d69105e3ed44a6896d264220148399113122622bc23d90c722e625ee3538ce512c120be0968d69111e152c23d847d111a461c4bd880700e201ec3fd894d09ce171c4b0896d212220ba6b4c603115d25ee446888f0a9604b48c38807217a1a64417c91d111a008400d8127105e235c2318979837a090c11a407980f2071a4bbc127046d25ce06e916892b316cc8f3493f8a8e2486457891592c217f40fd817320aa41ba481d503296123761e890ba8ecf42843b391b11f5a231245ac5c529da455c949488f9ad2223c4bc85bf12b225ec8a5880520e6414c46e83f3116a4f3ca8b9065122a) (ReplayFast.packedGroup 6 0x1432a84a11a35001613983cf0b4a169c1e48d09073200140ac832d0e52102402c904b199119562b1856508320dbc1a344a18caa142468941958abe159401f81948103009c0268d1100761dfc39c877720162564147855f194a015c2508941010233540e08d0d032e0db4684839904fa199c68c44a1825e332449e8ce2809b25c4659828f1a261284021804d194a335402b8135128112863c087af0bda157c2f28d150cca19e42608521094125c63c087af051e25c468a49758dc6346a4b8c55f0092199433c84c10dc6478468d4027804e25be3298d16804f4bdc013896d805a00dc6528cd512ab2554671496186960d34a368d0892b3343c1838d188ac300f42b08565017a429a4aac55f0aca06560eb8194929b157c2b293fe929333640e28caa928f166c2fc4941852200b41ac81c526ba4bda217c487085e155249fca4b0e6924f61148149047d24ee331802d053e133c96a8fa092630a7491949278a1a3502492c3f107ba2c4a491c50b1a852486845916c923f07d49cb45358b4614d42fc491d818e049242cc34b1e360e841d48400874321641d08e6706b639ea12ccfb71905021e016825926b2021a48cc6672081109e36e846484bb143412e4425884e109248bc2072395243e35894668b2304248e14489899a1222295c5910a552426017932891f315448ed48a18c0e228212ec03b04b916c6014934a85db0bb42d846738b6619ca0e5c5c5039514be305852e91ef086c11e48eb87ae4a9a474c1512969239e2ff8958911f1594447448b8cb2122a199c35706650cae1d4832a8b7316e488448df89fa4582154c0410551236e30194c491b34e1400948cb9fc218cc7fd48b9834a4f82454c47524dd1b962e286e4914b185ca1648a18b6e441a449c5c122cd22460c79460911f169c9c7488d814a13a2442c7e720ad122e01d848a90ff1544a60486fa4a62092435c1f525d920ee0d88d81022d1f8601e8bba8fbf0714043425d8cb242dc12e47cf902a078c203473180960df4134463f81d64a8c4fa40eb8066142c09880ea8c773c3414c8ef48c5f0bfc1838f3e8937184424d45b186ee09ac134862b001a0b52119d39b0465161e32993328a5f15149e8423384660814167447d96ba1ac45b0421196aa1ac45a841738c064dfa03bd0d10b5a42c2011c60303f6008ca3e8b3c804754b403b89e114b607ec301844b235e1ee453190a101be20940118c43187e436c623407794b607ec3018923124a01dc59e844d107211ac40c8803100a04ac829907127f2427c10a81a7035202d401887250e9e0fa40bf40778c0606c411c844b00ee0f3c87b8c3f0b7620f203bc60308d635e43d985bb20a630fc84f81632025008e301844b004635e423585bb0f661ee461f90532142427c31081630a96404c4f040238362180c1e791af0f661ee482990a1213e43ac310932302c616c42a58c3f03da028c4f0401b8c12036c0bc82108027004c447817300362064401812b03ea008c0d5807708f6247203bd46300ed11ee08a94968047223c0b9801308f6006e0b9801b0436369c4b2401b82e6004c03b896521ae11f44974013918a01dc0b980130046008400d88c9115e44bca3187ce88fb4514045891719fa260223dc115298501de0b98077111e14bc08c89390436251c11e88a91032200c0958fbb1232158423e93830b9611ea297c077127205cc447886f128e152c2c3447b9276151c301811508a64dfa0b9c07702e618ec4a341738c76231443f8891130e11ec4c086b102e62db43f98fd70e62211c41d896488f718ec43f886b08f624bc44883e3034a1b4c4c388c5040e2594890891708c21c046b78611089e53cc4ba87b10f661e6c82990730746549418f8909087210c223dc63b130e231443f889110d6081c447863f0c5e11745b481090a5e11ec46f86c28a5f004c01188df032511ee307847b0b0616142e3861112de25d4255854109de14bc3ef87e120a641cc3fd90bd2a4a187c48488f720b6545448b487f90d6232c31d8077128d1b8636981a50fe919ce0b991648c7721ac03b888f08f611f443f89390c76221433986e100e222344a085c709cd223643f8077127222144478673111a16f403b83f3112643ac40387fb08fa50c4a56860512321b340de90271282462c45448938c0622a2370c8a907e616f423d86031032469c403816302e61fec85e89411b0e171ca3b86048ce724e4442893b0a8e235c98f463b90d601dc43f88a9127219cc47c863b00420b5440c880f0f762014839807729e624640458893128208e40ad8881129119ce43f8077111e24e44548819100e1f444028fd708f6158423e86e107ba24649c1808b0b96250449d84ab145e24f433988938042006c0938db68dc321fc03b88a91032201c3fd81b10b7a1b8437585890d9a4ea42e5893b0cee0c5c47546e190fe01dc4548819100e1fec0d885bd0dc21bbc36693a90b922504446c6b112911b8635386e1111a243c3598948911b206440387fb08f633944a090631291220ea9a92cc90ff1c046b785fb0b7a11ec87588070ff642f44419463111a233c45788c9114a234ca12943110fe358c450488d8e0235bc2fd85bd21d6518c44188070ff6004c0118021003622bc46488a51f6222e2441c7012432224c4418461040e008400d888d0e0235bc2fd85bd119b43ac44bc80f0f76)))) (q (q (ReplayFast.packedGroup 6 0x14c438087c508a6452463847c5880206d436e840d0a6207d41e78701087e1bcc2f7844d2892119c3d887a303e2104c3bfc31f0efe0ec417e83051e6d1dfe1e687cf1d9d14c6118840d0e022d24225914916c10f9e0f181d920a108c62fb823107ce06f423182370caa1c041f384630bee06f411b85310dba103421f86fd0bd21dfc1fd83cb078e35dca04800f28b21f142e492d914d51f1636282a507411dfe36e86fd0e021dfc1e583c700ce0a1c6bb94090c52003c13788fd07411dfe1e7913c8a6314c4380844b18e114c6206823107ce14c423185f7037a1d7611b86558292090a298c463037a1b742f78531078e0f340f183fb102914c63808c710de60c7c0f887a513d90f9e38a8701081a10fc1f387010dfa0d0c1f78c4f089645221f3c701081a30bc8738c7084631c0421f85f7245a08c461783d10bee48b437f87011d823b641f3822f1c1606c418483ff05563a621f3d4b31d560bfc74c82ab26a908c638086fd0bee48b41a1840d087e14c475d832107ce1c5411843e7833e06c452f83e7224514c638086fd0bee48b41a1843f1d760c84627440d8e0210fc37e8ae90caa0d0c56d83211ec614c454b8ebb08920c847ae82291c6e0c14943840d0caf1e8c3d845318e022ba419084490de6080420885310f5519561f4870115d2112c21f86ff0bde1c547c38f690ac23cbc1d58f5d0caa0b44a598db71c7a2a5c0858319135919562258f4905760cbc18b87cf0815158618482ff1c7a52cc7a4451d853e3bda250c02b1081127e2b2944286ef1134424435f86423d62026c04d124e35121adc65329c61a3a196c3f903d909f669d8d270dc634fa040c0811a8d097666f8d490ad2350a0e2c3f307ba28ea040cd490dc634ca02cc6e31a75013628489228023157c2b285a70b3653da002c00519f200440028cf9009a01643e28d0c80b30164652800519f2013494d8cd500560a3415282b119fe342c68a80570cca020468884cd0fbe1cd4805827d072e0e642218d088103015c0028cf925363354015855f201e4224260834b06e61f7c49f8d08809b001467c8d1b01020714158804c838b001467c8d1b0e6201360268d0a8103345466a800519f2013468582b11ff234442b48059194a00ac2af85a30b3613342738bdd010207040e28cb3008e09a468b834b06ca007c68441c58abe2f742f685e501a2071428e8c90838b039c57d40818b46166c02c84e7194a344426685ed0abe17944c98ce3029e32cc689851d0a12324202cc00519f200440408d0b000a33e49c5865d00b102060028cf9010237641bb8d0c8103001467c801185e23432002c00504ba3352002cce3038a00dc68a864d0022001468581df056a054405884c1065a33fc149866525aa0202196c01102a2001468581df056a17c42d3934d04820ec411b41c5838a338c0028d0b0022077c0a3805f0b360ad4a6f80b120ce049a0e2c0051a16004402f80430389060e326829303050976008803f12a9065626080b08023329468a80111a2a344c12e8ca5005a0a7c04087810f5e19340028d0b0266332468b9343032909760028d0b194a00b4326829f01021dfc39c87810f5e344c267808500aa015c664819599fe0aac7f086610cf1020604082d912de3e82040cd150102065468941c591d2338a0cacd171a3219ec12e81950cae17bc2d28719065a34340e287770f021fe43d786950a8e19e2196c0051a160a34149829f19fe3294195c3b1269909763318d18838b001468594d913ea33546598379004d020668b8195010234340028d0b1a2a195c12285ef0bda158c2af85a30b4a179468c87191a2614dc33d8663065634241aa869704ba1fdc3e5877710660714659852105c2142c5f0425d8d6225fa0e2cd13032a195c34a85291992050c288831d00160a344b6825e8103345c68a8985000a342c6868195065e0b846598081184a0d8c684837919aa00dc34b8c8f0cae09142f785ed0b46169468c87191a2614dc33d8663088e327c3fb84690a521ddc3d894d70f220a4c18641959a36001468590c11a19060e332867881030d2c1af802719a900160028d0c8023133c6894005800a0654040400599c6001467f801105ea053c1e785a70b360c7415681ed048500460408011000a33fc65980330306329414d8d1529ae1dfc39c819519aa07142d88cc919c624f412e836f12e909761e785ef0b4a169c1e38efa832b097468a418383060a7468a41839966338c0ca8cd506b634540028cff1a320ab401980110abe1934a6b877d0f021d3c3978d1705c219ec196868f17320fcc06f818286b7338c0a88d191966157c4d48d151a2e0cb6019801129ae1e043d7872f0cc619342af82e10cf619e434784c10dc614042418d1b093e344212ec38712e902062af86c500b3346c026c6e31a2900461a5835906b60d3466a8d1b1a12345414e802719661594812832d1a2200446524027808a503a008cd171a2a1334170825c800b0f3c1398959000a0d2c1a68961111e343420c8d08800b25bc00283991a1225642b183970aca0d2420c8d0c800b001465980270eee402c1478d0d0be217bc2f28d150cca464c9a2805300b2329466480bd0ac2050409382f516f20042002c027009a344401d877f0eee1d748058959051e09140028080865b157c2b2803f06ea066a002cd0d19c611d43e3819519aa) (q (ReplayFast.packedGroup 6 0x25de22793b2917342f445c8163039525d61ee8a470ddd18fe170863e92e3541c4b8845508b62d0a4b8d0ff166d25be4b789711e060b7c6e9497185c20b746ef496f9bfa3c7416d8f5692db2f9416f82e11dfd08c6224823092c30ff4a8f49598d9a1c62428c201089a21424aac60f23a9245e230891692830dcc9f2493f8ca200d42434927818e049a491c9231fd628ca491cfeb19e923a6326829f1f41223e0a1851090ab184458843b3876616ba289c5df0bc2549c28948258d7e42aa40ac1fb0c1e524c863440b88163aea3efcbbb001614423e7c00b24251f1e0fd900522d91d869de90c68a3b14746be47138b661d822b0c3e52569143e00691fa823b1c4c2b087c703f6047428787df102a17241f288050f9d205637988148fbf1bf40fd860f0de617a440a840d02c61f7a287c7130ac21f1c0fd860f023a1bcc28788250fbf1f7c109450f823a1c4c2b087c703f629248828c0d0e0210fc30786f30bd2303c3e79061100a201c1f287fb0fa242f42e38c070e0e2dcc18d824313a23b54371850e904b05c45b28a72902b4eac40a91bf181d205640a85b710a920565b28c8a8ea31d4448147df8ed2218488947cfa356303a3e3c561023a1c043798bfb16ca31623e2d1f50ebd1e362de86b325b627223a8c1d91e350d7e1ea835e8e271c4c08e8af28e27158408e870115ba3edc562450f8b7e143c03d85532a7515862b0811d15e915863a88561023a1bf438085e9191e180c62d81fb0e2653e440c47518ea2158408e8c8f0e02180c95a905316c6316a3a8c11d14e91c4e2068c8d02f61b1421f93ab1cf51b0e3018efc8ac304746084531924207c21f3c00f015907c63018824823b1c540f8811d159630941f38b330e02301461286f30e26435c40c89b317f1122e2df83db089235e21f3c701180a07ec3798819101e1eeca7694fd17f108c61ee9134823b14c408e870103e210fc24583e704621194767870103e210fc08e848b0a620f9c11884651f0e17cc11f846d02921ec47c0853b1c7a04ac2948bff17e62c8459642318c1e1c0424586ff0bee1bcc0d887151f0e08dc2b08f2f08da4d543d98f83046241cc3e786e30e1514c608e870103e210fca4084030f9e122e225844f17d904761f385f7023a48b423186dd0e0207c421f86fd0de617a42458531081a1b143618c0328a6112c7c446c3a0c22064358880f0f1a3002245c5f7023a48b40de84630eb90f9e38081f115862b24122c857235504760f88245023a11b43dc90a123562b2208ec3e70c1e09141cb81f10de6122c82987a520e627a408e870b0d86070484f92830dcb0564018875129b51b0e6d38a2107e6545c598448b848a27b21f3c70103e21bf437985e907cd091638081f104890f9e5618b291806016c93d9061047a058c358840d18010916229844b165108c67c3856105563cba0f8c23107ce07c4380843f0dfa1bcc2f483e90d6611ac3d990732222181c30787cf048a07640f190510fbd0916380843f03e20f9c1f487cf0de611ac3d990732222182c30386b30e121ed43fd86fd080e0a3438a86b307d216243238f891f0e1b0c9e5867b0cc6196c7888f7f048a11d424587bf0f8e1fdc41186cf0cf2170486e451d8a3a3cca1ffc08d03d108c61f38701087e08c21f3c1f10bee0f9c3e2922d07fe1c0402d8a891f6e2a521ffc45303e2183c38086e502c617dc1f387c5245a0ffc379881510831acc888885f10ba1d6c3fd920e902b289435988f28dcb17dc1f387c5245a0ffc380843f1cbe20540b884530dc920562fb83e70f8a48b4380805b08962a223e2c3e70f8a0ffc0de84470bee1d723e5c44b15611f161ff823c8dcb1c042258a2487ff0f9c36e844703e21c0421f86fd0de617a41ff85310d6610343628e7b0dca0f3c3e587df0c1e2d943e28c6c8fbf418458547cb8e021bcc303885302f62b9c3e2d3b122251b961f48f728a6306d4a0481d9078d0ffe22983e707fe17dc91681f10e022a2430785f7245a1c04379911110be428440c8b4687ff17dc1f3922d0e0210fc37e85e9089a0ffca04840d0d8a2d7c76d440d8b9241421ffc44d0bee0f9c91681b50dba111c380843f0bde17a41e383cd07f60ffc76d86c50b9220521ffc6a716be4a2c2e4900721450f9e22583e687df0d5c7b943e7889e07c438086f316ca30b21f2c60f0de617a48299073042646b438542318e2a3b3a0f8c7150e0208c42f486fd087e10341f2853103e22d240fa8cfd07fe3b3c63783e714d107c638082310bd21bf421f840d07ca14c40f8834307de100c5a08cfd1d9e0f9c62641f184620f940f883fb0e0210fc298823d1d9d0ffe0b886e487cb1c5438082310a6210fc20683e503e21bf437f83fe8a63114c2258b4887ff3e1c2b08f2f054a3c441ac834d1cee50247ae43e58e0217cc1f281f508a651243e583fe87cb1c043798b4903f61f120f8c231081a1c0421f86f303e214c45a48b1b03f60f943e2cf7108963da47608467127a1ec43e28e388a6307d429847cf8e2a3da2298c53128e21f2e22686f32892119c3d88f710f8b1e8c3bfc305082514c638085f31722114c1f2944907ff042408a853b18d507c62068701079e14c43e281f114d2114c81a92ac83e31f141ff86dd081a14c40fa83cf0e0210fc37985ef089a512423387b102561e8c83881f10826067c3bf47c5881a) (ReplayFast.packedGroup 6 0x17d421848b1a0e6414ca92485783f6023a119c23302b506060c0823110ad195e32b93c090af2bc42de8b0d0917215c8a542318462122c490818112b622c430180e5191a118c36e8b3d135246ac7ea8cf492b7060445881810916248411882d9036207ec301895b12be118c36e8c8d1a161be48d591bf0d520fe48958803100a0f2c18f87a320e61054386867f14d2198418b87191fc25342597c5d90df643540d684ad0fe908c60c08023165e08c40fd8023191a039422a89ff0f5753ac3d54b2f8302008c118818109160b6401181c103f6180c64686f911d620648df8803100a1abc3d1905320e61f6c10a870d006211543a9c413082219fc3a994dc92432c040c0848b081234240da892108822cbc1fc88b103f6180c64680e5237e2064353880520a633d410a8213135203440b1887d072a403c28f4b2f83f6180c685844b165e20e48d74d0b981a3edc6464921863226a4458892116a13426011823116a2521c6464cff80be4f7a490c9211031082e1058b2097ff0aec5ff4cf583f64bb262ec459189b200c40287a320a641cc372448b891606045808c4d0b7e548c62e8189100604ac874880520a61e8c36e81fb0c062d440de8463191a085410986f9237e03440b186a719ea0fdc1e3831f082a0aec67cc31701c933d664686f90812147c670844101ca3fe415d94010725338618c8c9b848654da633c64f0df207ec4ff89e90826536c161926098bb1b0c2df9523181931361cb860314e2112c94a90eb14fb200c40287a320a641cc3728a7c987f0b0486a4bf5a1265372245c18100462d142458189100a41cc40187a30f3606940fd860312b6257c22a92c707c61b4c1d383a304f60ca464686f913fe1c3420982c314d12d161188a70940327fc32b91ae898f047c522422588aa2802011c023186d06060c08ae528c62bc456b844f07ba11bc3dc90a123562c320c0c22503022c0462b84c7168a06c440c8805101e414c3dd90e718561b742318b3d135244fc5c68bf513660c5c5e54bf58aa6152c62e90db18cd2cf611c91d9208d131e62b845303ea180c40c8839100644e409584c7171908960c08b01044a518c59e4b85a09250c259ecbf51936439c59e8c4d03624404a7f8461235654d44d488050212414c89f8b85062e2f0c06e9531041e154c0b19279187d326e5fa8603186e2d4410381b10e0253fc23089a925d6220c40c8109100a201c82987fb19360c5c07280dd2a3a083c2a9816324f231da64dc9a9173223fc13a8c7721b632142a58f31193310e418e4bf597ea439c62691ab290644ea597d149165d2b1e227827507b2516c3d887b90f3642848aa90ea844b060458094630449131e51f831b135108962638ac703ea086c30184531072089440c913900b6200c5c2927b047e04ac1fe80a102c611ec8f1926697eb30dc606878d1919131e563948f098d2b1e8708c36898f4a045fa41818302131ca318ae4898f2b1c62b8819101e1eec0ff84c6958f518c0c048bb991a4f3c60648b791ae0622374c5bf16a206848f28119021626a2345c8052809131e0c0946314c906063458ac7030230ac572879318ad06060c08ad70312203c3dd8c3703ff0fcc238418183022c3457885bf2296203c3dd83db21c907f6079919083031e4c0c08461040e1c040e6d2eb0e02081c0e6831b0e32090c91041cd8312201c85e83e3258e4ddc20285d504ea26a474b8149249906060d285bf0696326445b88bb161a2bc4549914b07b61144263880322ee07343ba812b005607f40ff86e9030201548494c998312200c09591d10f262d42563ca1714b6439c5384a4d88da53ac3dc468b8d162b1c586878d15ad1a2e526868b189a4f3c5fa468b8312201c85e868b0f26303263fd2cb100529365268a7d0f1a296a631c44f0745310e06e820e9037080422c881b21d12c0664d8c9918fe2c0440c880520e6414c40187a31886318c1188ce119c7112c3724ce198fe0fcc64c85bd1886318c3a58b0098872c0464c8c7f21ce518c62149ed814627b2372c1fb13d2183c86387db250645ec37247598a5e1d64a2a4cd59f323c541708df497cb0a4c6bd453580d2168c2fc85352a1925b618d8cb312da0c6408f853b1b6e492c5f28885080e3c9479e82ff1ee133262a6931e996708e43c34ca585be36425f2cd510a7925b608f87d508c210fa16dc96d1e8e2f9416d8f0e8f0f047c29d853d0bea1e1a648c5eb086931be369919c98d709d41cf4c47801600540824c2f80ae199495d4c1b8b3a167c3364c0586764072600c0c105a92ffe0ad8eb497f3047c29d4be9859e4e6c065822e97c313dc9924bd58c062f525eec01d001e03f25eacbd504292d8e32e924486870d0c1a08639003a0b525afc62923f12d266af82931ac1125e24b84e4965b35fc9a749c39692270c862904d1659270e4e18b499d823aec1a68351069e3b6c74283891cbd2cce21692af08652cb67608e8506b2397a4e1cb2d13863f040078940965b012ca04862d04dd1eb60fd87ac95f706cc9724a698c9e3ff252fc82b0d1d292e02b8a2f8cca43523a9c68f0e5e1d4a510c4a30b0527b62e590169367180c976846d2a6207cc4d949e1900e1fec4028fd70b7640ac26686e6920319dc48090cc8cfb1bdc33e870c93670424899499383da079c0d8823e930f2014a5049818c1e42724bdc701086d))) (q (ReplayFast.packedGroup 6 0x263a50fc819100a414c401812b0c06287c67a945d14491ba6a3186e8943f1f9ca9f8a1e932b1d545188a288eab1d74374c6e9132a1ba440c88030256439c3aa8a22932b297486b8a288dd31ba43018819101e1eec6b78a528dd31f9c520899517b62974227846f1ade1ecc53390530dd2195a3f3ca310fcd1d560fa821b147e1d52518c21b1b4d28ae18c8a308fcf1f9c52783971cb2206440188050f46414c839875d1456392c5124e598eba28a272bc7b10f661e8c829907302ae338a725d17319c5293e3f38319149d385e0d683a6949f293c1a582d91c2e38f63018819101e1eec529ca530b7a20f270bc99514fe299c5ed8a5d0c1e07ec37c94ed0da611243d887b311561e8c829907321f61d4e3ed9283218e1c3401886af0ea5293ea408a4f1032203c3dd846b14a7112ca798a52949f29fc5338a5d0f4e293a3f3c3190fce518c21c8a3184860c5c7f58d6a8fcf0c5c12187e7080e385ca31844f1462113c89f8a5c9c2f11ac76187b908c2428440c8a289c0f295c2418a58892f026c24b4dff87ba4b42593c44f164d37f61ee949493af275c4c64de389da3f42523c6d307ba291c3754ddf94c646e42364dd9a51210ca6e9c46b1fca52b241dc239107521be2a9886e9b9f23647aa40f381e6400a687c2391a1d372e32393528913192c244463f816a18fa075c2e101d5372614c934292fb1c044be48e9805a23a249fc50d127d1f860a087e08e3f019c38f449b8b92126a6e3c4811d1d136e2e284da838717040e148d38b8a234a6e2c1532a01035601480d49b8715148c040eb816a03aa6e0c0711df121ae307886a8f4f11243d343878e560e1c2be46d98b521b649014dbf9e4a3dc41848e38865b06d419649af87ba0fa4593498188a626ba420c3f30d6621040b885e112aa260442386049b730cec8bf4209830e08226d1c8250c85364611c81b1210e202c2e4818f219e0ffc1b4917e9b1f04b4293854b021e04a47074d7b859213f225cc6df097135e627d872b091a061ca664a2188c217242228917000e42c4998924b018e0b4c00781871ab218ac9fd9161144135a62778d6887ff06c411c908707fd35de2af8535104a49fa32bc1fb0cae11ba40bcf25102e3cf26b7c24300ed127635f849d19c935ae2028ec08f5b183c3d64d5f9ad626a260ccd5f183135ae41f82309ad315048f64d638d12039c865929f0bbe50fa51ac55d20a62014a0284530b1628d224dc18d09351a2e2ae8a3520a6162c3454d6196ba435c6254d5f87b640da35dc55f0d753566a648fbe9aa3414c839905d21f52ddea508b77107e351440281630bc2120483994770e15351606f94a1107e20142ef87d71f51350622588489a371a9c8564d19a1065282404c10f1011345e24a8582898717ac0f984c29a2b120426b4d138926160a688ced91d320c2470547278e561c9c2be46cb846232822dac5b50a821b2a434c869026d343e1fe80a122d530ae30b923891f7152c47d4bab98560e324fec453107922a62e594688e3b1c74a2f470f8e220f2a36ac0e713f91ae61708dbc8b33179429045718d4e21220fbcb450e5905ee35c83d102f6182422792870b321ecc5d581f720a63f5c3878279041e15c436a86511151000695b80009a1b153c03e93108e671c8439181ad095e1cca685c11f2721342638883c89887058c6214c2ba2de0e2a388c5af1afe53c22dcc6090e22473c2dc4b4582f62d12350c6a10b5d2eae3d887b30f363f5ca994b458d72255253ec2392a6d29ee37c822492c3062c4b04a65837a118c36e898d06ce0f3252dc44f03991d7636e8463037a1c642fb875d2459195603b865512fd275e1b183cc931b1b74231938092ff25fc858498b8872001a4bfc4610b5a2d9a4bec461040e10da485d075229522de0d888b7079522ee22589d6916f48646db85ef1afe3f823cbc5f1045d1e4e0bd92be8eab26347dd898a8b3345f48c29286839b0f6c8d29292830307340c0859914f6206440787bb28c653cc52d4599839a06042cc88b7039a518c62545998f2610242cc89a90da6069422783f308d61ec43cd83a704ea0c6c5d545998b8a0fcc22781a50da6242c2378977288e1ec43da879b0ff642f41d393ad2526166413d86490f2e0cca0e6c181039a29942258a7b168a29f440c41cd83020fcc3aa89a908e21ec43d987b90f46414c83990a1103231b4650897d03f6112c3ed90c70c1e1be489390fb03991d561f98755227a31b23eac11f0fa91d562e283f3089607ec3a58ca114020c645f346e98ba233d20e6c97f0e1906065388181191608f43744181991606043aa84610e02081c5388c8d117646ac40288b101ca363c0e68c368eab29c462b81fb0b8a323447c86f921964a844d446e1821e185c2e292ab0a9212ac3aa87dd25be1b823cbd2e70f2d25fe0b28c669083183c0b8884092fb25f44bf8c6d116a32825a2ca7b168a299259ec0df01b61abc3d1905320e61f6c3a9870c84ff08e49cf859d28ae0fec05081b5210e09fc0c2811725e200941dd8a2f823601ba489c1fb1225220e2308882916b1b4c0d2860f07e607ec37c90d3089222d487987b10f661ed40b7816506521e6c3d1905320e61fec85e83a708264a0c863870d232a1a6402b80b70d5e19fc51740239856008c62544fd89fa1a124afd2170ebd2486490853692b7037c43f49218be6) (q (ReplayFast.packedGroup 6 0x81c0d887190b3e1b344b08bbb082e0e0c4f186cb07ba379a1c1c20708c21c048a182d907fa1c642cf86cd082e220c0d8896117764bac36a83dd189e183c3aa83830e8737e41838dd6870724bc0d8896107fa1c0423082072a221bc43a1897d018e009402f81ed07060ada3a1c92f07fa04240d8836b06da0adc93c80710126310409b80250e861d1409087dd20a631247e885df25d91d563078ddf0dc637ea36ac4611baa379c1838dee882f037420b8a0313c61b2c1ee94f31ed23dd43da82e10ff63c2c831838526ea42b44d446cb889e278a1f7c01b0dd21b2c08e82d90df6486408e83ee882f037436a43ef882e03741f782ab0562105c06e83ef0d7e11c43d99053041e1d54601928318491d5620b80dd05b210ec3aa82d917ba4d9c1a08d4b0ea2078c3a986c48eab0b646eb8dd11bf23774184835327360d0c71b475382061844982441793a6105c4f143ef8d7e0b6421d8de517ba4d9c1a08f3d1eb24c1c6f282d908e23dbc3d982dd20a63c241078b6307dd1bee08e81b1040e11844418445086642c448b924b0b3e16942d493311f96356486c8a210c251b2e00d862f85b20c721b1d013030e40ba161c36322fd006e00d82c30dd2206440787bb235e0e7c317846322560ce41fc81b10dba0f2c12b8819100a41cc30186cb05020c5c19792190de6022c9398bca8d97118c1cf83f90dba206440290730c0622dc2e4913f17222e3493986918de6486233ac67700fa0a8a317d0e71772439c89f831716f90e7e40c880f0f7646bc08e92191032203c3dd90e72a822fb2188c6a721f90b0ea31801b0dd20b0ca7f8819101e1eec89f94f3136e0c5c4e342c3858606c4a7f88830212439c40c880f0f7644fc236895b06220cbc5168bbf073e1a9c3588bc30a231844867439f9032203c3a487bb10061f74402906112aa17740b19279177a154c993948b17820c4e2ce90d88623206440787bb08e20f3c89f82070e021184975880520e6414c0d8898b08720c4418b8b8886230c4435386b1046217240c78ce5215a07b41ca8b83014e4042188c60320c21c242f086f7042a48cc1738ef7060e3c62161c819101e1eec87382c32a822eba161d0e7062e206440787bb227e55045b840239ed23b041148e388037006ca3182c30dd20e5c01183170621022e37f85e9011617240c78da286230fe4231901b063e263436e8a7d116e167418992191b6e17a437985f300ce042429b81270a22400c188431388da11c41f8844b171d0c463d887b70f461d1c18881fb08961042188c9eb18d2454463242c38036021e08e921880472f341978e57235d006e374801b0472021c0d882c3185a2f140118c4f08961ba472b846b079e51948fb8a4302c6186c6254023985a07ec495892f036208e48438bf7222e008c405831508010b0e374801b010e0b0c18894ed0f6641cc82987b108920d2c1ee86d30dd208e418c87a303f611041978ced19d2183c37c928314a21d4a188c31917990b0e1ee8239087e20dc760401b810e006a106c6fb0586104a00dc62f07ba0c441a586d300362f344e5844f03f653b43d887b30f46414c83990fb0ea60cba00dc6d306220d2c22794f30f621ecc3cd87a320a641cc3f3801b13d621e443d8a03115627a43ed92830ea60c9c01880d917e9006e18b844f0da653cc3d8879b0fce1ed43fd87b320e6414c3d1879106961ba410681fb21f61d4c4c18985175a327413a88ff22aa0e7c64b8a4712ea0c9c19490db0d4e19c433a8c9f0afa043c3658313061a006c3488c3e8ea707ec30786f911561d4a106d4f30f6a1fec3d8879b089e1b4c6388b8f20c609d447f8c6d22aa317c2e4818f148e1cac3538c65215608342f3916118d10c4635f8311178a2f345da87a7065d1afe1f483dd17ed0c46188862f985a46bc72b8c4e86231b4c1888c2513a6300c22794f30c1e1be445581fb0f621ecc4898b3d10910c4618b8310882f27ac3d38a02862310fc20089c3089e3da41148f711c720c241828816810f1ba4a7f8086841b113c369810f22a2370c3a18595082d021e043831108e20f741064311a8ca11c2043c08707ba5194106c3171789021e37481b108c22d9c3da87fb0f6641cc3d88087051a0c5c5e28905120e272c22786d3065e418c3078be7057217245da896107fa1ef40c785251a5639cc69482b31bce3c2c06d820d01be3dd433e835a85731ed43fd87b320e61ec43cd86b32222509438485890dee1bd42e091550c8e19947e441f7a15a4042043c31d0dd206c42308b670f6e1d1c3da87fb040e021c62789e3170e1c040fb8bf713160b2485889e3125624bc0d8859f0d9a43bc8318c4b031e35dc35f86110b0631142498d0d188107de30787b50ff61ecc0fb86b3189625546a88c1f02c631143958c40810f1ba40d8846116ce4d543d8879b0f221b4c22787e703622d9c0848da50c5e10040ef834b131610e46c982b905ce0bac79783111f0a3c446f882750cf6021c9198f810a9e2712317cf691e4e0ba43178f768dd31d54374823d131e046489f831b1439263e3aa823d0dd2046451447558eba1d523f3c2791c2d1d5632a8e3d0caa1d5453381fb14ba11245ed84690f621e8c4ff8a7e8eab1d541cb87e714822064402907320a6200c3d19463065e392c51e47558fce29048738a3a8dd31d544ca86e91032203c3dd8a1f235e) (ReplayFast.packedGroup 6 0x564a6d82c102de1e5439481a31b0e01d418b8b86873f006c2e283f30da60694a7684490f621ed43cd87fb217a0e9c97080d90d320a6418b801b11ea22d45d642b985720e0e40c880f0f7607fc00d42b9803607040bb82b9185a10e451542b982ee006c18b81c1080a069436983f329e6113c3d887b50f3622e41d38439070505de00d817717ee21046274177803617140e08c1902ee05c452d41778382300c32a8b3081b31b4c1ee86ee80370ae400d844b07a5006e1cf801b07de036436e83d3088e05dc37481b507fa0f2c18b8b1f08820c6c38c82a5047e528c6a540d980360e7c1f780d91032203c3dd94f316690fbe0bb86e9228a0f4c38080d910322014839905300360fbc1ee8b41062e2c74a9284171671106e2f084812835105e223831b0e3208fc4c085a91b1e436459d43efa27a03621e9ca4d01b10e7e06c801b073e44fc58a439f82ee1ba48a2801b124a036440c880f0f7611ac227913f162505de0bb82b9857203620bbc0d91032203c3dd954102ee006c8d78b288573180c2de89fc84330fec2e4871d221d05dea3180d9043228d40b18819100604ac7dd81f502ee203c3dd801b0dd20e7c02d845308f608fc235889917e602841e7810905710e7e06c948f0433036440c880f0f76006c4d7847082f71b3486e417782ee036440c880302563eec2298819101e1eec8a4846b07e22dc20bbc01b135e036440c880f0f7611ac593913f16361e3458940d981b205ec0bb41a99a2a33920bdc6e9036a0fe48a283970696006c0bd81f529ea114c0d48219175a02843de8ca10c121ba45d680a103ea4e5c2368109022a1ecc64f90530426058c15cd1e30a7908661f8944908ce042408a87b1193e04ac10f8fc50b16462464b41a988a607d4374860f0ee6298c9cb846d034e06a408480b50f621ecc3d190531fae41cc1098163006221f410c8943128a317c38d81150e9a31a40bf890f148a319210cc1570dc905ee00d8b61168e112c23683971cad05de06c834b02ee18640fa845321ae24a44968c4f0c1e247c3b98a6308da0444089858b0b1e165c0d387b10f661ed48298fd720e61fec109867d00621c9438d874f0f7e05fc358927311021b9c2b586f50c8e43e449f417780362d8400d8b3f003605ec4da817706362c620bbc6e900361b4c1ee844f08d21ed43fd906316ba1ecc47188ff16ae01445ac88b106322c8a06cc17b01b205dc0fa86e9043230941f48cfd08a651246508467021204542e487b10f661ed464f812b20a61feca318a450a76087c63888db0bce18148d6909e84330e5c2298b7b08da395ca318c0282ef036400d8b3116c20e5caa08e5702d3518c5a340d981b2114c86b8bf713aa313a06cc6bf00361ba447088e511c62cc44da8b61167e183c9cc86b3089e1b4ca798b5d0f621ecc3da879b20a641cc4aa87fb0fce4444384817702d250942c485e10dee1bd432385c122aa08545ab827b00a2435406c8b5882f7517415c817b00362d1c096823f0dd2086400d844b0dd204b411f91b516ba18245b0847d109108665a3844b167e11941ee8cf11d9e3b0c1fe837b16323b7474d821908f90ae6a2e82b902f6006c5a38b31003607ec88b839708963ef43d887b30f46414c8398ce316c10ae60bd801b025a08fc1cf805b16c22d1c3d38b3082f7006c096823f02f60a343749463073e0f7415c844f21ae0ff47618ec10872106c591815b1d950ae61ee945d16c223844728b310c1e113c15c94f282f7006c096823f0dd2518ca32839f21ae05ec58c844f29e609d43d887b50f361fec8aa943108fa157c2e4940719323a621cfc05b167d05ee00d812d047e1ba41cb83dd21ae10045b088e116322cc4673817b07a6358410cc5c9280d008e353851080371ba400d8023043229f41f782191032203c3dd913f063653cc8d78b7c84330e7c1f78819101e1eec89f82d9082e1a7c22091af043226e234fc087073d08161028236882f206440787490f76201483990530c0606c44d9846d19ea4bb42a8855308e2111c0f985e1079e08dc08486cb0b92172c118927318c10e7e1f78819101e1eec1cf869f082e11b234fc819101e1eec4029053227e180c0d880dd136633d4107855308e2058c1ee8b7d24f230a220bc44f11750fbe40c880f0f760fbca90844708d90fbe1f782071032203c3dd880520e63f5c40187dd0c060b640d884170de20ff4a3184610e02220ca8881090daa11c41ee886d13ca22c44ee86fb2496031c16990b10c5618cc2cf85a50b521a7c4b08611004a26a402f9243212d1bee23082070e0206c4219897b06da0dbc93c89db2162167c2d490ad21b226a44ef92730bba4c9a36ac819101e1d2440290530362233c365c0dd10d2083a20bc2d90df50fbe40c880f0f7644fc23883dd079e20148299463110604244db8c431032203c3a487bb100a414c89f81b1136e03744d981370aa601c47ee8b80870709d45c7401f8072007a011c01b0dd2008c0d8823929fe0b645f4815b08823b5a011c01b0dd20fbc1c1862f05b2008c220821987fa263436e846305b206c438c82a50bee528c11b8ddd02061f7c5dd90d90b3a2582011c02307ba30b40fd8c4f08962802011c21907fa0b642208de526ce3cf47b883050606008a10cc2d9043203740fd8a030d9628021c1c3ef00361ba431783fd05b2450c441870108c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178a1efc3df284518661008adc8bb712ac2e0861903561b4c2ed8862949f2c2400d8c88949b2d5400d8a969483060458645b5991a31ec64485b5190528fe5a8801b152528f600d8a88933f279c00d899e932f26c400d899693472d2c00d8a8c913327bc00d89a283fb07f428f421d83ea226410e844724a1046608c8a26947730241eb8c3292bf257c4354a3583ea2d0a36cc6d9140528ae4d486b713a128a68e889d88b032b441c38ad6878f1b4c6c643b588a227521bcc01b0b010db61bc836d078d0d4e21c8aae820f099c6ae8353020d0ece1da83b28167124c0594a25a7725152511c19f0f79248e4008922944335346528d82943f22c46194a1d83022bc2501c60724e527ae4f58db1026a393a3dbc64d0f6e23a2500c4cf26b623a2001c50b000527ae099812f1c0127960d085bf23c9276e4ed8f80819304a427580c90a6d276e7ca83031e9926f62a889bc925324a44ed47ef876e1fba4e9c9d30a9a150c63a4489805e12224f1c5450aa2321a4ebc9d7118108ae11585f893bf0504a6549dd94e60f8c61c49db9f22365c2668f8a93af006c4b149d398f2150464349cb8b4e07b24e3d5531b79263e0e0898e938718a43159363050d26e611e8ed691030104031888129ce02b21dec00b07790b4e16c82d2936f16b490f49b58b0e015c9ad42ef81820bbc93549b385e649124d7c58725a637224cac2f324d5263e016935d0b0d262e030901e8297052c76b40fd85b203f24c2c9f900fa31ea2c9c5eb0b25196602b86589307359c6de81351da526062f4901492eb17ac91a4949836208da4a2c23f0b71250e28b9032925f08fc6a5492d9292349a470c14d007a4f3246ecf3d1ede0b7478442719e623d3417f8f9484df197c027826f062e09c2147c8dd11c23db41478f1492573c6416e8f528f2b002c3ca488f80ce223a494c9291f1a133c6ca49298992132c6cc49258a9e15445d248e591ca3e6248fc14d0161244e6ba8d9b05ba36121a6c34d1e0a0d3c733434d869a0d6473648e191c22372467c8cf1f250a6e14d8f151aea0a84784429b92260a6c14e8d9892273db414f8d8a91c30a5c1498f088c4b167c312451d91c21472483ce431b5e0b8470f490585c237c247ac283050a00549b648bb91763cd2472cf1505ba3d3a470c8e105260a646ba48e39c3e0b7471848e19e2a36641488f3291bb3ccc77b829d1e49236e7c98f1305c237ca467cf4d05ba3c4a45dcef705ba3c8a3abcaab04ea2b6a05ac0b5025e1d5a45cc1e103a616ba352c3650d4922de3748af485a30b6416848b583b20902440c04126dd21ee2868a6c90f30dc4352465980520212243cd3f1a6a15a466c403b8cb200ec24391cd030521b6329932f0b0d21a626084a290bb04b409247c3807a05340ea47418092149239bc05f111e436c45e40ef85d6496a076d35300761f0c24340038c8e372c077882d00061d0407640e9805202d4a5b873701d121260ef824290832adc2a18ab8902f019c49347f3a56e4cfa3f7c3b90b5d1ede3c087af267d1e5631482868ee74ba4a5b40ef81de40049a947578c8e14347ff4755987209d45cd4103862e040a080c2d902011d2e01e93f68e5b043c57747298e522b7422a8ace8e53112c2278acc8d031a04a59471d8e3a042c08a89f28e3b26c40878b4e8df706ac46e46e98d622bc236cc6b127791b5634190188d9704645a146bf82b63bba35cc11916a9085e30490970fe61fbc3b4885d042e1784939469f8d6229c234bcc570d62316a32bc01b1362037c5a645b982b63b5a2c5ced70d723a1223ecf17069a3d8220bc15f26050fbe00d80dd01ce27c21c1c72b18a10d5633b87608667099c6d48355020d0ae63818dd883f3043ca1e41698d6216e206bc6b302e225544238757241d02ce36c93dc80eb0f5c903401b803652141c1807501662c8c06b8b6102d2006c1f983ee81af0e0c0598075003617141f98b2311c2239459f86d3034a113ca7981cd148e1ec43d9879b20a61f9c1d18b61003605bc0b2860f116a0ccc3ca872901ae07e410a40b3870602ca0bbc4db099e34da059c1770572105c00d83f3016611c43d887a308fa30b40fd844b13fe313a23ec075082e006c1f984710f6a1fec3d8879b0b8a1b4c0d2844f039a50c41d181630d4e0c7c0e08441071e0e4c1588404816701d420b834b00360fcc5e68905120e07ec225846b0f621ecc3da879b0f46414c3fd91b1041a02cc15c8bc48167112c00d85c507e61b4c0d288b5286203641d183a70c921a5c13d80b288f7169485844178036070432a4177870605dc00d83f3082e414c396441780ea006c1f98417184a2ed460183ef8df20fba20bc07500360fcc4208171065e31c48ac83ef8896195a0bbd463081205da1e9c6d3034a318a1c8c26307ee0e421cfc35b1d0901d61c183ef07a60e7c1e9801b283e01d40e08416873f006ca0f834b03f601d41cb83f30c1e1be41cf844b22061ec43d987a320a641cc3ed90c70e1a059463390fb063226d2233c1bd08c61b744eb43ef80360f4c03a81c1283e0fbc20bc75d16c10fbe00d941f00ea0704420875d16610f4e03a801b03820e7c11e805b02d10e7e03a82b9803607043ae407580360ae42e283f30e960ae40fd801b07e60e7c6278929125a112c30788410df2440c3d887b30f6a1e8c8299073217a27a42098213218e) (ReplayFast.packedGroup 6 0x98414587f51466098c67b4513a32a1a641f18a4b078d11e623c855910c50b063699173143a46ac40290530fb618040fd8215006246fc35786a91006008c07285bd0c2a0d2c16083e30a26090c18b84050ac10b063d181fb0df2222c4438455041a27a4209832729ba0b043a687f70e36198413d84af00a606b43fa828b1a05144e0fd91ab100a414c8df86a7004603941f18315080a144c0a4856188aa3b0a289c6010a2608dc2d085ad0ac21c62289c5f70986167c38c437b8b92184439590ad0afe31ec1bd8481095649520e4c18f0b92339485684810392314a1c2ca510fb50c7692e90c684ef46ac402907320a6200c09585bd0c021be48478a030d4e070c5908a8b0fb2195c94141c3959e276461b88f9031e17248568c3282431b4c1f08277074d008e01182d90242070c1c28513088253fc18e4385804604840e18385003625cc54b41c38242008c16c81c30a2616f400d844128c62b6c1ee8a47089e4214353883d161a17ec86745138046048400d8b0e863b006c2208a97228a527a0e1c1c3063914462e985d1105d0c7609080230036286c4d69439152d048601182d90882048418e84e3a9fe195218ecc8f15ea180c2de888313f2042406e8be310fe154c2a58c8318f6436c52741218046323c57a82d908822d54090914521c230ea090cb5514ea23dc09083138d7227e2090caf5191e07d430180dd14a5008e16c812100462dd418e408f8aa6154463940238046048404782d92356203c3dd831d036208e42208883228a04242718511062653cc8d5880f0e921eec4ce8ad7026e063c2e48ad32916154c2c04313a356203c3a487bb100e1fec402907310061f742de86b11ada280ca1893c902c617744ce8ad324f22b442a98fd129160c4c56a45119fde11c2271c121063a0b6422082391106042410391450e02008c8d588030fba023c4d08acf026e2bb42718af10abe18441c38b110bf22bac6f18aee89c71b4c8d5880f0e92201c3fd85bd0d6235b48f491c102c61204550944b15d6154c228c9e102790c7601191ab101e1eec2de86010242023c16c8441228a0c74a7989fd150d0c768d58803025618045458acf1f56178453190610d121a9c374851115d9008e09082d9063a2dd4011441b95e6016c54a431d8242023c16c8023036208e42208af3118223144418701228a1bc42308ad907ba1b4c23887b50ff6418c58585c90ea6113c18e87bd12c2017c1598025018e25ba011c121011e0b642208af3152a451456c83dd08a250bc0d5846b0ba6178485c87b3160641cc501870b00462c2a1f7c60102b6298a1cdc54709b604242eb91ec824304841c2c2d90caa11020e1c2d91ade1102090c121011e08f402d8a95140a235c8d541218242023c16c844112e6195454541218242023c0e14217a1b631420e1c2d90882090c4d091ab100604ac0e180771515070e8369463159d04de8d588050fae180434480e10aa248f45314121811e2bca071c8b1130d023e16c844108361c0407194ff040e220c04791ab100a22c409081c3026e08c20e1d1ab100a41cc7eb90530c1e0e149394121a3562014458907320a60424a7f860f00360fbc4f882150bc2418450186a71602433c2f3951d0a96154c63e916118e5023e16c84410e02038c10384612a22106ca7f88830de2006c4fb80dd011e32040908c8b026f157c0c785c90c2242b42fc836f249625f2090c44129fe220c307801b0b6e1ac410b81630242414c83995128243451461c86d329fe27dc08481b1108e1d148e086e7173649e463c8137099e04ea047c0dd003625943078689011e17842898d630a8a153c2408c8718f2048c09085cb096652e427140e385b2110420d91450036070c3b480e307362cda3ecc6a70a2208423b2c68901ce183c30e88050fae41cc91e929e8737006c8d58805100e22c43fd8b4d07360e1c4d188ff06362c5a1cdd1ab100a3f5c829860f0036084451f9061070b1d942f090a481c7070c2de82d90882106c8a281c10812183c00d834b03ea501440188050256414c7eb88b10aba08540b180d101c64e9c3b282310b9242b4308837b06de0e144ba8521249625ec6e682db088e48341cd906a8ed3070c20d801b2356201482988b10ed2265c5a680dd0f8a083c2f0816320c21a9c87e82108ed346ac4029053100604ac16c84410836451451441c385b2110420d9145003630e45a981c323a21dbc8618a3922591d962db86b10a2b1fb42b5408f8c1e006c0738689011e432c3b287690bba1f6443085150e12120435386b119ca322a0e1c01b16a607d40e189f688370b64220895f14ba29fc32a8a8c83032064402907320a6183c0c09273083647a2546c9730c2a006c11e8119166e20640b48803100a201c50e88b10ff642f45a691950d320e1c4d184db099e33ca53fc2d928c6110252ec95f05b2110453f94630caa006c5138b37132e05a49798a5d143a268c1c38b4c94ff0b642209463103220148298803025628a600d886b1451257e16c84410036257c4b98a7e92bf006c53989f712be29fe32a8b5292e7086ca9547c58c1e25cc8d541c390d606ac3e2407b80f6070a0c8c19114cf171c68b41c38aa6070a531d291235529768d588b11009296e2e38d1294a7498c10a40758da601d2528d09b03951dae3b590fa8bb704542ed45df8bbe47b2431c6f903f6)) (q (ReplayFast.packedGroup 6 0x16f4308838718f6154c1bd927d1911072e05c807b15ea008c197843918b607ec11c86030b7a43ac402880720a61fec109816320264e7463d88ff173902e603d8a7515ea008c197843918b607ec30185bd21d6201482982130ece058c52080b913f243ec641872b18f61c1c0d4c317173902e62af85bd21d6201c85e87fb10061e6c011832f0872316c05c8c3b037a119c36e8315173a1c4438385c718f502e636984550d3206948ca83e3074e0a6418a8b9c80f702e403d80232356203c3dd81a9048a072a125c23f043b016c4cb41cb803653cc0e58ab1228a2aba0e5c01b08722a24a20805b153e0c5411f41a9a356203c3dd801b1462281454183f30872440c54440b980f646ac40787bb235e02e20b4c46307f20f0c36e81b10abe1724090c1210e2102e605c91ab101e1eec03d801b004653cc0b4914506a505a68d5880f0f7601ec00d94f30172201483988a7159a119c23883f1153e0484572869114050486140846322560ce40459218817346ac40787bb00f602e420494ed0882048464d91ab101e1eec00d831502d2281c225913882d336cc8d541218036282c394811987e611aa05cc01b004653cc05c8ab122862aba05cc01b087207fc506407b8046039421c807b01722b7454586f90402116483091ab0eea1ba44018a0f0abe17240c7812b0f462c8410f8411159e067c18f83f90dba086468440b980f6008c0728439235602e40e08119024207ec8b98c4d12e20fe40da8319047e290c6af41218046039421c807b017204640e091ab100e1fec40290731fae414c401812b0c0216f41a58b43184e07d42ae83f90dba06d410a816301a2048411f89e71486042c87d869718ae530c10e90610e1240ac0b585970c0a0dbc1b586f70ca2371c49886e6824346ac402905300f6008c07284391686157430081f5042a00c40b180b90232309c0da83f9126624dc40387d10ff641cc7eb85bd025a21f46288315171619dc090869718ae4184384902b11ce1b9c37a86f70ca2165c36894c30e461cfca534121836a1b741fc855f0b924e0c1968d09095201c41b781a8823346ac401812b072e048418c8276817346ac4029053100604ac0728439047a02e40b491730fb64a0c50e81630232072c18b90e90c02195c58b872b0e0e268a0e5cc5d144d046630086f914c646ac4029053250645cc50e91bf0d4e08f4401861512e6046418a8b170e0e2d2c2be8b4d0a161414679886282d32d0c3658a612462279a05cd1ab100e42f43fd880520e6414c40187a30f3604ac3008615072e25c42328cef02421be40fd9487237e11e43ed928310c6092c33e8a270d521abc0b2816f0172144a090d1d1168501ee01180e5087201ec56e86f92356418440188070d4e1ba43cd87dd0ff604844d08169219e179c2f486110396486456741cb95da1b4c22a831715420f8413a88ff074e2bac2ca916103f22bba0b4c07b0242268401180e5141e090c0b49537159d05a68d58807217a175418b8aa0824301ec01180e508722b7437c90610dd2157c8d58807217a1fec401879b115e22b4300827b141e048456781bd08ce1b7418a8aa10e221c1c2e38aea824311548ca869907c60f1c14c8315154101ee01180e5087201ec0908a6102d2315c0e58c27037a119c36e8261062a326a130c55f0c022e2c38887070b8e31420e5c02301ca10e40908a6102d2315c0e5831913cd072e0c48807217a072c0b187fb255631442e3872b04c2234a090c02301ca10e40908c2708c629f489589e706de09e434b90610de65242090d1ab100e1fec0d8802301ca10e449c89350b7a04844f3823904f61a5c62b88292382058c9ce8b8a84f708e40d885c9031e290c16183fe82431b4c8d588070ff620148399053126624dc30085bd0c2a048434b8c5720c220a438486e70aae178437a86f702f205ac323821521f6034c3998a5e82431b4c8d588070ff620148399053126624dc2de818f02422e2c93c8c5104f21a9c83087090dce178437a86f70c8e19bc87d8ffc84f3063c2e48ce5215a09862408d4518a504868d588070ff620143eb85bd238223fc3538c51219e07242f3942080f707ec2de91ab237e45cc40188050d4e1e8c829907300f6070409086e5088e098461b8a7d1abd098682981fb0c0217241f284c3208e08e4a4881c28243070430a86012356200c23c880520a61f6c0fd821500621e8c3cd91bf0d5e1aa435386f914c645cc2de834b072e1b4c0908447049627a4209832729ba19fc05b874d0fee1c6c330827b095e014c0d687e705161fd43718d04824318040fd9053042a185409082311abe141411c845519de218a090c39703821854300847920a61f6c0fd821500621e8c37c85c907ca130c9758455041a092c4f48413064e537405b874f0e4a189c13c81ad095e340c3fa407b824245cc50e875d2356201482987db02c6201c85e87d1237e16f452a826113b223e461986110e5601ec618426194aa46ac40290530fb6058c30081fb042a200c37c8a630046039430a831516fe1014400870718621cac619850b0a0a34bc43141218c2a18048d5880308f2201482987db03f608540188807217a1fec3d1879b237e1abc35486f914c645cc01180e50b7a0d2c1cb86d30582111c12589e908260c9c33f80b70a2653743a6874f0fee1c6c3be866104f612bc02981ad0242) (q (ReplayFast.packedGroup 6 0x414c30182610636316c5ce81fb0e0e084c97e8c7a854f528c90c42618036039401186110dba06f40c4880520a616fc004860300620c6c1308b8b14ca1c1c1c1403184f246fc94186f902c61a9c28a8585244e4c32011c189100a414c00d80230d2e00c20c0c01b01ca002430185bd054e081c380800708f629d4875924b100a17e44588a6d0c220602153c01b01ca298453a82a714aa1be43d58224854f006c53a801b0012039453081fb0f8a264415d917314e2118c36e81bd0df216f430190eb04f246fc8658515100620140b186a714da1e8c829861101e6105410a8585059e0c7c986921d079a0a9c7fc445d8036287c61d430194aa1014519838f063e0ce20d1c45d0345099642b8c828347081c00491fe82df1e6c1e34165900a41cc501407384ca0e5202ec5bf0c0618540fd86f911f2173c0c4827926d61a9c401880502c605bc0b280dd01a60e3c3d1847920e60c7c38689e9082a193c124867f0d1e209c38d8301034601cc17d805d0b1a12b425885588ac31a9c0b1855d863e0e3a2acc60f10c514563008a6288ff2f6c4ee40e9825e03a21c8c47f0721144e0049318803f0d5c00f44d5801223421e3c3e3078d134ea4094348987191c99f44af8e0a35ea250c0092819119e15688e0828305043a54445856a1f0a20fc009083d110600491ee872700241c9438f80120e3a1cac00907290e36004838c871700241c5443f8012111221dc009087510e6004843e804f002401343ff801253ea1f2c00927250bde00482f68787185c5974391893635e21c3c00917550dee14c8c2e86df00249be436d852224621b5c60f25d90d4e00d8fee86730f84635402390ae008a194d2dd0d323eb4250432787fa290a18acc3900362b620b3c51902cd0c462a58c7c840b4e6c10282ce84670b6411942a385b20a8a161c18f04310b065a9801b15290a8e5f4815a84f352ec8a541118b7a044435382790d2d070e2de86f9022245cc35381c284f706c4521420b8ba617443f241f98b664d220e5c25304a225f449a41a784a249a47ef41118c02242a05cd275046101ee22a81fb0df2200c40287a320e627a4106908f0e1a0ca45344031831219cc4028c8d116208c2011c23103f61d9a004c111004606d41fc86dd228a01ec018801b00122c3c5548ae707e2112c23487b320e6055c585855f0b9246d405c8711131a08fa011c0230062006c0048abd00f6002401894650222006c21c8b0f1182231456c8aa915ce1ca43698275227222ac3d887b516161e6c3ee87fb0b92063c51c9155074e50c447f8a950b2a1a9c57e827b219e42b44d585e7160645840fc8b068223008c018801b00122af401180090062006c03d81110dba10e45878a1915522b9c1f9844b204611a454a87b30f6a06f423390730ff642f40ab8b0b0c3e157c57e81698b8e1c42088c01b157a2f6c00d843914322b64554872922bd01ee01880090036008c18b8abc80630024647802301ca01ec01889f70872316437c8af30c1e04445a9916d29121f1c3b680df02c641cc6409273218e0c44645411195e610e462c86f90c1e06c4088846308ce1b741b6827702d2324c64586b11406205442f80d101be1fc428a8c80822310e462c8af318721b4c22a83170eaa2e6c1f088ab1916044c0888c7882270f8447f867700fa21343c582a2822307ec37c860f070e320487d80df0ebe20543cd86a7074e433c2c785e71856458464340b9836a0fe452181b507f217240c7815103d901ee004802301ca323c05c8b530872316453990e90ede42f43b690730df2206c18f8af308b2183c4218163034225cc86389f700f61a9c8b88391173502e601180e50012323c01882432a6e01ee4fb8af3087231640fd8a73220a322c61c89dd08aa01ec94190fb01a23204393861118f249f43708c8680f730e40d286d30ebe1e6c18b8755074d00c601192a08013002403d801b00460cbc21c8ae9089616f40188111135a02e4526820102262bfc0d383151555069e1f891888227006c9408adb036a0fe42de887d031e2c342fe883c8223112c00d91af0f7220f485085fd0bfe51ec5868b05070e2bfa05cc031001201ec00d8023065e10e4574844b1192231c53e827b15b62c341ee90848063002403d801b00460cbc21c8ae9089616f430a8a1b07e6507c2359085152e1ec43da87b914821e8c3fd90bd214243ac2e985d10b9a17fc2088b05063e0e1c57f84db0c3e2b6c55583f7243900261a5802300f62bd4197843918b602e452681cb041630ec1fc81b5038211640fd860312ce25ac2de90eb0d16200c402880702c604ac3d190530fa245b4924821f041a08544fc8111022616540d3803110fa1c8438d800918f61cfc39a874d294e05fc47384830a9a1aac35a84d509a62ecc33885b08417082c62d41cb80f6008c197843918b602e4526845915ea45e453a40b980f62bd405c81cb187629f44fc846703621b74231836d04ee31ec2a98023065e10e462d81fb02d2323430185bd21d6201440390530ff61f441098317173a261448042778dba06c42e594590e2217bc90c41cb80f6072c4fc8023065e10e462d84550da602e40d88af503f6180c4b3896b0b7a43ac41f8803100a201c641879b0f46414c3fd87d1041a084c10a8163006203440698277191a05ac18b8b9d07c247048cb87e70d561ad433890d484ef) (ReplayFast.packedGroup 6 0x6c4d4917313f1046e00d8c110e4e302205cc11b0046080c0f880b90b92206440387fb100a414c2de81fb0c06006c41f821302c607e47db8c3b1906346c4e442038236021a0fcc1fb0036304441f91bf1a3630220f8c11b0032006c4e88fb713f1070e40c88051fae07ec8a98d5e8237006401186030036046c129824d10e6252c2dd81f1100a201c7eb87fb03860f941c3818f12b9070e1fc83fd123623fc477411b83f6006c08d81f9038620fc64141c3803607e430180190172008c0c78819100a414c67a80e5100e1fec08d81210b7a23e48df81c318e61a9c47f84a1172907e608d80230172048400c818f0b7a180c00d889913b227c44fc81a90a9a3f4c353861d01ca201c25087fb11fe26ea08dc0230172048400c85c9031e180c00d90ad0d4e06a440c91bf100a201c63d8c3b20a61fec08d41a9803646fc4fc41218b92157c0d883f90dba04844c640b98172006c0fc80190c06047c8758805100e414c3e88cf501ca060447c8c8d18f620c40d44181803608c48b98c82823f006c44c89a913e247cc4fc40b9803607e428080b90461046e67a88ff0352039205cc60321d6201c3e8880520a6006400d917318f627e42a98cf501ca0c5c9dd4099a7864f6a00cc1fb004606c400d82390b7a026400c9013023e058c0558957017225443cc880520a64c0495040b9a026063c05594290af902ae8098187014624549c381b1047236042e49087044900660118239015625b404c85c90abe10240d88603003602e400c82530c6e24444a58957097e4c8c2a385af100e1b343fd889311de4e7c18c891b08763d7a05cc023047202ac4b68013013206c4843880b1076118c41b40ab804606c411c80991b0217240c781e9015629ac2f5839e815708e413d83cf031e02242e4801b0c2202ac8568d910d4e252c477835512d102660118099047202e204cc023013206c411c80a32026172c84391250316046c274902f0c62129c272411b80460264809816300361404118861b12d203fe9c382a28133008c11c8099017310240d8801b0632039421d8be927561b14343409980360e0c04c891b0da6006c4ae818112d20f3c0574099801216f401181b10472421c0fd8603003603fc46c87870132058c0c58185022e0094223811b040602e41188c85191a187437c880313f622943d1877f1995080e00d861b06c5026601182390f0e03fc1c185bd0c06006c9ce83c313a64bec40188070f461fec04c83ef186e31dc47f8b98813308e43c388d90362421c00d80710132023408b820322fe111c117831f021227a42da43c398662e541f083c287df008c11c939d0f0e0e0c0f383cf07dd0f0e6398c33172a117463e40ff870600240118239081206c400d8501063208c40728be911b21e1c1e181630c3631ec644854701fd0f0e0118239273a0fbc1e783c303cd0fbe301801b07de30ec63d8b9d19121176369920487df006c37c80af0db21b4c9bc43c3836208e4843808d04060e7e0a3822e870729f401143639906477463d422590760d8c112888d07620832151c0a3122a404c2e581b10472421ca8c818b030a0fe415143018f360f0c2f184f108aa1f9c86a42c58036274403a89d8854f2fbc1f08b7285470834112419d8c06084c0ce8d5e844b00948178a2e823f047c486407b8ce201ea106d3550f2e501a0c0c2530c62093432086c10719008e151822502e2008c0c084d3041a090c00d884b0d8649dc613819f21a108960c082a300360892151c20d048601dc011801b041a27445248189100e42f40c08bef0baa2dcc40290530c062fec67a8cf884c319fc7f982c48467157c42a422b80364f3c61d420d841a008c00d818109a608ac0b886c324ee212c0cf8c2721a211840a48b668457006c1068181044b29543c68a74841b195400d80231492062440186150302134c2018bef041a302c5fc84ed0449083600d8189100618541068c0909de089600d8bfb182210e46928558841b006c0c48807217a48bc60691190872301c2a38f6a8303008c043405d939a2cca011c6550046006c0c0805d14c2309c2df81890da60f8c9638803100e212c353879b0ff642f40b1919501b60c7c6d08177862e2e2a06dc393286e0e3a02ec1770302008c112824300ba0f8c18b80091ad5017600482430312201483988030b7e07ec16c834b0c06185400d8c3b13b21be49b588f900ba036c3868ce9080a19f4131839e82ef006c2de818114aa07ec011800914ea1be40bb8225048626448d58279237e145447c8803100a201c0b186a71e5611543cd87a320a61fec47f8301041a4a0c91982631d09089618c802283033384011417780361a7c8df40318a0a1562011c655003603940c080230abe062440390bd0ff6201482988030f46002430a8261044a18440bb80310486099428a83ef04660a8ca518ff5045509962f086f906d6267a112d05300361174132801b116229ec6294031803603940118189100e42f43fd88030c2a18440bb80311fea4d9c29041778f46006c62d8c3b044a44642ec84db18f500c600d80e5004618440c48807217a1fec4029053100616fc30a8031184e465434c911902ee3142130c18119360a9c23186dd003603940118189100a414c2df800904c20e0c132c26518b50e0e829801b01ca22c462980310bd21c62130c2a7003603940118189100a)))) (q (q (ReplayFast.packedGroup 6 0x20640888805100e26ec45887fb11fe03944f78dc5202d004e03d8023013253fc4418009000e031c08481b1122e1c048a286f1040e006400d81cb0c06004c055881910061f7408880d30236048408f81c3124d04862af8b931fa235a427693610785046e03d8023013253fc44181090362206438084610156034c2a589590032006c0e586f10012001c06380130222203c3a488070fa21fec2de9145031e1724301914d0236047c35386e727a6308208fc02300f60264a7f80190036072c44181090362118405580d30a961bc40048007018e004c48b833d040e063c5338a5b004a500c36d82b90339046e40c88070ff616f4301801b186247044ad86a7215a0f0a069c023036201ec00c801b0396026437894ff1106002400380c7002604440698b96822317243de89611e75034e00d807b004602648a28c351032201c3fd80ab29fe220c0848019039623fc4ad8c75030231f2055c07b00460264a7f8883021206c400480070e02451410380190036072c0c789f913b227cc2de88191006201c3ee87fb031627bc93c8181137627c48e085430eca1a9c0728a5b124e0b2498a90b08133006400d807b0046072c0c781b10c06316c2de80992356201c40787fb0e9202ac62a82170242309c0698b8b0f7a01c409f8cf881a724e447f91c118a21a9c259902711be296c87740ab8032006c03d802318b6180c04c91ab100e1fec40287d710061f742de818f0b9206c40e486a70156309c8e08b8b0f7a49e40388c511e7212042bf8611078a314a055c1cb0241026649c81cb0b9206c405589e718a2048411c90870f0e202c6878c2718aa0f3c22e8b8a80f7008c00d811129fe220c084811f01324eac2de8819100e1fec03d9463216216a436690d90dd6256c51d407b8222008c00d80992756047ca7f888302121c04230807b181a32343c69463186d01ee40c880f0e92201c3fd88051fae200c3ee85bd0046006c4149153205601ec0b18c110902152c4ac90630dce0f3c9e98b73288a034c6034099823e044401194ff1106042404c895b0461026608d8111004606c4a7f88830212047c04c90b10b5243642cf80190036072c3788701040e184c92c92f912c2451440c880f0e92201c3fd85bd003604ec0b2c95b190504ee00d86b102f2037c09d411b8222008c0d894ff1106047c04c90b10b5243642cf80190036072c3788701040e184c92c92f912c2206440387fb0d9a45142a88553011e08c4641809f0359026608f801b013208c44048c848133044401194ff1106002400389270132047c084811b062e067208dc111004653fc441805f00a606c440c88070ff6200c3ee88050b7a002400380c7122e0c7c8a286f1023e04243808461003605944ac811b173a4ddc47888ed23d235b40d686e7007212140b5866f02ed046e40c88070fa21fec00c801b0396008c0d8914d035a31ec4ad85cb023506b66b6906302c60f3c7ee946a82cb30d46448c23172d026608880231032201c3fd85bd228a047ca7f801b0aa2152c04c8231186a322435891e91ada4704240816328962e5a08fc111004653fc44181090c2a006c4388875135205944fc85bd1032155c00491450d6247a46b68803100a201c48b89d9090200e40b1816b0fba1fec18f86d323821b9c4dd864b289627bc08f84c50cde1fd40d6817713e643640f8c5a9216105de99385dd09e213cc27a41118032008c00d8c5718b616f40f889e723561e4c6b68805100e2fec0b190530ff61f44101821702ee0394132811082ef1a5c0bb83f9131a0c5c13b8214842f15442a9821718a5080e00c801b18aa006400d81f113ce152c62d91ab100e1f443fd8c571ada058c3c98bfb0b7a1a5c011810f033a080c0bbcc27238205da069cfd10bba034a10acc51219a2e2a101c3f9131a0c5c13b8b8b229a31420f8c01900361a5c62d8c570046180c11c878718aa07c45fd80752a6e309a0f8c239127224d41518a7d18a2309c2a386d3184246841e783e102c647dc5c541c386ea0da457d418b8abe4c9c6b484ed26c227c2039c18b00e501ee00d807a835308cc25d9198815724d405589e6833b180c00d952f01c9059600d89a913a228ac834411b8ec6320a069c60302ca43aa05cc60316ed01ee6058793191100660fd86030036006405c80d300f621cc40c883f100a25448298a990e5501ee03d80d30172008c0c0819d03f6006c41f82590235067600c801b13f2006c00c807b1f6e27420c0c391247501ee06980b90046063c39581b124f207ec301819d103220148298cf5030220fc40c88070ff616f4301801b1906253c4a98c33172a01ec8cb419d81a602e4011818f0e5600242de801903f6006c4fc89f10df206a435390cf0bce45844f989fb0a8634da0c0c0d3004606c405c818f24f2157c2e583f920f22bec143898c81a7006406981c3033a07c40fd883f030107c616289a8833b034c0ce41c381a6021a0cec0b90032140411885bd0812006c21c93ab0d8a436c7cb819d0a96070c605419d803627e4a6389d082f330cc8e08b9481a7080c0f886031032201482988070ff6200c2de80b9003207ec01181b10c2a006c41f819d1abe08540c0816302d605e42ab917301a649e461d896712d62e7486d86d307c247048cb8c890d561ad433883008407008c1fc80b9003207ec0ce816303f309dc4c641f18032) (ReplayFast.packedGroup 6 0x6a21f3c8d92939044646c8110834f23640d340b391b202ca1efc8d9107503de46c80f6879b23648eb43c391b237120b0c8d902c10e7e46c8498837f23640df439191b2408208bc8d9022d023646c808c870f2364877438391b242d21bac8d90e050da646c8fde86c72364321402591b200921aec59b0b4e07ba1aac29f1d0507f646c81fc83a30d2c1d0890302be064c0e883a0865f2d3400d8a8e83a3074486242c785e63fe2148c2f3054a4d9212bc02d052226d2129c25304ae3d6c1ab8f7c84af094c1ae834f1ecd094e73e8e6f06a239d2072c0e513ae2444129888907da22b400992bd11a9094e072896901ca24444eb878d04ae246a072c01b058e03941b1825316f62252129c01b04360944129843912fa2252072c01b118e0cbc163801b13ae093412988a701ca225400d83550f4e228a197c2c702a6111c00d825104a625f4380845f112a228c19786fa81cb09fc1e7840901ca10e4a8143638036231a1aac6dd049e094c23181bd07990cbe128825303e6080421a88a684471ec43dc812b214210f411143298bd24b3a17cc8d904a249a2151cc0f00362b22104c1a507c60ca20e2cc5718a2120c62941a385f23774028411988920c8408c846a82af1124a76832102331ec43dc87a32142082487540e58c022daa044c5bd170a46aa028c36901ca0144044844f155d0226a3180e50f96014655e832f00a22ac407281a3087e0224541928112e627545579145155902260d194ff228628240e282a3228246aa028c08901ca068c08c8aaf25020f743698a83065e533c4558a0906aa08e43c38050823303941b18a0902322a0c0ab832f04ff18044284157836a068c1f483f1155a28b405087bd06aa3eb4402907302ae0cba08cc1a3113a226c08c83e907e22ab413f8a2c86c703941f98119939e0cba044c0e5011216fc311880f0f760462151d143122e2abc18f81a509b10226044832e8413174c2e8841081a744e48ad8338811303940448aad228e4712044ca0901122a0c9409337155e20148a2907315620cbc3008157211e0d5435380d28113068c44e889b047253fc53e82a315622abc55a86d307ba0cbc30088ab233a0d5433b80891459068e55e820906c62abc11f81a306aa3eb44029073065e055ca318ab086c7082411f8abd0412068c1aa8fad101e1eeca7980e48413039455e899904122adc2a885bd25f6203c3dd805b150654dc03b8aaf29da2ac2104cabd1332082455a8553087e3b4a104d0db1572266455e820915061bb422980e484132af455c89990a96043c1b180e504120f745579143235e2ac2104c3831331014655c889b0a96151c420899900a22ad20d1c369157a0824121832f0c0246ac402907306ea034c353908f03462ac2069c3f9031e172467290ad072a034c9ca901086eb0da455e820904860cbc8d5880f0f7618040d880e50012226c44e8aaf29da2ac423080070e02220c00c80c702222b1c516420986d22af44cc8209156e528440787bb155a0e1ca318374870f2ab407283e921ca2aba104c369155a2af4121820906eb2ac47db832e8413126c4cc80e507d2226c44e8375155e2da4104810925f22ae41c1c54b06c611c21bac78d065d0da600d80e486c71ec43dc87dd21424ce21aac0e500362aea092c4dd09be16ba062ce391c821b8c72340698a6a0314034812484af1b740da8253049a4e8412b83f908be50a416384390ea24a2a19fcc8100362c0a19bcc5908b22d4a180c963002622b2163c9110036227a162c251251109c62a3827085730ae477983051c310ae618482ff1c35099e6e08f1f207a099a13bcdd11e2e142c78942658e7a03aa12cc0c7249636242fc411b86e6046a119c15b17ad08962df85bb1421085e2e183de842b184423b41b98aca06e419b8d0884071bf435e41f78216043c54841cb8daa0b5a0e4c09727d5070e1ca815f0719059636983e102c906b61f59418833b1b4c3cf418b8b3a16ac0f7407b867e21343c5807a82f309d4089417786fa41da0b5c62d0689047e14282830c6a005c1a2402180420054006801d023d059613a83a4827712cc4904121868a240a069c39501a60e3a08fc153058d046e1b881f70b05034e1b8953c815716fc0d08bf08133005c1f3407b87c209d433a402397d61c6200cc0091809004e011801b00f6004c04c82070032342c055811d110608cc0848165013200640118013023a081ca31807b0466006c05585c9027502ae68580aa80330264009802300f60064301801b01a604b40e588830212046c2a5862110061f74090811f03020594011807b0b92180c069811b0a96188440187dd013204b444181090242006400d81cb0026047c0c09463027702e4604878d1865048608d809900f6004c08e82070abe006c2ee84ed09de17e43088c0916ca320a08fd463264e301c618878d18f5046e04c801b0026302c644878d28c630d2069c0990026008c00d94ff015727e44e8878d28c6276204cc0130032006c5fd811d2432309c3c68c5a8027008c03d85c90032006c004818f03960264103846129fe220c380891702120cf4009823321621b6c05580d3011e067446c86f1040e002497c849d0571034e46f916111b243bc2f38824815701ec04c820700461c04009823329fe220c0048007018e06c423091450de2006400d81cb0b9227e443b89d913e2)) (q (ReplayFast.packedGroup 6 0x34ec66681591a6a007c01c81c1123e32aa01cc4750072122405d87be86fb17c42f780ef08690bb6158837d0d860de41788bdf07fe161417686bd0d8e0de42b185650b4616942d3859b06ae107c20c83450756001465d82fb19611af62af86b9201e158c2b28d430d7a32b412e8d47068a0eac2668d0705322e8a363c6c305620df41788269001a539431582df05a60012176c58506f2158c2b2834705da1af41ab82df00091b0e1be855f0aca1b0c60e86c68d87158c2af86c286fb00241be837f0d8f17942af86b9201e17b429186c68d731b8435c855f23a617b42f282c70a411b862d1859b056613a236ac00909b20bc2368cc8300362c12365c01b18651b1e69e855f0d8e121c58046c79972143469a46c38cba1b1a24fc419093d0d5e6578cc306ae32d235eccdf1a920d5c69146b98b46166c27046b594e2006c50b41c38d52070c0af8903040116ce5db80a70b651aae306860b161d0e4e1c98f1b04011aa61ca83a1040101a63088a4500d2436234fc719223613120d4cf6f05be3792034c1a900d11a5e0ad93f08d230dc4a0446518b4e168c2b286508d17238c72144679f32366c1508f6e8083119c9e6804103451a2625f84250d0f12fc2628d9f059d175613f8ac482d704b407e400f84d209ac007816a840309fc2378b2b158a080460785d5103111be13f8ac50026303a100c27f181e09fc5fd846f1656080422c8ac522f22064401812b1f5630442fed173189911be13f85fc8413069400d846f1bfa1ec43da87b90f361fec85e90a107461bbc8a58649041112e63698976854704b4aa2427f803612e45428ac925022b04a318acb0ba60a8c13f467d8892513a25cc01b1592006c0438ac106ee2b2a059c55f0b8e12e405990668bb715242ed4453805e114a10bc1a5042d01ce1fe807287cb0f94072458d87e6374a140c2811101080e2c682ea8117080c045467582c60c7c1c946718bd23242337cc7500362be232bca4f0a922bfc00d8c7a8ca301bc012464fa00e0b1428f42dd800a34f416e8cfa8c873f1404c8dce8c831bc4012463780362f22318c013154118b61c884348c4f348c1a78cde8abb166c4e544118e02286450792191416286c1bbc89723550a8e1f9801b054628c450242a387d20fc41e786f90036189c02d8201089a08fc1518a9b155216f48a5906110061a9c35887a3154e10440c7855c8547113410083dd07d202841bb8c1705450dde37c801b06ee0c542de914b20c2200c358812b15ae288c8384377836a1ef431686070d620dda316c44d0402006c60b8b0a8c4f0f741f483f10df2006c5408a85150e0b0483086b1058628fa299c3e907ae10de61c8013159d10be4fb801313410dd61a58884845710e41159463086e2b3c2178c34845710e421b837928c62b3c1ba822b2732042452a8c37148a172461980b9063227621bac3790f1a0de4009837503ea1c4c1158c370b7a206435994c314aa20144038955033e165c2e487fb02c61bac8ae83cf07d608fc0f680a116fd10be1bc801306ea10bc2de881916ca1acca618803100a201c2ee8ab30b2a165c3ee90730ff64c9c2a185330dd61b9c38483eb0ff910de3c68378885f0de4009811506eb1e3459b405186ea014421b411f8776047a01ac4c9006a192c217462183ae090a217c509085d187e1d5811e8463006c1188c8a8c2f2d6c1da8c868c2710f417a45e39e8a3dec16f8dea8a23080422691af0f62144441c43b58872518c1da801b06f22dec56d45d780362b320c3c18700490ed600d837925020ed4587437980120a8c2f180130bae00241bc8c11087246ac2eac803025647442ea45fd80262b122f1c37900122b121bcc00900362b2c1bc85e1a27646aa1bcc00906f21766a3184388baf0024595801b15091756a318bee8ba72b0c00d8bfa8ba3191c33282990cf1173662c801b15cd1156227845518b10f361e6822e836f0c6418d8477036e17342c98e708b9b0c6c0fec4770a3d06de18d8477049a06ec0db81fc88db006c0098c8e88a7192c266837a8447114c085822308d90b6616c8c00858b0b64985425985b20962102c2d904090146162805087cf0f9c02840218042014206dc0db00a1059e16c81668b870b64911405d85b201720e7c2d9039d16d616c89c2877b0b641de45b385b24d7a2d8c2d926c9168616c88f48b1b0b643a0458585b21faa2c1c2d9241112be257805089431284028458185b2311a2acc2d924d5155e16c87e08a6b0b645ee434385b20d0a292c2d926cd145616c87de8a0b0b6446544f585b21cc2279c2d9179d13c616c87cc89df0b6429244db85b24e2a26cc2d92111134e16c930e87870f0c02844c585b2528a25fc2d9249512c616c9298895b4f8c028449d85b22eea24cc2d92735121616c929a89070b648b1447b85b2204a23cc2d91ff511de16c8ff888d70b647f8445f85b21ffa221c2d90885117616c8d88887f0b647d242f185e20142179c2f300a10bd617a805081f703ec02842e785ce0142175c2eb00a10b26164805085d30ba402842cb8596014207ac0f500a1098e131805084d70b64135426d85b209b2134c2d904d10b3e16c82ce86330c640284317862e0142082c2d902090b5616c82d4887b0b6421f40f181e2014207cc0f900a110ee573832115b10fbe7b786e31f310fb63e7931a858b236416241a991b2) (q (ReplayFast.packedGroup 6 0x4345228c8885cb10f418c42a9949a08ac5a94297852e0ed41728a4d06f21acc2ec82a885cb10f421c829706f20b9458786b30bb20de41f484710f6a1fec30283150da625dc18f82e912f90bb63008ac685cb10e414b800906f21764a7f811d040e03942de83e905da1e3417289ad29e6113c3dc883d1a3242842fd8b050c4606045bc865685db178456d42e58da61e348278b0c852f10f414b42df8896173216dc5bf02310b66172943b08d10b1615a862e857f015c3c18c14857b283c0098a728523020c3aa8013052106360c681fb1469063630c8a8a830f06340c3425d86f2265c1da825c8553006c1da82c1149a0224543429795e608ac57a429184ea2b3a13ec1f50ed509b65cd801b155109ae1fb834884d3111ca488970839f16b42cf81cf0b0607b2123c9d9134210bc4d88c7f048d09764ec89f90f1a27da129c9a113ce27dc01c842f215226c2124c24913b2279c4fc86f9134207ec4fb842f047e2d948b98d5f236a2742124c9e713f227dc21794871361091e4d0881913ed082649281a90a9a27120e1c1330386244a026c04d071608020e1c1df1a9506a65d289bd173d06664f1833e82eb1004090c1c3024208020b8c2991cfd05b64958f9c82b3375c1848df881cf179c40640e19f0a241478840d5847e162a05dc2430b1502d654f867715bd024e1c68200811f0fa41f583d716fd020e3188b9a8103023c9bd406fa9c2154c9e34059852e0a846b8400f85b6178c007805914420ffc6f282df1e790166007809305b600bc266805900de0b7c49f8f210f923cf4152873b00120de4279826b1cd618a47f08e2f025e015405a8171010501be6ea82a51bca0024135879504d101660078093005e11d432382db048e199402b8081182a0e5c02c8ddb0cfe0bec15e8de51bce0de4235806f1bc10166007809305320b7c02c8dc91e85024e16d809305be3d0436a8f3c81270b6c6f48ddb0daa06a2040c7890f5e13342e8400f85b63d1c6f68249016e3dbc1bc83ff0daa28847bc84cd005211d4325800f1efa2f7c242828d054a39d4796805701021e1406a87c102da1222040c0570cca092460a8397057e110c7ad806f86460c9486a400f9ede1b547bc864b06f20024353806f09e609ac1348e7504a618a40058bc7001e1efc1cb900b182a0a1c796406f9ede0de423a8249054a3cb433286b70d5a12243df82bf0fed0166266881f10461f0439c833101c21962026c34d28390106463801b12d100e64c8801b1311009e02f8024803f0fcc2de844f041100460498024800b1ae401c8005056605347b28994800b00e4023801f004e053c00280090022090a002c03905e6007c002855d090a09f2002c039129a001400f855f0d72403c69a8cab125a34ec2668a78804f00e41798047003e157c2b2835d008206642428371004e020405d815a8083007c1ae803905e600142af8041063615b434b86b48083007c01c82f3008e00141ae855f0d6a3f8c34b4039800a157c35c900f0abe17b42f285231602013465e8cc10a0e32fa002c55f0aca00e402080390abe1ae4807800500b20dcc24340598abe1ae48078005090e19749df400580b200e400f855f0d72403c2b185650b4a169c00482f10c26107c24f8345000a0f2c16f82a5197a32bc26985691985016601c855f0d72403c2b1805904ba19747f640598abe1594020c04b06e2066a01cc01f007234cc691804106f20bc43138351090a3522020cd3d007317b42f2855f0d72403c01c852300b20a94804800500de010465c8d35054a0e2428686d10d6234fa020d009000a0a9403785ed0bca157c35c900f0a46007c02080e71971010680482a5003e1ae402082a902a24e92073c55f0d72403c2ae80e71a6a24b4a3740e78abe1ae4807801b0aba34d4496887a80df0de417884f317be0b7c1ab40598abe159402c804b00de00240cd406f80de16942d3801f079217b42f2855f0d72403c01c85231a0234746938399197234d4655850d187a133469d406f80b2007c1ff82b3071209f202cc5ed0bca157c35c900f0072148c00f805907fe0acc69a85a50b4e0f2465c850d1a4e3474680806f07321b2a037caa315da0f6456940598bda17942af86b9201e00e4291805905e232e401c85ed0bca157c35c900f0a460164178801f125a17942ae85ed0abe1ae480785231a6a1434509801b14d9016600f855d0b4a169c1e4855f0d72403c02c837900de34b465b8ca919ae34c428684cd02ea29da037c06f07aa05640738cb482b30d3c1cc8cd281cf157c35c900f1a3e329c690850d099a29da037c55f0d72403c03780e702ea0d3c7038d1e81cf157c35c900f19b63374651850d099a30f2037c55f0d72403c65e8caf02ea381a02cc55d0b4a169c1e48d011a3a349c1cc892d0abe1ae48078a0b14b2381c0738cbc804f0bcc023824d0be217bc2b285a30b4e009c21a837d20120304315802509b613bc037403985e600e401384851a7e007c02c8d268103007c04040398c2600e205dc2f3008e093480480c11022126431584db0ca100e61798047003e157c35c900f0b4a169c69384871a6a347469d865d27e6505425882911f5e32ac49683c91a0213341cc8a56803f0bb415882f705e6011c2778d3d05da0bcc158804704da18ac17b82c506ca0df416c800509ea4fcc2af86b9201e121c69f8d1d19b2) (ReplayFast.packedGroup 6 0x366c0378f8f1f26132c01780671c8601b418d812d06323e642728f9d0a7a14a401a8ba118ea0a7c150830b05b101be00480e31b3600bc18d8001025a01bc7cc8319058e050c78b8e431f2600b414f864d00aa133c042873b0f5e19e43308581050d03361828f5080df00247cc8009005e0c6c0378e43063211dc28281a280df00240718d9b1f26133c6fb8029063604b402a831908ee3c5c14f864d010a1fcc7ce402f80123cd40178d9b028e390c1848f9c805f002401782991f3100be004831b005e01bc7cc84cf1f2500be004802f005a00a47c78f17058e37da037c00900ae0c6c09680850e761ebc7cc845303060dec15f8f8f1e2e192402790071f3e0dfc4a094ae8003002407480e31b36033478b8f93025a3e747cc8663099e0a7c326806f0cf2070400040e98012033478b80e31b3600b418c8f930a0204b40a58df703460c6c7cc84cf053e19341bd80831e6a006c28280e91c85052e00480e31b36033478b8f930636050c7ce8a451c863e64294829f1752004c55240e38012054476b40cd863200240db8f930a0204b40668d9b0636193c23b8f8f0a3e00bc26585b100de3e64314864503820dec4848f3508ce0fe414240cd836e0334050806e819b00240a581fc80df00244dc404b8096073c11f80092a8a0ef400d940b148a038a025c009039e08fc037801b04fa012c06680c701aa18bc15982b1031614fc00480e38e3a382a025c1cf00de07cc004823f01c612fc16980d50c562ec4804828903ce062c9d1804b0c8210fa0f9c0090c5e0ac406a41cf801201bc00d842f0362118448b8007228603745b380c7216211ec00287431be1001629a81cf20860012071c009049a09444e3406f8012087406e801b048601dc11988d50582289c52685bf0c0643ac0718805169a414c7eb836b041e2db40f98163143a0e7c395806f1da508ce00d821d03ea08cc53a87c514e508ce10e801b048608cc0558c8e846700240fa80dd00360dac6de875f20a65514095880523d64fbc0c48109148a321a10ec20900360856a3182468413090c4d080770439076600d898907e626ac12189ad00b646ac4cb880f0f7601dc881899e835308240d489bf0aa62e9a0e1c009099e0bac6e882771e2e04d46e585550fd220b2001c1350005059e0048ed481c300242dc40c38366262c0f64005aa8a01cc1778047093a156405f862f05660ac41198243018600245228949000a1394494866f021e0312002c00502cd030e0398047093a156405f954505de18bc15982b10466090c4a482a5000a10bc00d80c302c603840b3c71502cd03864d58215135235b44d640c3801201cc023849d2a8a2914217801b134e26ac0d882ef1fba09c444c4073801204346a5800900ba5514086892f048606c431782dd0a6a01cc024851901fa127405f80c3046e070c1c9842301c1070e004805d00e6012407e80bf2a8a043449782430362127411b851905ba030c29a81d90126108c3518463069101ce004810d119e0174aa28243125e0ca42c98073127a1a2c0e186a911ba18844898133085e0f7400d8db71339070e00488cf048621240e1891309ca0b34472407380120174086862f125e14d44a480bd093a160c03982e907250436317800900ba030422e85830726149429a86a9052a0ef4155911b05d216a41fe810d0caa08f468840e180120e4c35486a304d60d1a02ec00903460aa4070805d059e126426280cb249a09a202ec00900ba0aa417282f106ce068c214815f097e18bc05d80d5036201cc4a482a7034e205c02f82b685e300240d182a905ca10ac02e815f05d34cc438c42e58012245c06a42a98012068c15482cf08c20352166c4cf11310aa6004805d0c5e068c06580c705520b340499029017603548ef8621056d0b361fb83fb0a1d0aa6004801d03460aa4166800903460b44049805d122e22d416ac0090b150b3600481a3003a0aa404980c7019601741668465017607648ef42a98842542c168405d80121aa43178393034612fc05d80d503620ff41fd8483068610a45b380c700ba356429b85a92235024e004890301250a9e12885371b9e12ec17c42978012352a14ac3a908420d2431c82d484fb0024aa441d983b2090a02cc059052a09f45f28d7284fb0a7c31d419b9d920d546b24193832608540cd4027807a02f40134261829a18ba047c08f054d09760168a008483167c920422b95420f8456741ab8676009205bc1970afa0fb203dc0090d5100ae015837a80a34a9416b400980f610f40288009062e101a03dc43d062e01ec1bc805106e901ee21e82e905ea01ec028831904823b2c21c823d081236ec7648ea91d8e191c05b850b04c1043625f8537124d016614a829d00b101ee0288655087101460868297087253fc00d801313ee11b421e83790d66014463c85d9086e01ec18b808280a30a5c21c843d021a004c00d846d06f24e6464594ff110600240728439036217240d594ff08c235648588461040e03942d486d70db64cc4028897d0926249c02f84e683574f74257906709260e1a086c5d905ca0a5c21e801b055210f400d825d08720024072837903ea445c086822b1872322c0d5861705e209f419f42f1893643641cf84bb072106ae1bc81f5222e006c645800901ca176c20e8c7903020cfa086c1f50036323c61d85bd107e06ac8f28c830212))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca404c85a90b4611a41a48051005e1ecc3da83930bf641cc3fd86a7211e02d42c4406d801209cc28e4053801202c2019c009006a0014000862f006e068c063806700a6002477b8f371e62375c28e828f0cf600cc2858a3706b648641a58400806f002403680c90a3900d600480050c5e00d401b806d01923bdc79b8f311e6635f426787b6819302f49aa8fe109d6223c99280858be6486201bc0090002068c033803700a74d5490c947e806f002477b8f371e6203346eb4035801200dc002800101c6032c02982ff006a3c4c6ba8f151e02133c17580c8806b002417f80351b0a0bac06a40358012194c33d830705fe09cc2c3836d10da1ddc1cb85010ff202140748f4d1f020bac49e80351306263a074c5450a82095a065c009006e000406582eb01c60bfc7a68f011e9e26bc6c240e380123c647ca8f9b135e3672065c009006e00040d189270a4e02ec06587770ff203540428f95135e3e6a042c67b010903560048d9d1b2e353c066c67b0a05032e004865313ea4ccc6a740bb80123c4c6ba8f1903863c5201bc009000a000402f80371e263c6405d84c100da3c54064c2770ff900de004805f000a000401b8f950cf6199c03681a31be6249c4fa85270ab61dda01bc00900be001403681a3018e249c48e80bb11be458416b85ed00ee00dc12140bb815a482c0d44037801206c40339219018e094402f85cb11be12cc270809f024a0b5c01b82f90dae196c378817480db02f44ef806d117902c64ef805f124e068a042c6670d29019e380868080bb0e4c1d586a8806f0b5c1c390b080231bc400840058012017401b831700ce030407785250c66518c1de8515051600149b48d1080cf002418b805d006e0a34000816d119e239433d866300ce244c26784c3103a1fe434a85290a2a1a2a037c0091175019e00482ad13be1a2c18488ba80bb00dc02e8a450205017618b8009006e149c146800100ba12640b6867b119e23943318695106a208426184cf0aae244a02ec0bd28c600149db80fc800b002448b90b100ee001412140378012068c18b84bf006e14ec29b8499018e07c4144403780120c5c02e81a304a200dc09494c90932249c063847900ee06ec9fa93fb0222090a01bc009062e01740d184bf006e0b4426282cf27ea4fec00e80cb0abe17e405d80d50af20ff46db84d4806f00244bf80d4806b002449184051bca3c946c58f6d1ed60a6409a850b137d009e00d8afc800300247ce8037006a009c00082a50c5d00de0048f35006a0004317800900ce00247c9806f1b36009c7cc84cf05623dbc0428035006e03246fb802905fe0afc1838f51073202c2064c009006a009c042806f1b363e642298f8f009e13ba042c00900de366c01a8f93004e04d40998df71c86011c277406f806a009c000806e806b00240428f350012009c1738034810b0024042802700020b9c1528fe11ea24d5433583030192118c7c240858012009c7218305010902c67c28f6108421262037c2b30c5d00de004802700de00dc042c2e71ea100de004803680df0a34000862e806f00dc1828e42806f002401b8d9b004e3e6423382991e6a402438f8f5106063e12036d0db256500de004828d004e000469e806d001200dc013406d9fc20a049aa4037851a000431782e700d900be063822d084a072a016c0490b85009e004802f1e2e00047c9802d1b36017c013806f265a0ad41628e791f3200dc326866323761e043d786790982132405680431f1d01be004828d1e2e000469e932d1f320a4c79a824f1fc24d5431e866b07620eac3f7816103ca068c0588817027652ca013c0091e2e3dbc013829d1f31009e00480271e2e01bc73c8037005e00b46cd8f6f010a017c7c980011f32193433194d704021df43c083950e9e1ebc33c84c109923e3c021865b094a486c17c8567038205540bf402780123c5c0378e79006e0f94017802d1b363dbc0428f930002068c01e802702aa3e64326866329ae08043be8781072a1d3c3d786790982132490a8f8f0382196c252856702fd01be0048f99001200bc0168d9b1ede02147c98f170c9a198c06687810f5e19e41f7806f1f3d03360048f1704b6097c01985571bed0216004805f1e2e0d2c23e835901ca39e401f815f05f2009c0d1406f80121304264840f1f1d00b60048f17005a00247c98f990c9a24ea036cf35006b0bfc7a8402d80123c5c0168f93005e00047cc864d0cc60a7c2678679103e1de43e094d7069618bc0368f5103460bfc05e8f35055600d47b7406d80123e640008d3d018e11e424c84bf0c5618e40398289040e096436485670aea12247c7403586b2160c73c402f801200bc721806d006900be004806f1b3600d47218261055a00ba037c009006a390c000806f2a8a002472180011f262914099852913e6006c4d3406f801201b617580cc806b002478b81a3001209447218df700023e4c098852900da366c7cc80351f1e010c0378f6f053a0c2479a82ad0c862702037c0090086000469e82b503aa190c4e082931e6a2cb426f93cc80db00247218f931bee3e643268663053e133c3b940678612390a017c3091e690006004800101c6366c0378f8f1f26132c272802f028637dc2848c7300362bda017c009005e0c6c0338f9d050e18cc0378f991f1e3e4c0968e430a5200d46fb830501de3d42033c00901c6) (ReplayFast.packedGroup 6 0x264041801b003e2c3a04cc0830132009c00d801f023626b4a3d880f0f7653cca3c411b89c60266041801b003e2ba2041c01f062100be0498aee803f00bc041801f004e02642178af3009642c436e8315062e044e02a82910225026601385c12162006c0038883018e0b1c18f846102a61c042d686dd1f722b64121844f29e637f43d886b30d621e6c2ea8b0b0672006408880548107138c017c5cd003f18040098027003e00bc56e899f28f6046c402880f08c648648398749013217a4379811d0e16280c35390cf15c900be00f80270b76004c00388830212031c017842f27b2201c3fd8083158a5094a3184368107004c4078749100e1fec2a9846102a61c048a18019159e1b4c97988ff057a020c0d8811115e222dc228402f803e009c2dd84611ade46ac40387fb0e024864017911b02f609fa00fc6010026009c00f94ff036e4c8c2088803100e203c3fd90bd0f7607fc3ee80130c2a518c4bf839b159d06de23087d500262bbca7f801308c21f5450a8225101e1eec00994ff08c21f540ff8a14803f004c56e81b708c62b3436982e915c632cc00f8a0c85d32b743008027112e4c8a0dbc01b004e1f545718547004e17043f1880f0f7620147eb88030fba006c174830b15c20c640db852505e10c2e255801b114e243c6b4852d15ca042418583df1b6e37fc234402f8362046c3808207000e0b1c88d897f0b3e00bc9ba82e706ca18bc15981ec8237006c1bb8acc813325e42c88a0c804f026400d8aff004e16f408d848b15bd046e08d8098868f49c48b64099804e2bac04c89a3068e30c48e8812b100646ac63d4347804e2bac04c89a3072e518c628845918f60d5c04c89a315d6009c8548c5084db0c6c02a411b8036518c568802729e61ee485091ab15fd009e0138c7880ab0d2c00d826d00aa281c55594511006203c3cd87bb07e628c48818a81153e0b1c18f946307a60d1a02ac26d0696006c2de8aab069a0d548a283f900aa173c35386b1154e17240c78ce5071e01ec448811a86ab09b41a5801b155618042de88cd068d0d361a5801b155609b454d86b3069a02241a3434d8696006c54d834d010e2a021a6c34b00362dec555434b869609b45508083162e0d341aa805508b22e741abc5fd10310d561a69463068d0d462b089e8869b2a840418b1703ea437c136434b81062c5c550826d038225cc4f2810b13750c462368af48243144c0904199833215441884349967e016c61c4347953a006c5bf4343a572130a19dcaed00260cfa19bc6dd0d3d0b7e16f8336866306bc0c281ec844b452c0c48224801300244944329801236fa192c009125d04860048120809b00240264175801205d2191c00907250c160048944851f002414742dd80120b7217ec009120d05b6004816c85f7002446742f9801219c217bc0090c590bd600484ac8537002414d42f18012236a0e8c00903a1031600480c48043002401042e98012276a172c00913050b660048cd485a3002448142cf80122162166c00906bd0b1e0048916858b002420540078012001a15fc00907850aa600483a082a700240a942a780124dca14ac0090d150a2e00492d68513002488542878012375a140c0091be909de0048f4a84e700247684271801238fa135c0091f2909960048d9c84bf0024722425d80123b6212dc0091ba1068e00481a284b300247424257801235d2119c0091a7108b60048f80843b00247ac420f80123b3a0fec00919d107ce004843283e3002421841dd80123b6a0eac0091e61073e0048df2839700246a741c3801236f20ddc0091b2d06a60048e268317002474c417f80123c920b0c0091af905660048d6682ab0024720414b801236ba0a1c009086904ee004842c824b00247a4410380123d32075c0091c6103a60048f4e81c7002479e40cd8012355a065c0091c7103260048e0a817700247b440b58a762c1a058c6d3003d026663c801315d5024e00d8013190d01b60a7829680d7002428e406780123b4a02ec3f107ea283a02acb8b00362a7a029c0091d8100fe0048cea806f12f42d7806b0cd900d6394801b0026115421b4033800200140178033001218bc01a8f131c3e3c64182852901763c0201ac0090c5e00dc01a8d9d1aae365c33d8663060a14a46c2869505d620cc1328d4e806b0024317829f11d21e043d780351c8a38fc26784c2806b002414f862f00aa00fc01a8f94807f18bc47487810f5e1cbc3bb87f9053e19ec331868d1b96130c34a860b09a20c2c08789bb107a271201bc0090ca639047cd8f910cf60c147a782eb1bea03ac28592e2806b04cc12e4033800a00d40048033005e00140008ef71c4e00243178f331e6e3cc4331867b060a14a4791869505d620cc1328dd6806b4d349a786dd0c5218d433580350e3217a42f78037165a1fbc9c183bf01261aec36040378012018c01b803f16be017201fc5c92a7100de01f81dd015100d6004806307820ec41dd804d01264d4481386c0806700cc0048273005e0014000862f006a00dc7228f950c7e056417582fd1ea500de004867b061238fc2818daf05d60bfc7184035801200d2019c009005e00cc14980359c3e0c2478c4033801239041848f9a805f002401a803304e60014036805f00a600dc14781a3079e4cb40638067123a486420281df00ee0a4416b8683003618e446f92010eae)) (q (ReplayFast.packedGroup 6 0x304c19640998a0225cc2e580a30132039410081811fb208c204cc32d02c6063c6b68230812323545458b55235620147eb8091144e035c5b6820116a203dc3938441168502465aa8a8b11aa14040c08211046246fc3c98b43228a0802017c27702061324074402b800a00ac230802f01222b740098c5881230c6c017809115e607ec01584370602111c148809901fe29cc1e3879d0f4a0c444ff8318813301541008401035a0c840bf811f04390246015802f086e111c18d80990122080204cc291086e0c0407f82bd078e1e84850801323562bd2048c8eb062100be0158461088e006c0178315159a02441008837122a02d2048c01b11460c5407f8a0b0b7e006c5fe8ada805f00ac048831908c2111c18d801b0132026c45380ff005d026e04c805507b2006c23487b10f721e443d190a10b7a0aec13a80b104160c34187861d021214a47e288b301fe285204cc05507b2006c4eb80ff04ea11a450c816f0f61024600d802b08c2111c10080910876034c136409187a216f408c831b0036100448a802f81622832015c02b005e006c4eb809b047228642e2831507ba1b4c32a8ae70892026458781cd0b1a101445581630d4e02945858a5b0121026e00d89d7062a03f403b8ae702b60262017c02b062a275c3698af30622183c017811701fa29cc06c80770b8a44742e68a1d063a44a43538191040100be01589d7005e2bcc18a823914e608e418886d301b2447450e81510123171c120903f07061c62017c02b15e6275c18a802f092e322c08b823914e603640d290ed062100be2e3849309ca1384048809b0b56045c0a2836880571f54260812d0026070c0178acf02e208e415e80d90da6069457a86012356495c55f8803100e28743cd87fb217a171c7d991950d32453c357802b074a078c18f828883c70af40098acf006a495c50e911903c62bb20e1c1ff038608e432a41ff838608e406c80130b7a1f5401a944f16122b6c50d81e3160a44648428a4083c7150c11641c380ee00d41074171a5820c0408b807701fa004c56786d315ba0af406c81710402100c1a082cc82e32b7457a86f910b61a9c0c888b682b7054c20240fd922a03fc41b40bf8a5202fc17980cd0a52031609a814a817f15242948663017e193406688e9053e4b5205fc5490a8a14a46638e231aaa1ff414c8135051a0a8470c8dad1c0638741758e1b060638841d8940703c6101204bc88f055601b627b93251fc1015e33b8054807f4c7414f8170805300a412682510346015c0364029805200fc4ba406d80da18ba02bc029017e012402b403f805202fc024803f00af0c6c07e403f8c5e053c23b8297009200a42fb85f10bd63f8c3438689066e080c0a6831b07221c642d089b6806700d44b84029812e0c6c00080330cbe025c146803f018a08fc1828067038640245d8818b02b20b940b3825d00ae00a42678342818b00fc4c080330cbe136404b80052432123486d82b1054a136c120871902b616cc0d892790452058c19481ff085e00bc0878485018907fe00d83dd15b60c546b68ad682b7090c06c80528067025c18d8032812f11dc01f809703460b6402a8677004e056c14d824100d61c641d885a082b718bc079c15105a9025e4c0803f8a3200fc04b80f302b611dc0a7845d052d056e18d8097807e025c126865f0706025c23b865f05de07fc26c804905620a9426d903f201e12740ad818f1325056e121815b0d7e529475041ff812e11dc32f824d007e0a9460d8382812f01247f18097091a00141924097807e01cc34d91bc807f145c0248519128e250c2d185650abe078416e803f04a20304039862f004a48ac04b84e8807f00fc4a141e18abe1ae4807403f829e00fa086c31b021906de0518026801300240bdc4e5004d0526571801b18a9049636e81bd16dd038e053802681bb3f14002408fa33e0152041c4f7003f45840134005803e009c0a4800500aa023c2e0867701ba020c18a40dd811e006c01385c1000a01541f88149003e102406e8adb006a513a06ec08f000a015401386770b820fc400f84491fce465a047c00500aa05240138311086e023c300867707c231bc2a985470a9a10bc01784c70675023e0a48437000a015401385c10cee465c427875b011e085c15e408f803e0c44579860f0df2009c2e08149086e001402a8677232e211c83983e10db2322c3698db50d4e023c8678ce50c22404419f803327aa0c62047c149086e0c440028055003e009c237808f0cee23ac359876115e5032e00d8b0f0f4e0c5205ac5331f6e006c56d82db143500160a4801f004e04942238153062e0c6c15d817b016a0c6c18b8311085e1be40028af31fa64f642a9833b100629143d187dd0e5a00bc2ef8412800b0c6c18b94ef01ba1ea43c782e304aa001205ac2bb088e102400d81b7062a26ac1ee80cb01c6043c34180b4836f006c2e08bfd15b626b42a98bd882f70c5c00f8409024a126449e8bfe824b04940a9c31b05620012092c149003e102409281b1006a052406c80ba824b0524092801e81b318dc06c412588120c5c01a82050576049204cc449013105260438153010e009c36e8463037a015438c85ef0bee48b411b814904860fe438781e10b920a6c807800882a70fdc4c6831b054a001208dc31700a9036621b83e3057902661ee80ba810703647f294ec803f) (q (ReplayFast.packedGroup 6 0x28c1608a27258e4bcc3538211004e15f42e380b9065d003e017860f003625cc00780d701460b042df8abf04021b4c0c492c702c6200c40386a70f361fec85e91950d3201c400080db063e368408d40ffa62e0dba07bc01b0d4e03dc2be8c8a81fb00e40be888281cb140400d80a701ca08c430485b700ea303c1fe80f70ade15ac0b18481259103de358802e81cb172c00d89630abe1844395848d031e047460784570b9a45d49fe818681670804072821b005e18048d58fb70f1a1acc402880720a61fec07b818d15ba309c1098b45036a058c62b821900aa0fac60f8605004e530c0598115029103dea31802f2356201440187dd04021e345678b4503ea2d9461b8bd50bba034407e80f7186503f607281810c22009c93e9473186903de56780df01e7004401c40eb83ba03a6008823e81c31b6c2d740d9875e0eb206ac2d103a21a82058caed0aa22bca020c5530a9e0cfa017c0410036323c1888603149a07d401780270b7643ac401812b1f5630ec06a80b0805f02c42238041003600bc6088311149a07d464788191fb2200c646812b1f56087c1108c3b033e045436e93dd149d02c6020801b005e04741888a4d03ea323c40c880302563eaca488c3a805f010400d8311149a323c017823d14ea27940858312805f010400d80e1187600bc1888a4d191e451440c880302560364058803913da293a070c04100360c4452681f521be323a017c04100360c4452681f5191e180c01385bb21d6200c095923f0082006c6478603004e16ec875880302560c44526802f0072036600d916d0216316c4f2914514e90356020801b062229340fa84470442042c01780388083010457a80d515b60364526802b00722c3c0708a1b01d22c14075807715d103ae1ed84491a3103a606c8a4d000a2c3c0708a1b0b7e035456d8af5005600e486d8a4f0a96225c31140e1808203645268005161e0354015803915b62bd40d8910115d216f422481570baa546402a945b0f7237f485086a71f5a4f14586857d1609036658780d515b64a0457a40d5a8c6036452680d515e90216042800481b354dc020c0d901c2293458782390072010456d8af5000a0214527854b266e203c3dd9463235e2ba2042c08522c1038657a80d528f2010658780d915ea0104070812d047e0014a7987b921423eb4a508b0d03022c12070caf501b200e411c928114990366008824281ab006c5748b0f01aa00e4288831881ab006c587844d0dda507c5278a1b289a1ec4401913928f60154454802681a7172c01340b5855e0caa051ca8700362cda04ec00f00362812008c31901460274008800902a209f2008c319002240240008151028e09740c583090191004618c80a30021027618c80a3063611dc008c0f30001002e04e80108003002406980b50c5e000400581a28003034c05a862f051a00e400084bf00160bc407082e101b20352070c25b026a095a005c28d054a002a06cc03900160a040e784cf018a009c8b08816818b04cc0624073837601cc13840d38052551405ac0a3063611dc01481a301a602d4035800a81a70c6c02a855f063611dc0d1802900d60a6c2d0845f0b6a0ee41db8169094502d622f85b5094d01ce099812f039d00b6643801b160d003e15e8a26801b0dfc0bb400b84da015400483170052002c0139011001a012400082f105b2133c05a400da0224724039400b80120c5c014803901d2034c01682e5127a002c9f485c7092a04a4a6481c9044e069c0d182b1001d002e06c800b001a049c454824281b3474c253865b00e5034e0048317005200e4069954523a60bc417e81330262072a069d3e90b8e07240758009062e00a401c800901a6038406c89ea81d7002418b80292a8903a61e7826d0072002408d862f00520adc26c91d320224fa42e384e9039216ac3de80e101d213c406980d90266097a074c03904860b92070c1d504d60bfc0818309124e09c206cc039026604d40d4814b05fe01241b080ea81a705841328309019902d606a82568147053c0a6831901c2002406080490052041204dc26105e5024603382730992059a047c4b3004d014624c8051059652ca044c4051246014a01cc089132e023c01c8091003626ac104899f089a05744d64091811e0854129408f811e091ca318248811f092c044c42f003626ac0028089133e023c4d489ad03b216f42e781b10b7a10bc00d89ad0d4e266c672818f112249e44ce83530cf9023e044899f085e006c4d5917313590226217801b135600141048883021226b48d5880f0f76023c04889a90d620224a31899c812310bc00d8867030202444d2408f885e006c4d394631152023c4ce4091a356200c3ee879b058e0c7c2308701085e006c95891c712b2518c2ca899d07ba0e9418383a280f32d3c00d8a90805f518c03c8af5149e316c647831116aa00bc0518027199220148298857063101e61888af518b607ec5aa809b1906323c2de8603012202c403c802681372d5457a860d191e16f404d402f9906323c5278c5b012229140138319093200a415d802e816311cc62d40a59f6e0802051d161096617b4432897281371e6440188050fba150c08a92a9238e2acc2954099831e0cb2048c091013222b457a91ab12e6201405181811fae22dc5789433205502660488973013201042e580a3030232342de8fd90402) (ReplayFast.packedGroup 6 0x200c3ee86dd005623ec2ee88531b6e48642e980510dfa0cb48958691034502660058add01fa004c01580f3013204741119219002100ae0798071020600ac085801b0abe1724002802f029246ac2a5880f0e92071a085cfad101e1d240798071021605242a581c6821700ac0428102805701c40798011021600aca508551101e1d24927410b802203cc06b85bd0216058c02d909915b9042e08186dd002203cc06b80710216006c7d6880f0e92045482f949b01a504567d6880f0f76174c7ec948d15b9042e0da855f0b920864308849b020a15fa081c103002504164c585af013e022a00dcae50036315a081c0fd020103e62e480f88133172404c410180162b7207ec02f06ee173207cc18f0662135204ac035012903de047853c81c300d407040f1811e14e2075c0d700b5027e096809e815304b405440e5825a040206fc12d024d036e096819481af04b411f40c9825a090a05cc12d0c5d00e60db8038816703e401c40af829e00e2056c0f1007102ae11c8038807f01c401f40a78dfe13f2050c5ff0d55026e159809a813f1304056409d89821292013c4e9004d0256270802681271234013408d8922009a045c4dd004d0206247802680f3137c0134075812a009a034c09f004d015e2e38026809712dc0134035896a009a018cc3300362b4a015cc5300362b82010ca6100362832009c5d7184d004651e8b42801f30d400d8ad48017006c007801300222d0ca31800a802300bc00d800f002600445958fb716a5004600d8013001e2d4c008809d0c06002c017802b147e00d41fb80550e0e009c1c080210062518c5a140318036004c0078b53013a06244029053100616fc11e86150df200c494140358016518c017801b0026003c5a98011013a0624402905310061e8c11e8b43031a46fc3ed86f90d4e058c1c7831f04ba27a4181841480634b140fe80308057006c009800f16a6004404e8567042219ca008c0130036002c8a2800f16862d4c0088a3f22e600ba008c00b036a0fe40178013058617242af81c1001e006c5a983970dba45143878b43088e0d5a007c0130016006c007802b036a00d44b186dd00221724025805707f2290c0c782c3037207b4046814509fe14ea02bc01b006a303c007800b005606d401a86dd00224f74013802f0026518c35985cd05be23cc3d68163069e086402b87608097006c01a800b00560044017800f036a1b749ee8963002600e411f804b0216047406493b700d202040334011803600d40fa8c8b0022445c6074011802200bc025c039006a00ac00591450b9a45b43b687a520a6004c16f83f9068e0d443ed4035801600ac00d802f006a009c2dd8079228a01d4025816304f235b462b404b80ea00ac0058079228a06d40258035004e00bc00780130036004401c823f0a6207ac62b859d23d243640e240798026006c03a86c5275603aa03ac035004e16ec84c81630096002c015801301d2443a025c603006a009c2dd90eb100e1fec017802b00160f3c1fc83fb00aa19dc2c486b3040100d6007800b005606d42e586dd16de17b48b0402b8016006c4b98039005620640558803025645b4a13402b92e600e4085801b14e606848f5876d0ede414c85e917100aa036c017400f8056003c016801b14de25cc05580388057002c007801b005a00d422c802a806b003c016801b005e002c1cb917914de0d5c015c0b3228a0522002c1250009003e0088039021e149c00780138016021c005801b060200bc0028013037a00448a185cd243217bc2fb922d0486172c1fc907903f2022c0b1861b1915008600d833b065d003e11f81290191002e00780130016149c00d801100721c7411f81290069003e00780210582001403c8021058200ac01c805500361d54007809300960cec06f800b0a4e066408780050b9600bc03a8c8b0abe501c0d48b25050d01d61f086d3192a02bc42685cd0e8e03f2025c01b12c61b4c002818101ee00bc645860f00ea080403c805507c2228491480af0902058c2e68db90e02012c23090b1057e189203cc0a700020c5a010c0f30016045410d8527025a08fc0948021062a00d62a58e0e8043002c0fa800f0036116c83686ed0eda3f5c0ce85db083a015401380e51901002e007800b004e172c00d80210966436c7e291611152179c2f68055280e01e40498275006a00ac19d803925ea037c14340358126006c5a985bd103200d4403802f04021fec64a91c10ee228fa049c01b086e028a03cc00f22c213fc7e285cb043627b49f34021803600b40498c3521c201e2005c5c109820014007801b00162d4c18a81f5033a474402a876d20a600bc18b886b0002028401c400b89820014007801b0c2a180c87580b9100e246c0518011007208fc2a9810b0a624c240b98c27033e163c2ca8597088e1c04025911b004202cc2cf8bd30cee01540058bd08173180c00790eb100e203c3fd874911fe015418b800100e2028401c8553027d00d63c6802e801f003c009801b086e0af4002802b048600bc03b80b924ca173401a8c8b03f604e4393833a8173004c00d82bd086e0694017824300ee11fc36980d70b9a00d410081fb063a1be487983850112098c3538674801f003c11d8039003602e4085810314aa27941a44103801e00e405c81f5005e47440ce876d00aa414c06dc86b062d02e601c802f0036)))) (q (q (ReplayFast.packedGroup 6 0xe602a818f00ae0fc401c905f04f6016c04a82ed014500e602781e101ae026c00381ed011604149c18717006602ea01ac36505f20032015c461000900961638004802303cc0648263002a197c027886923a60784173805500a2015c126805329520d94006840520fe004407383b3006a0d8a00dc685070d0056079802505e6005406482e4802b098c01280db03c201e402780a91316017c00d8015015a09344c0897501920f3405b8269084e3832012c2f3004a00ac01c80c30cbe013c05a826303c2093429084f909f6018c0d78387020900ae061865f009e027486786a704c602d406a818f004a01c4056800503c2120402a802f0cee012c05980650156400c01540ab8cee170403888b90952135c3e887d3100e21348d5858907e203c2032c5c10d9a48dc37380ab108a2134427812b0fa6428426b91ab0b2a03c483882c08097015432f804f0cee170405a81e1013e262c02f80650d9a1b9c426884f0fa642848a6947b1f8e00b2012c65f009e02d41318025013a063c06a81e703da06c407440258096098c02780c30cbe02d417982e70a42484427d802480970bcc4c04025849a009c05785a900960d8c01280cf0661030e32f804f04c617a4308809d05ce030c32f804f016a48441268387004e02bc2d58363019e07b41c48878819f52a435240c385ce17a428c861101e6197c027809d0bd6179c05a81e1049a022c90880c3070e033c2d781af00c5030e90883870a6e16bc0d893408057197c02780b500560392056c263009e197c0f0824d0e0203cc05680b505e60b9c07585e70bd60be4308828b06ca0dc419a809d0de2501c07780cf01a2018c4db80c281df24f40f581b1003e4d02075c2e7015a1bc432f804f016a03cc380826303c209348ba802501ca06cc06b820702860d941b98371219e07b404e806281cb197c02780b5049a00940d980e500c6027406a8a4281cb07a4a0881ee81b306c4103937503e20d940f640ad815a03cc380826305e60b9c027865f0192036404e861124fa02fc05e40d9a42209344ba806702860cf419a8363015e056460d8133026a4d546d540ad81e61c04131804f03c2036c0548079015a0bcc17389750e2e07ca06ad4a9282242b2068c2f727da06aa058c35301a1002e00580b08007002c00140d1801608aa066c00b0e5902de00581f6812b002c20d406980162bba024c00b161501160058ace806f002c578401d8016283a000c2010c6a18a400e80371366011402486c905520c8c000817b012a0ad430f8c1a800300042f28201008a18a400e89b30c6a00dc02486c906460aa431980ef01e62f8405f82fb01f60c5c30f8055183601a2000c201008a18a400e89b30c6a00dc02486c906460aa431980ef01e62f8428d80010bda03ec18b80550c3e306c04a80bf00d301a404f826680d318d400b84bd01b20d12024c6350c52184494b4045803a00dc31489b301e60804022806900920022034c8fd05a10116022815f11fa064a024c049056a01a2024d55502f500de00e82010c6a18a4024826f019a00dc3648197082e027406982d1006a076c0134037803a00a402480cd281e0c5c02a826f01e62f8410080930ae615ec05f807d066602dc04f81db097a00dc36f80d4819b00a418b8055009214640798be1040218d40668093017e01f4083840d01b5033613782010c6a18a4364809d05520c8c01a861f0db619b200ec51f04de068c01483171302080431a863311fa05d4a3186db0e320b5c17a82cf003a184481d40c181ae019a05fc549020102f60648066816b034c2e4809c80d3076c06d406380d2018a04dc5ab03a6009a03ac40501fd018e03a8024807b00f403180b51ca900f601e80f700162bbc005802d03ee0154017800f8c022b1c6db800e80c700f4175809b199e38cc17f80631c5502d618b809b1ca602d42678d5b007b00f4080809f00ca14f204dc1550cf6198c6e5855b104d008618b85490a8a026c01080b585e60bac6688e531c4a38d4323867f0d1e20ac3bd882111d2060c6ad8e2d00c7093c031934d1cd203449a740218a96151419f854b0a8a152418b82f305d601544eb80f10d260fc405a8021017e055205ac00b118622fc017867b0572194c0759353104e1fdc36788a11616024c72682931c510086031934d1cd24d3c1f380210dba034c01a919a81370c5c17982eb1caa39447198e23017e015418182ff053a392471580b51c7501be0e581310199000600080b901360ab40b680bd018201ba05ec03d017a277c07284f70052146a080c553005902be01a8026808f011c05780b90002026c156855700de05b4060c3090529011e06080af0202011c0b54101818202bc16980b9021a02bc151816b0192126c9fa40fd9d223bac1498ea281e3002c57940ed84ea0c52075c6530a0e03b2068c0d3004235fa056c04b1316009a04cc00b15d90176a31800480a3002c02e402b830a06bc0f54021807a06d40df80a90159004e1d583b100230b1409d8005800a040407e8013038228c43ae8010803713dc07840058b9a00840058add01e600140758010800b03cc017809900363eb440387d10ff600ac000800501a6154c35890cd02350016017800b15ba03f400980d10952168c02880050291034636e81b517d64862028c0f30a96002c56e8601021e547406880fd0026118c04c801b1f5a) (q (ReplayFast.packedGroup 5 0x147c079800f00aa035c0099341017e02dc7098e031c2238546628dab00060a741498d531c12381403c808b0029004e004800100ae068c0798a4521b2031c009400f8012000402b81a3062e25d428f80f3005e015400d8a45017e0234049800f01e201243038021009e08dc11784470192075c0ef804d00f615c402f402181e60004037400f8a96003c034401b8012000418b805500ae068c079801b015a029c31586330a423f8430880210106004403540218012000418b805500ae147c010809c803701dc00d4021808601aa00dc0090002015c0d1805104a2147c07980bf0102028a009c4bb10b9000600482f301e60c5c02a8029019200040a0803500da223a000c00901e600a40648001062e0bac17980211cd2004c00d80548003002407980290192019c18b805505e600ec52280bf004239a4141828502f618a4000809300e9008600480f300520324033831700aa0bcc280803501fa00f42948020807705049aa8034805300bc014803b00e60fe402e9369014a025201dc009062e015401d804b00520bcc02381b100b201ac004831701e6025c1428a45017e02ba02cc267050a19a41198710809703cc2ce80d321b201fa023c03b00120c5c02a82f301e64da406080950aa600d406980af050900ee0148009062e03ec07985010e6e077c0f284450076030404a854b007900ee0798235045e1c5c2f881050b2500a6004831700aa0bcc014803b269a0a3a01dc02900120c5c02a82eb05e603d402c824f26aa0a1452286290c6a000401d80070096018a01dc0b3016a1b02014c00905e60c5c02a829b00120c5c07985010e6e29146db80b70182008401e400981e602e4014804700120acc15680f30a0203240c5827304b2024401d8166808f03cc01480b90012038c28f8029008e0242039c3f9010d01be03980c500dd012e02580f280ef43642d4807681470e1c03b406381a6028c03180ae80ff02fc03f400581b2001205ac40901f102ce2048120803300640024033881200ca056c4092965001e003800481572d9c00240a9854e0012053c4090d05028e3788004813711040024077a1620012032c70100090186103800480bf10840024057801a147a028c2c90009013e03081b10151012e06b80bf00cd00fe03b8004807315d42bb807a806b4c7401f8b48803701440cd40158fde501a008c0c700be037a006c26f05ce0054008826323a6197c027886900ae078412680f3007252a41b2800d006a41fc2f385e901ce006c38c83632a0a038201cc02f23a6063c32f804f10d2015c0f0824d00720264078800b0b7a4bec407874900ce026c0f68071020a071c1c380a700d1) (ReplayFast.packedGroup 4 0xbc5fe802f001200fc00181b1001603cc065831504021b4c1ee81791156015419380488007000c3ae80088007000c07980c90112054c029400b800203cc005802f00ce00040078045001203c42de809901e6002c97d88070ff65094100880f0e92200c3ee80c90362004408983c523e601a401b80dd0f7a0424038813c8023000400480f3019206c400780f10b7a026400592fb100a1f5c0698011011e037400f81230bda13b47d39509062e009c058829103be3ca2008c001001e011400480f10b7a0264079800b25f61b4c40287d710061f743cd80cd00d2471c2978595062e0154058829102ca0e9c18f80330049003e000809901e6002c00480f10b7a4bec40187dd08c606f436e8085019a01a46b491c7095254dc01180d30191002600080f301ae0304005809500b6154419740038c6e00741f180448003000c004831701e6015406080bd001e01f40dd920b013e33fc0d880090002015c0d1831712ea260407980112416027c1178949002e075c0ef804d00f6017c34e92190739003e07980030182002405e81b100020c5c02a8057034625d404180d30026009c008822f001e2522009c00900020c5c02b851f0b52168c045871104cd003e06980090002015c0d1802703ae077c026805f0e2e029c2cc88b880070024000831700ae))) (q (ReplayFast.packedGroup 3 0xddc0184005805e16f48a5880f0e921804004800d0056000c0d880ab00ca018404d8efb021203cc2a88137027a01c418b805510de034c0028266801b00bc005824500020044100800b005e1be4007800300120cfc050844b1a82289435386b10092157c2e4818f219e339425085e9001a00e402a921903be501c0354011800200bc0058fb70d660cfc0508d40801f0024a9b800101e6003c0208066801f002401f8033001600bc8d48001001200fc01786f90006034c00781b101e60cfc01687590a8a0c5c02a820d01da0752007c009000606c400780d3011e007c2f685f50b5e1c5c823400f801200fc019800b0b82) (q (ReplayFast.packedGroup 2 0xbc000820107d21784017800104021acc00583e900120034012831f08e21ed43fd86050972017418a40018012000c0d8800d005602ac00380c7004a0c7c0328061015200bc005809b0032000418a86d307ba53cc22787b10f6a1e6c3fd833920c60154088804880030004006800900c2026c017800b000a) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35980 : (runProg 6 (evenMask 217) (s35980,get4 s35980 0) p35980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6293 := (m.poolC false [17, 18] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6381 := (m.poolC false [18, 51] [40] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 30] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h64 h78 h87 h88 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s35980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),(R Z4892 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5602,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z7024 u104 104) u119 119),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z162,Z4056,Z162,Z162⟩,⟨Z971,(R Z5057 u78 78),Z971,Z971⟩,⟨Z1731,(R (R Z5763 u96 96) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2725 113),(R Z7294 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z296,(R Z4332 u96 96),Z296,Z296⟩,⟨(R u23 Z1162 23),(R Z5166 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1943,(R Z6366 u30 30),Z1943,Z1943⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7414 u30 30),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z484,(R Z4676 u112 112),Z484,Z484⟩,⟨Z1349,Z5354,Z1349,Z1349⟩,⟨Z2204,(R Z6801 u116 116),Z2204,Z2204⟩,⟨Z3496,(R (R Z7770 u30 30) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),Z4924,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,(R Z5638 u112 112),Z1503,Z1503⟩,⟨(R (R Z2459 u16 16) u64 64),Z7074,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z184,(R Z4140 u78 78),Z184,Z184⟩,⟨Z1009,(R (R Z5078 u78 78) u96 96),Z1009,Z1009⟩,⟨Z1779,(R (R Z5855 u112 112) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2934 113),(R (R Z7316 u16 16) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z341,Z4488,Z341,Z341⟩,⟨Z1255,(R Z5212 u96 96),Z1255,Z1255⟩,⟨(R (R Z1993 u104 104) u118 118),(R Z6514 u116 116),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨Z3321,Z7491,Z3321,Z3321⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4758 u78 78) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1382,Z5383,Z1382,Z1382⟩,⟨(R u107 Z2230 107),(R Z6863 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z828 u96 96) u112 112),(R Z4961 u112 112),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z5675 u112 112),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2519 113),(R (R Z7140 u30 30) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4170 u78 78) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1056 23),(R Z5115 u78 78),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1837,(R Z6086 u118 118),Z1837,Z1837⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7353 u16 16) u30 30),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z380,Z4532,Z380,Z380⟩,⟨Z1301,(R Z5256 u126 126),Z1301,Z1301⟩,⟨Z2050,(R Z6630 u104 104),Z2050,Z2050⟩,⟨Z3378,Z7590,Z3378,Z3378⟩⟩,⟨⟨Z565,Z4792,Z565,Z565⟩,⟨Z1403,Z5447,Z1403,Z1403⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6925 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z908,(R Z5002 u96 96),Z908,Z908⟩,⟨(R u127 Z1614 127),(R Z5723 u126 126),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2575,(R (R Z7183 u16 16) u116 116),Z2575,Z2575⟩⟩,⟨⟨Z263,(R Z4233 u112 112),Z263,Z263⟩,⟨Z1114,(R Z5140 u78 78),Z1114,Z1114⟩,⟨(R (R Z1884 u104 104) u116 116),(R Z6234 u16 16),(R (R Z1884 u104 104) u116 116),(R (R Z1884 u104 104) u116 116)⟩,⟨(R u60 Z3054 60),(R (R Z7379 u16 16) u118 118),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z455,(R Z4568 u96 96),Z455,Z455⟩,⟨(R Z1333 u30 30),(R (R Z5305 u112 112) u126 126),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6765 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3452,(R (R Z7701 u30 30) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z609,Z4843,Z609,Z609⟩,⟨(R u60 Z1422 60),(R Z5483 u112 112),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2311 45),Z6982,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 Z663 109),(R Z4906 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1466,(R Z5609 u96 96),Z1466,Z1466⟩,⟨(R u45 Z2336 45),(R Z7058 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z166,(R Z4082 u96 96),Z166,Z166⟩,⟨Z986,(R Z5062 u78 78),Z986,Z986⟩,⟨Z1755,(R (R Z5772 u96 96) u126 126),Z1755,Z1755⟩,⟨Z2754,(R Z7300 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z300,(R Z4352 u112 112),Z300,Z300⟩,⟨(R u23 Z1167 23),(R (R Z5176 u78 78) u126 126),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1956,Z6406,Z1956,Z1956⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7444 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z495,(R Z4733 u78 78),Z495,Z495⟩,⟨Z1353,(R Z5361 u126 126),Z1353,Z1353⟩,⟨(R u43 Z2213 43),(R Z6833 u104 104),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3506,(R Z7774 u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z758,(R Z4932 u112 112),Z758,Z758⟩,⟨Z1509,Z5654,Z1509,Z1509⟩,⟨(R u113 Z2506 113),Z7088,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z188,(R Z4148 u78 78),Z188,Z188⟩,⟨Z1018,(R (R Z5083 u78 78) u112 112),Z1018,Z1018⟩,⟨Z1784,Z5990,Z1784,Z1784⟩,⟨(R u60 Z2947 60),(R Z7322 u16 16),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4493 u112 112),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1267,Z5236,Z1267,Z1267⟩,⟨Z2006,Z6537,Z2006,Z2006⟩,⟨Z3325,(R Z7525 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u43 Z530 43),(R Z4762 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1387,(R Z5398 u112 112),Z1387,Z1387⟩,⟨(R u107 Z2238 107),(R Z6872 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4981 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1573,(R Z5688 u112 112),Z1573,Z1573⟩,⟨(R u49 Z2524 49),(R Z7148 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4184 u78 78) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1077,(R (R Z5122 u78 78) u112 112),Z1077,Z1077⟩,⟨Z1849,Z6118,Z1849,Z1849⟩,⟨(R Z2997 u126 126),(R (R Z7357 u16 16) u116 116),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u88 Z387 88),(R Z4548 u126 126),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1306,(R Z5266 u126 126),Z1306,Z1306⟩,⟨Z2056,(R Z6694 u118 118),Z2056,Z2056⟩,⟨Z3399,(R Z7597 u30 30),Z3399,Z3399⟩⟩,⟨⟨(R Z587 u16 16),(R Z4803 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1410,(R Z5454 u96 96),Z1410,Z1410⟩,⟨(R u107 Z2272 107),(R (R Z6929 u16 16) u119 119),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3980 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z930,(R Z5010 u126 126),Z930,Z930⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z5733 u112 112),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2616 113),(R Z7196 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z269,(R Z4248 u126 126),Z269,Z269⟩,⟨(R u88 Z1123 88),(R (R Z5146 u78 78) u126 126),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R (R Z1888 u104 104) u116 116),(R (R Z6257 u16 16) u30 30),(R (R Z1888 u104 104) u116 116),(R (R Z1888 u104 104) u116 116)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7388 u16 16) u116 116) u118 118),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z465,(R (R Z4582 u96 96) u126 126),Z465,Z465⟩,⟨Z1337,(R Z5317 u96 96),Z1337,Z1337⟩,⟨Z2175,(R (R Z6773 u16 16) u104 104),Z2175,Z2175⟩,⟨Z3458,(R Z7733 u30 30),Z3458,Z3458⟩⟩,⟨⟨Z613,Z4853,Z613,Z613⟩,⟨(R u60 Z1426 60),(R Z5497 u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),Z6994,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z693 u16 16),(R Z4912 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1489 u30 30),(R (R Z5615 u96 96) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2360 109),(R (R Z7063 u16 16) u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z174,(R Z4104 u112 112),Z174,Z174⟩,⟨Z992,(R Z5066 u78 78),Z992,Z992⟩,⟨Z1770,Z5790,Z1770,Z1770⟩,⟨(R u23 Z2803 23),(R (R Z7304 u16 16) u119 119),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4430 u96 96),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R u23 Z1172 23) u24 24),Z5193,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z1965,Z6422,Z1965,Z1965⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7453 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z505,(R Z4741 u96 96),Z505,Z505⟩,⟨Z1357,(R Z5371 u126 126),Z1357,Z1357⟩,⟨(R u43 Z2219 43),(R Z6844 u118 118),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3536,(R (R (R Z7782 u30 30) u104 104) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z773 u111 111),Z4940,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1515,(R Z5663 u96 96),Z1515,Z1515⟩,⟨(R u113 Z2510 113),(R Z7098 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z192,(R Z4156 u78 78),Z192,Z192⟩,⟨(R u88 Z1026 88),(R Z5091 u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1807,Z6046,Z1807,Z1807⟩,⟨(R u60 Z2958 60),(R (R Z7326 u16 16) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z357,(R Z4508 u126 126),Z357,Z357⟩,⟨Z1278,(R Z5242 u112 112),Z1278,Z1278⟩,⟨Z2020,(R Z6550 u116 116),Z2020,Z2020⟩,⟨Z3339,(R (R Z7533 u30 30) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u107 Z545 107),(R Z4774 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1391,(R Z5433 u96 96),Z1391,Z1391⟩,⟨Z2242,(R Z6898 u119 119),Z2242,Z2242⟩,Z3614⟩⟩,⟨⟨⟨Z87,Z3864,Z87,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4989 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1578,(R Z5708 u96 96),Z1578,Z1578⟩,⟨(R u49 Z2528 49),(R (R Z7163 u116 116) u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z4208,Z247,Z247⟩,⟨(R Z1090 u87 87),(R Z5129 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1857,(R Z6158 u119 119),Z1857,Z1857⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7363 u16 16) u30 30),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4558 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1311,(R Z5271 u96 96),Z1311,Z1311⟩,⟨Z2064,(R Z6725 u104 104),Z2064,Z2064⟩,⟨Z3418,(R (R Z7601 u30 30) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z592,(R Z4828 u96 96),Z592,Z592⟩,⟨Z1414,(R Z5464 u96 96),Z1414,Z1414⟩,⟨(R u45 Z2300 45),(R Z6937 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3654⟩⟩,⟨⟨⟨Z141,(R Z4009 u96 96),Z141,Z141⟩,⟨Z934,(R Z5015 u96 96),Z934,Z934⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z5745 u112 112) u126 126),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u60 Z2637 60),(R Z7248 u30 30),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z276,(R Z4275 u96 96),Z276,Z276⟩,⟨(R u88 Z1132 88),(R (R Z5151 u78 78) u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 Z1904 45),(R Z6262 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7393 u16 16) u118 118),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z471,(R Z4616 u126 126),Z471,Z471⟩,⟨Z1341,Z5340,Z1341,Z1341⟩,⟨Z2180,Z6779,Z2180,Z2180⟩,⟨Z3464,(R (R Z7738 u30 30) u119 119),Z3464,Z3464⟩⟩,⟨⟨Z617,(R Z4860 u96 96),Z617,Z617⟩,⟨(R u60 Z1431 60),Z5589,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2324 109),(R Z7001 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4916 u78 78) u112 112),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1493,(R Z5623 u126 126),Z1493,Z1493⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7068,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z178,(R Z4128 u78 78),Z178,Z178⟩,⟨Z999,(R Z5073 u78 78),Z999,Z999⟩,⟨Z1774,(R Z5823 u112 112),Z1774,Z1774⟩,⟨Z2916,(R (R Z7311 u16 16) u30 30),Z2916,Z2916⟩⟩,⟨⟨Z330,Z4472,Z330,Z330⟩,⟨(R u120 (R u88 Z1243 88) 120),(R Z5203 u112 112),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1987,(R Z6438 u119 119),Z1987,Z1987⟩,⟨(R u127 (R (R Z3263 u111 111) u119 119) 127),(R (R Z7458 u30 30) u119 119),(R u127 (R (R Z3263 u111 111) u119 119) 127),(R u127 (R (R Z3263 u111 111) u119 119) 127)⟩⟩,⟨⟨Z509,(R Z4753 u78 78),Z509,Z509⟩,⟨Z1362,(R Z5376 u96 96),Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R (R Z6851 u30 30) u116 116),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3566,(R (R (R Z7787 u30 30) u116 116) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z808,(R Z4947 u112 112),Z808,Z808⟩,⟨Z1550,(R (R Z5667 u96 96) u112 112),Z1550,Z1550⟩,⟨(R u113 Z2515 113),(R Z7128 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4166 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1042,(R Z5095 u78 78),Z1042,Z1042⟩,⟨(R u107 Z1827 107),(R Z6066 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2965,(R Z7343 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R Z375 u16 16),(R Z4516 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1284,Z5250,Z1284,Z1284⟩,⟨(R (R Z2044 u104 104) u111 111),(R (R Z6578 u30 30) u104 104),(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨Z3357,(R (R Z7552 u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z554 107),Z4788,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1395,Z5443,Z1395,Z1395⟩,⟨(R u43 Z2246 43),(R Z6919 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z904,Z4994,Z904,Z904⟩,⟨(R u23 Z1586 23),(R (R Z5712 u96 96) u112 112),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2532 49),(R Z7175 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z256,Z4220,Z256,Z256⟩,⟨Z1095,(R (R Z5133 u78 78) u112 112),Z1095,Z1095⟩,⟨Z1862,(R Z6198 u30 30),Z1862,Z1862⟩,⟨(R u107 Z3041 107),(R (R (R Z7367 u16 16) u30 30) u119 119),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4564 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,(R Z5287 u112 112),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6742 u104 104),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z3434,(R Z7688 u30 30),Z3434,Z3434⟩⟩,⟨⟨Z603,(R Z4839 u96 96),Z603,Z603⟩,⟨Z1418,(R (R Z5468 u96 96) u112 112),Z1418,Z1418⟩,⟨(R u45 Z2307 45),Z6960,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3675⟩⟩,⟨⟨⟨Z158,(R Z4029 u112 112),Z158,Z158⟩,⟨(R u23 Z953 23),Z5023,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5756 u96 96) u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2651 u56 56),(R (R Z7261 u30 30) u118 118),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z289,Z4328,Z289,Z289⟩,⟨(R Z1146 u118 118),(R Z5158 u78 78),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u109 Z1924 109),Z6298,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u45 Z3115 45),(R Z7405 u104 104),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z477,(R Z4656 u112 112),Z477,Z477⟩,⟨Z1345,(R Z5347 u112 112),Z1345,Z1345⟩,⟨Z2200,(R Z6788 u116 116),Z2200,Z2200⟩,⟨Z3489,(R Z7750 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4866 u96 96) u126 126),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1442,(R Z5596 u126 126),Z1442,Z1442⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7006 u30 30) u119 119),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z657 109),(R (R Z4896 u112 112) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5603 u112 112),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2333 45),(R Z7053 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z163,Z4076,Z163,Z163⟩,⟨(R Z983 u87 87),(R Z5058 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1742,(R (R Z5766 u96 96) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2726 113),(R Z7297 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4344,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1163 23),(R (R Z5167 u78 78) u112 112),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1949,Z6369,Z1949,Z1949⟩,⟨(R u109 Z3150 109),Z7415,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z485,(R (R Z4701 u112 112) u126 126),Z485,Z485⟩,⟨Z1350,Z5355,Z1350,Z1350⟩,⟨Z2205,Z6808,Z2205,Z2205⟩,⟨Z3498,(R (R Z7771 u30 30) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z749 u16 16),Z4925,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1505,(R Z5641 u126 126),Z1505,Z1505⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7078 u118 118),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z185,(R Z4142 u78 78),Z185,Z185⟩,⟨(R Z1014 u24 24),(R Z5080 u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1780,Z5962,Z1780,Z1780⟩,⟨(R u113 Z2937 113),(R (R Z7317 u16 16) u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z344,Z4489,Z344,Z344⟩,⟨Z1257,(R Z5217 u112 112),Z1257,Z1257⟩,⟨(R Z1994 u118 118),(R Z6518 u118 118),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z3322,(R Z7492 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R u43 Z521 43),(R Z4759 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1383,Z5384,Z1383,Z1383⟩,⟨(R u107 Z2232 107),(R (R Z6869 u104 104) u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z4964 u126 126),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1570 u78 78) u126 126),Z5681,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2521 113),(R (R Z7141 u30 30) u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4171 u78 78) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1057 23),(R Z5116 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1838,Z6094,Z1838,Z1838⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7354 u16 16),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4533 u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1302,(R Z5258 u96 96),Z1302,Z1302⟩,⟨Z2051,(R Z6638 u118 118),Z2051,Z2051⟩,⟨Z3392,(R Z7591 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z573,Z4793,Z573,Z573⟩,⟨Z1407,Z5448,Z1407,Z1407⟩,⟨(R u43 Z2251 43),(R (R Z6926 u16 16) u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,Z5004,Z920,Z920⟩,⟨(R u127 Z1617 127),Z5726,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2576 49),(R (R Z7184 u16 16) u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z264,(R Z4234 u112 112),Z264,Z264⟩,⟨(R (R Z1116 u24 24) u30 30),(R Z5141 u78 78),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R Z1885 u104 104),(R Z6242 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u60 Z3067 60),(R Z7381 u16 16),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z459,(R (R Z4570 u96 96) u112 112),Z459,Z459⟩,⟨Z1334,Z5314,Z1334,Z1334⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3454,(R (R Z7702 u30 30) u119 119),Z3454,Z3454⟩⟩,⟨⟨Z610,(R Z4844 u112 112),Z610,Z610⟩,⟨(R u60 Z1423 60),(R Z5486 u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2312 45),(R Z6988 u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 Z664 109),(R Z4909 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1477,(R Z5610 u96 96),Z1477,Z1477⟩,⟨(R u45 Z2337 45),(R (R Z7059 u16 16) u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z167,(R Z4083 u96 96),Z167,Z167⟩,⟨(R Z988 u87 87),(R (R Z5063 u78 78) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1756,(R (R Z5774 u96 96) u112 112),Z1756,Z1756⟩,⟨(R Z2755 u56 56),(R (R Z7301 u16 16) u104 104),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4362 u126 126),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1168 23),(R (R Z5178 u78 78) u112 112),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1959,Z6410,Z1959,Z1959⟩,⟨(R (R Z3181 u30 30) u64 64),Z7445,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z499,Z4734,Z499,Z499⟩,⟨Z1354,(R Z5363 u96 96),Z1354,Z1354⟩,⟨(R u43 Z2214 43),(R Z6839 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3512,(R (R Z7776 u30 30) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z762,(R Z4935 u126 126),Z762,Z762⟩,⟨Z1510,Z5657,Z1510,Z1510⟩,⟨(R u113 Z2507 113),(R Z7091 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,(R (R Z4149 u78 78) u96 96),Z189,Z189⟩,⟨(R u88 Z1020 88),(R (R Z5086 u78 78) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u43 Z1789 43),(R Z5994 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u60 Z2949 60),(R (R Z7323 u16 16) u30 30),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4494 u112 112),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1270,(R Z5237 u96 96),Z1270,Z1270⟩,⟨Z2008,Z6539,Z2008,Z2008⟩,⟨Z3326,(R Z7526 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4763 u78 78) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1388,(R Z5403 u112 112),Z1388,Z1388⟩,⟨(R u107 Z2239 107),(R Z6885 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4982,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1574 23),(R Z5693 u112 112),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u49 Z2525 49),(R Z7152 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4192,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1078,(R (R Z5125 u78 78) u126 126),Z1078,Z1078⟩,⟨Z1850,(R Z6133 u30 30),Z1850,Z1850⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7358 u16 16) u118 118),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z390,(R Z4554 u96 96),Z390,Z390⟩,⟨Z1307,(R Z5268 u96 96),Z1307,Z1307⟩,⟨Z2058,(R Z6715 u16 16),Z2058,Z2058⟩,⟨Z3401,(R Z7598 u30 30),Z3401,Z3401⟩⟩,⟨⟨(R Z588 u16 16),(R Z4808 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1411,Z5458,Z1411,Z1411⟩,⟨(R u107 Z2277 107),(R Z6930 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z931,(R Z5012 u96 96),Z931,Z931⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5736 u126 126),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2617 113),Z7217,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z4272,Z270,Z270⟩,⟨(R u88 Z1124 88),(R (R Z5148 u78 78) u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R (R Z1889 u104 104) u116 116),(R (R Z6258 u16 16) u30 30),(R (R Z1889 u104 104) u116 116),(R (R Z1889 u104 104) u116 116)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7389 u16 16) u116 116) u119 119),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4583 u96 96) u126 126),Z466,Z466⟩,⟨Z1338,Z5321,Z1338,Z1338⟩,⟨Z2176,(R (R Z6774 u16 16) u116 116),Z2176,Z2176⟩,⟨Z3460,(R (R Z7735 u30 30) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z614,(R Z4854 u112 112),Z614,Z614⟩,⟨(R u60 Z1428 60),(R (R Z5501 u112 112) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2317 109),(R Z6996 u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4913 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1490 u30 30),Z5617,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R Z7064 u16 16) u118 118),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z175,(R Z4116 u126 126),Z175,Z175⟩,⟨Z993,(R Z5067 u78 78),Z993,Z993⟩,⟨Z1771,(R Z5802 u112 112),Z1771,Z1771⟩,⟨(R u23 Z2806 23),(R Z7305 u16 16),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u23 Z317 23),(R Z4432 u96 96),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R (R u23 Z1173 23) u24 24),Z5196,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z1967,(R Z6426 u104 104),Z1967,Z1967⟩,⟨(R u128 (R u127 Z3238 127) 128),(R (R Z7455 u30 30) u104 104),(R u128 (R u127 Z3238 127) 128),(R u128 (R u127 Z3238 127) 128)⟩⟩,⟨⟨(R Z506 u78 78),Z4745,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1358,(R Z5373 u96 96),Z1358,Z1358⟩,⟨(R u43 Z2222 43),(R Z6848 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3553,(R (R (R Z7783 u30 30) u104 104) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z774 u111 111),(R Z4942 u96 96),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1516,(R Z5664 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2511 113),(R Z7103 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z193,(R Z4162 u78 78),Z193,Z193⟩,⟨(R u88 Z1027 88),(R (R Z5092 u78 78) u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u107 Z1815 107),Z6050,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u60 Z2959 60),(R (R Z7327 u16 16) u116 116),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z360,(R Z4513 u96 96),Z360,Z360⟩,⟨Z1279,(R Z5245 u126 126),Z1279,Z1279⟩,⟨Z2022,(R Z6554 u118 118),Z2022,Z2022⟩,⟨Z3340,(R (R Z7534 u30 30) u116 116),Z3340,Z3340⟩⟩,⟨⟨(R u107 Z547 107),Z4778,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1392,Z5435,Z1392,Z1392⟩,⟨(R u43 Z2243 43),(R Z6901 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),Z4991,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1580 23),(R Z5709 u96 96),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2529 49),(R (R Z7164 u116 116) u119 119),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z249,Z4212,Z249,Z249⟩,⟨(R Z1091 u87 87),(R Z5130 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1858,Z6178,Z1858,Z1858⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4559 u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1315,(R (R Z5272 u96 96) u112 112),Z1315,Z1315⟩,⟨Z2067,(R Z6732 u16 16),Z2067,Z2067⟩,⟨Z3420,(R (R Z7602 u30 30) u119 119),Z3420,Z3420⟩⟩,⟨⟨Z596,(R Z4833 u112 112),Z596,Z596⟩,⟨Z1415,(R Z5465 u96 96),Z1415,Z1415⟩,⟨(R u45 Z2301 45),Z6938,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3656⟩⟩,⟨⟨⟨Z146,(R Z4010 u96 96),Z146,Z146⟩,⟨Z936,(R (R Z5016 u96 96) u112 112),Z936,Z936⟩,⟨Z1678,(R Z5753 u96 96),Z1678,Z1678⟩,⟨(R u60 Z2642 60),Z7249,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z277,(R Z4276 u96 96),Z277,Z277⟩,⟨(R u88 Z1133 88),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 Z1905 45),(R (R Z6269 u16 16) u104 104),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z3105,Z7398,Z3105,Z3105⟩⟩,⟨⟨Z472,Z4624,Z472,Z472⟩,⟨Z1342,(R Z5342 u96 96),Z1342,Z1342⟩,⟨Z2196,Z6783,Z2196,Z2196⟩,⟨Z3465,(R Z7739 u30 30),Z3465,Z3465⟩⟩,⟨⟨Z618,(R Z4861 u96 96),Z618,Z618⟩,⟨(R u60 Z1432 60),Z5591,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2325 109),(R (R Z7003 u30 30) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z724,(R (R Z4919 u78 78) u126 126),Z724,Z724⟩,⟨Z1494,(R Z5627 u112 112),Z1494,Z1494⟩,⟨(R Z2456 u64 64),Z7069,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z180,(R Z4130 u78 78),Z180,Z180⟩,⟨Z1003,(R Z5075 u78 78),Z1003,Z1003⟩,⟨Z1775,(R Z5826 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2924 113),(R Z7312 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z331,(R Z4474 u96 96),Z331,Z331⟩,⟨(R u120 (R u88 Z1246 88) 120),(R Z5206 u126 126),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R (R Z1990 u104 104) u118 118),Z6442,(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨Z3317,(R Z7459 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R Z510 u78 78),(R Z4755 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1363,(R (R Z5377 u96 96) u112 112),Z1363,Z1363⟩,⟨(R u107 Z2226 107),(R (R Z6852 u30 30) u118 118),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3572,(R (R (R Z7788 u30 30) u116 116) u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z4954,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5670 u96 96) u126 126),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2516 113),(R Z7133 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4167 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1044 23),(R Z5096 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u107 Z1828 107),Z6070,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2971,(R (R Z7344 u16 16) u30 30),Z2971,Z2971⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4520,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1286,Z5251,Z1286,Z1286⟩,⟨(R (R (R Z2046 u104 104) u111 111) u119 119),(R (R Z6582 u30 30) u116 116),(R (R (R Z2046 u104 104) u111 111) u119 119),(R (R (R Z2046 u104 104) u111 111) u119 119)⟩,⟨Z3359,(R Z7584 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u107 Z556 107),(R Z4789 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,(R Z5444 u96 96),Z1397,Z1397⟩,⟨(R u43 Z2247 43),(R Z6922 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z905,Z4996,Z905,Z905⟩,⟨(R u23 Z1589 23),(R (R Z5715 u96 96) u126 126),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2556 113),(R Z7177 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z258,Z4224,Z258,Z258⟩,⟨Z1101,(R (R Z5136 u78 78) u126 126),Z1101,Z1101⟩,⟨Z1863,Z6206,Z1863,Z1863⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7368 u16 16) u30 30),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z429,(R Z4565 u96 96),Z429,Z429⟩,⟨Z1322,(R Z5293 u112 112),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6745 u119 119),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3437,(R Z7693 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z605,Z4840,Z605,Z605⟩,⟨Z1419,(R (R Z5471 u96 96) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2308 45),Z6961,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3677⟩⟩,⟨⟨⟨Z159,(R Z4031 u112 112),Z159,Z159⟩,⟨(R u23 Z954 23),(R Z5042 u112 112),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5759 u96 96) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2682 49),(R Z7263 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,(R Z4329 u96 96),Z292,Z292⟩,⟨(R u23 Z1159 23),(R Z5159 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z1925 109),(R Z6314 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u45 Z3125 45),(R Z7406 u116 116),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z478,(R Z4668 u126 126),Z478,Z478⟩,⟨Z1346,(R Z5350 u126 126),Z1346,Z1346⟩,⟨Z2201,Z6796,Z2201,Z2201⟩,⟨Z3491,(R (R Z7759 u116 116) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u45 Z628 45),Z4870,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1447,(R Z5598 u96 96),Z1447,Z1447⟩,⟨Z2329,(R Z7011 u116 116),Z2329,Z2329⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 Z659 109),(R Z4904 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z5606 u126 126),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u45 Z2334 45),(R Z7054 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z164,Z4080,Z164,Z164⟩,⟨(R Z984 u87 87),(R Z5060 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1745,(R Z5768 u96 96),Z1745,Z1745⟩,⟨(R (R Z2731 u118 118) u119 119),(R (R Z7298 u16 16) u30 30),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4349 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1164 23),(R (R Z5170 u78 78) u126 126),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1953,(R Z6381 u116 116),Z1953,Z1953⟩,⟨(R u109 Z3151 109),(R Z7435 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z488,(R (R Z4703 u112 112) u126 126),Z488,Z488⟩,⟨Z1351,Z5357,Z1351,Z1351⟩,⟨Z2206,(R Z6809 u30 30),Z2206,Z2206⟩,⟨Z3500,(R (R Z7772 u30 30) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z750,Z4926,Z750,Z750⟩,⟨Z1506,(R (R Z5645 u112 112) u126 126),Z1506,Z1506⟩,⟨(R u49 Z2496 49),(R Z7079 u119 119),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z186,(R Z4144 u78 78),Z186,Z186⟩,⟨(R u88 Z1016 88),(R Z5081 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1781,Z5978,Z1781,Z1781⟩,⟨Z2942,(R Z7318 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z347 u87 87),Z4491,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1258,(R Z5220 u126 126),Z1258,Z1258⟩,⟨(R (R Z1995 u104 104) u118 118),(R Z6533 u30 30),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨Z3323,(R Z7522 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u43 Z522 43),(R Z4760 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1384,(R Z5385 u112 112),Z1384,Z1384⟩,⟨(R u107 Z2233 107),(R (R Z6870 u104 104) u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4979,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z5682 u112 112),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨Z2522,(R (R Z7142 u30 30) u119 119),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4172 u78 78) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1067,(R (R Z5117 u78 78) u96 96),Z1067,Z1067⟩,⟨Z1840,(R Z6106 u16 16),Z1840,Z1840⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7355 u16 16),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z384,(R Z4535 u112 112),Z384,Z384⟩,⟨Z1304,Z5262,Z1304,Z1304⟩,⟨Z2053,(R (R Z6658 u104 104) u118 118),Z2053,Z2053⟩,⟨Z3393,(R Z7592 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z579,(R Z4794 u112 112),Z579,Z579⟩,⟨Z1408,(R Z5449 u112 112),Z1408,Z1408⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6927 u16 16) u116 116),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3934 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z923,Z5006,Z923,Z923⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5727 u112 112),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2579 49),(R Z7186 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z265,(R Z4235 u112 112),Z265,Z265⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5142 u78 78),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R (R Z1886 u104 104) u116 116),(R Z6253 u16 16),(R (R Z1886 u104 104) u116 116),(R (R Z1886 u104 104) u116 116)⟩,⟨(R u60 Z3068 60),(R (R (R Z7383 u16 16) u104 104) u116 116),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z460,(R (R Z4572 u96 96) u112 112),Z460,Z460⟩,⟨Z1335,Z5315,Z1335,Z1335⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6769 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3455,(R Z7703 u30 30),Z3455,Z3455⟩⟩,⟨⟨Z611,(R Z4847 u126 126),Z611,Z611⟩,⟨Z1424,(R Z5492 u126 126),Z1424,Z1424⟩,⟨(R u109 Z2314 109),(R Z6992 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z676,(R Z4910 u78 78),Z676,Z676⟩,⟨(R Z1487 u30 30),(R Z5611 u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2338 45),(R Z7060 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z172,(R Z4084 u96 96),Z172,Z172⟩,⟨Z989,(R Z5064 u78 78),Z989,Z989⟩,⟨Z1768,(R (R Z5777 u96 96) u126 126),Z1768,Z1768⟩,⟨(R Z2756 u56 56),(R (R Z7302 u16 16) u116 116),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z309,(R Z4364 u126 126),Z309,Z309⟩,⟨(R (R u23 Z1169 23) u24 24),(R (R Z5181 u78 78) u126 126),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨Z1962,(R Z6414 u30 30),Z1962,Z1962⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7448 u116 116),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z500,Z4739,Z500,Z500⟩,⟨Z1355,Z5367,Z1355,Z1355⟩,⟨(R u43 Z2216 43),(R Z6842 u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3517,(R (R Z7777 u30 30) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z764,Z4937,Z764,Z764⟩,⟨Z1513,(R Z5658 u112 112),Z1513,Z1513⟩,⟨(R u113 Z2508 113),(R Z7092 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,(R (R Z4150 u78 78) u96 96),Z190,Z190⟩,⟨(R u88 Z1021 88),(R Z5089 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u43 Z1802 43),(R Z6014 u118 118),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u60 Z2950 60),(R Z7324 u16 16),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z353,(R Z4495 u112 112),Z353,Z353⟩,⟨Z1275,Z5240,Z1275,Z1275⟩,⟨Z2017,Z6542,Z2017,Z2017⟩,⟨Z3327,(R Z7527 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4766 u78 78) u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1389,(R (R Z5410 u112 112) u126 126),Z1389,Z1389⟩,⟨(R u107 Z2240 107),Z6886,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4985,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1575,(R Z5696 u126 126),Z1575,Z1575⟩,⟨(R u49 Z2526 49),(R Z7153 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4204,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1088,(R Z5127 u78 78),Z1088,Z1088⟩,⟨Z1853,(R Z6134 u30 30),Z1853,Z1853⟩,⟨Z2999,(R Z7360 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u88 Z391 88),(R Z4556 u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1309,(R Z5269 u96 96),Z1309,Z1309⟩,⟨Z2060,Z6721,Z2060,Z2060⟩,⟨Z3412,(R (R Z7599 u30 30) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z590 u16 16),(R Z4811 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1412,(R Z5459 u112 112),Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z6935,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z932,(R Z5013 u96 96),Z932,Z932⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5738 u112 112),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z7239 u30 30),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩⟩,⟨⟨Z271,(R Z4273 u96 96),Z271,Z271⟩,⟨Z1126,(R (R Z5149 u78 78) u96 96),Z1126,Z1126⟩,⟨Z1890,(R (R Z6259 u16 16) u30 30),Z1890,Z1890⟩,⟨(R u60 Z3076 60),(R (R Z7390 u16 16) u116 116),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z469,(R (R Z4584 u96 96) u126 126),Z469,Z469⟩,⟨Z1339,(R Z5322 u112 112),Z1339,Z1339⟩,⟨Z2177,(R (R Z6775 u16 16) u118 118),Z2177,Z2177⟩,⟨Z3462,(R (R Z7736 u30 30) u116 116),Z3462,Z3462⟩⟩,⟨⟨Z615,(R Z4857 u126 126),Z615,Z615⟩,⟨(R u60 Z1429 60),Z5587,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2322 109),(R Z6997 u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4914 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1491 u30 30),Z5619,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7065 u16 16) u119 119),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z176,(R Z4122 u78 78),Z176,Z176⟩,⟨Z997,(R (R Z5068 u78 78) u112 112),Z997,Z997⟩,⟨Z1772,(R Z5805 u126 126),Z1772,Z1772⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z7307 u16 16),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u23 Z320 23),Z4444,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u88 Z1239 88),Z5197,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1968,(R Z6430 u116 116),Z1968,Z1968⟩,⟨(R u128 (R u127 Z3241 127) 128),(R (R Z7456 u30 30) u116 116),(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4746 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1359,(R Z5374 u96 96),Z1359,Z1359⟩,⟨(R u43 Z2223 43),(R Z6849 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3560,(R (R (R Z7784 u30 30) u104 104) u119 119),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z775 u111 111),Z4943,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1517,(R Z5665 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2512 113),(R Z7104 u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4164 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1032 88),(R Z5093 u78 78),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u107 Z1818 107),Z6058,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u60 Z2960 60),(R (R Z7328 u16 16) u118 118),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z366,(R Z4514 u96 96),Z366,Z366⟩,⟨Z1281,Z5247,Z1281,Z1281⟩,⟨Z2035,(R Z6574 u30 30),Z2035,Z2035⟩,⟨Z3351,(R (R Z7535 u30 30) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z548 107),(R Z4779 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1393,(R Z5438 u112 112),Z1393,Z1393⟩,⟨(R u43 Z2244 43),(R Z6917 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,(R Z4992 u96 96),Z883,Z883⟩,⟨(R u23 Z1583 23),(R Z5710 u96 96),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2530 49),(R (R Z7167 u118 118) u119 119),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z251,(R Z4214 u96 96),Z251,Z251⟩,⟨Z1093,(R Z5131 u78 78),Z1093,Z1093⟩,⟨Z1859,Z6182,Z1859,Z1859⟩,⟨(R u43 Z3015 43),(R (R (R Z7365 u16 16) u30 30) u116 116),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z406,(R Z4560 u96 96),Z406,Z406⟩,⟨Z1316,(R (R Z5275 u96 96) u126 126),Z1316,Z1316⟩,⟨(R Z2072 u56 56),Z6733,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z3432,(R Z7603 u30 30),Z3432,Z3432⟩⟩,⟨⟨Z599,(R Z4836 u126 126),Z599,Z599⟩,⟨Z1416,(R Z5466 u96 96),Z1416,Z1416⟩,⟨(R u45 Z2305 45),Z6949,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3661⟩⟩,⟨⟨⟨Z149,(R Z4011 u96 96),Z149,Z149⟩,⟨(R u23 Z941 23),(R (R Z5019 u96 96) u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5754 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u60 Z2643 60),(R Z7253 u118 118),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z283,(R Z4295 u112 112),Z283,Z283⟩,⟨(R u88 Z1135 88),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1913,(R Z6286 u16 16),Z1913,Z1913⟩,⟨(R u45 Z3111 45),Z7401,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z475,(R Z4632 u112 112),Z475,Z475⟩,⟨Z1343,Z5344,Z1343,Z1343⟩,⟨Z2198,(R Z6784 u30 30),Z2198,Z2198⟩,⟨Z3467,(R Z7744 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u45 Z622 45),(R Z4862 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u60 Z1433 60),Z5592,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2326 109),(R (R Z7004 u30 30) u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),Z4921,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1496,(R Z5630 u126 126),Z1496,Z1496⟩,⟨(R Z2457 u16 16),Z7072,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z181,(R Z4132 u78 78),Z181,Z181⟩,⟨Z1004,(R Z5076 u78 78),Z1004,Z1004⟩,⟨Z1777,(R (R Z5830 u112 112) u126 126),Z1777,Z1777⟩,⟨(R u113 Z2928 113),(R (R Z7314 u16 16) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z333,(R Z4476 u96 96),Z333,Z333⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),Z5210,(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨(R Z1991 u104 104),(R Z6498 u30 30),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z3318,(R Z7464 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z511 u78 78),(R Z4756 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1365,(R (R Z5380 u96 96) u126 126),Z1365,Z1365⟩,⟨(R u107 Z2228 107),(R (R Z6853 u30 30) u119 119),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3574,(R (R (R Z7791 u30 30) u118 118) u119 119),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),Z4955,(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1567 u96 96) u126 126),Z5672,(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u113 Z2517 113),(R Z7137 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4168 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1045 23),(R (R Z5097 u78 78) u112 112),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u107 Z1830 107),Z6074,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2982,(R (R Z7348 u16 16) u116 116),Z2982,Z2982⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4524,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1287,Z5252,Z1287,Z1287⟩,⟨(R (R (R Z2047 u104 104) u111 111) u119 119),(R (R Z6586 u30 30) u118 118),(R (R (R Z2047 u104 104) u111 111) u119 119),(R (R (R Z2047 u104 104) u111 111) u119 119)⟩,⟨Z3373,(R Z7588 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u107 Z557 107),Z4790,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1398,Z5445,Z1398,Z1398⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6923 u16 16) u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3620⟩⟩,⟨⟨⟨Z113,Z3876,Z113,Z113⟩,⟨Z906,(R Z4997 u112 112),Z906,Z906⟩,⟨Z1610,Z5719,Z1610,Z1610⟩,⟨(R u113 Z2557 113),(R Z7178 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,Z4228,Z261,Z261⟩,⟨Z1102,(R (R Z5138 u78 78) u96 96),Z1102,Z1102⟩,⟨Z1867,(R Z6214 u116 116),Z1867,Z1867⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7375 u16 16),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4566 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1323,(R Z5298 u112 112),Z1323,Z1323⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6758 u104 104),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3439,(R Z7697 u30 30),Z3439,Z3439⟩⟩,⟨⟨Z606,Z4841,Z606,Z606⟩,⟨(R u60 Z1420 60),Z5475,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2309 45),(R Z6962 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3680⟩⟩,⟨⟨⟨Z160,(R Z4032 u112 112),Z160,Z160⟩,⟨Z960,(R Z5045 u126 126),Z960,Z960⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5761 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2687 49),(R Z7288 u118 118),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4330 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1160 23),(R (R Z5160 u78 78) u112 112),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1930 109),(R Z6325 u104 104),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7412,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z480,(R Z4673 u112 112),Z480,Z480⟩,⟨Z1347,Z5352,Z1347,Z1347⟩,⟨Z2202,(R Z6797 u30 30),Z2202,Z2202⟩,⟨Z3493,(R Z7764 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u45 Z631 45),(R Z4878 u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1453,Z5600,Z1453,Z1453⟩,⟨(R u45 Z2330 45),(R Z7012 u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 Z660 109),(R Z4905 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5608 u96 96),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2335 45),(R Z7055 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z165,(R Z4081 u96 96),Z165,Z165⟩,⟨(R Z985 u87 87),(R Z5061 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1754,(R (R Z5769 u96 96) u112 112),Z1754,Z1754⟩,⟨Z2742,(R Z7299 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R Z299 u78 78),(R Z4351 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1166 23),(R (R Z5173 u78 78) u112 112),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1955,(R Z6386 u118 118),Z1955,Z1955⟩,⟨Z3163,(R Z7440 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z489,(R (R Z4704 u112 112) u126 126),Z489,Z489⟩,⟨Z1352,(R Z5358 u112 112),Z1352,Z1352⟩,⟨(R u43 Z2212 43),(R Z6812 u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3505,(R (R Z7773 u30 30) u119 119),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z755,(R Z4927 u96 96),Z755,Z755⟩,⟨Z1507,(R Z5653 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2505 49),(R Z7086 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z187,(R Z4146 u78 78),Z187,Z187⟩,⟨Z1017,(R Z5082 u78 78),Z1017,Z1017⟩,⟨Z1782,Z5986,Z1782,Z1782⟩,⟨Z2946,(R Z7321 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z349 u87 87),Z4492,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1266,Z5235,Z1266,Z1266⟩,⟨Z1996,(R Z6534 u30 30),Z1996,Z1996⟩,⟨Z3324,Z7523,Z3324,Z3324⟩⟩,⟨⟨(R u43 Z525 43),(R Z4761 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1385,(R Z5392 u112 112),Z1385,Z1385⟩,⟨(R u107 Z2234 107),(R (R Z6871 u104 104) u119 119),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,Z5687,Z1572,Z1572⟩,⟨(R u49 Z2523 49),(R Z7143 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4182 u78 78) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1076,(R Z5121 u78 78),Z1076,Z1076⟩,⟨Z1847,Z6110,Z1847,Z1847⟩,⟨(R Z2996 u124 124),(R (R Z7356 u16 16) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4536 u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1305,(R Z5263 u112 112),Z1305,Z1305⟩,⟨Z2054,(R (R Z6674 u116 116) u118 118),Z2054,Z2054⟩,⟨Z3395,(R Z7593 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R Z586 u16 16),Z4801,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1409,(R Z5452 u126 126),Z1409,Z1409⟩,⟨(R u107 Z2270 107),(R (R Z6928 u16 16) u118 118),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3978 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z929,(R Z5007 u112 112),Z929,Z929⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5732,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u49 Z2588 49),(R Z7193 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,(R Z4236 u112 112),Z267,Z267⟩,⟨(R u88 Z1122 88),(R (R Z5143 u78 78) u112 112),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1887 u116 116),(R Z6254 u16 16),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7386 u16 16) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z463,(R (R Z4581 u96 96) u126 126),Z463,Z463⟩,⟨Z1336,Z5316,Z1336,Z1336⟩,⟨Z2155,(R (R Z6770 u16 16) u30 30),Z2155,Z2155⟩,⟨Z3456,(R Z7728 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z612,(R Z4849 u96 96),Z612,Z612⟩,⟨Z1425,(R Z5494 u112 112),Z1425,Z1425⟩,⟨(R u109 Z2315 109),Z6993,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4911 u78 78) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1488 u30 30),(R (R Z5612 u96 96) u112 112),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2339 45),(R (R Z7062 u16 16) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z173,Z4096,Z173,Z173⟩,⟨Z991,(R Z5065 u78 78),Z991,Z991⟩,⟨Z1769,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1769,Z1769⟩,⟨(R Z2757 u56 56),(R (R Z7303 u16 16) u118 118),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u23 Z310 23),Z4428,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R (R Z5185 u78 78) u112 112) u126 126),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z1964,Z6418,Z1964,Z1964⟩,⟨(R Z3183 u30 30),(R Z7449 u118 118),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z501,Z4740,Z501,Z501⟩,⟨Z1356,(R Z5368 u112 112),Z1356,Z1356⟩,⟨(R u43 Z2218 43),(R Z6843 u116 116),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3531,(R (R Z7778 u30 30) u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z772 u111 111),Z4939,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1514,(R Z5661 u126 126),Z1514,Z1514⟩,⟨(R u113 Z2509 113),Z7097,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z191,(R (R Z4152 u78 78) u96 96),Z191,Z191⟩,⟨Z1023,(R Z5090 u78 78),Z1023,Z1023⟩,⟨(R u43 Z1804 43),Z6034,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u60 Z2957 60),(R Z7325 u16 16),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z354,(R Z4496 u112 112),Z354,Z354⟩,⟨Z1276,Z5241,Z1276,Z1276⟩,⟨Z2018,(R Z6545 u104 104),Z2018,Z2018⟩,⟨Z3328,(R Z7531 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R u107 Z542 107),Z4772,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1390,Z5431,Z1390,Z1390⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6892 u30 30),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4986 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1577 23),(R (R Z5700 u112 112) u126 126),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2527 49),(R (R Z7160 u104 104) u119 119),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z4206,Z244,Z244⟩,⟨(R Z1089 u87 87),(R (R Z5128 u78 78) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1856,(R Z6154 u118 118),Z1856,Z1856⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7362 u16 16) u30 30),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4557 u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1310,(R Z5270 u96 96),Z1310,Z1310⟩,⟨Z2062,(R Z6722 u30 30),Z2062,Z2062⟩,⟨Z3417,(R (R Z7600 u30 30) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z591 u16 16),Z4826,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1413,(R Z5462 u126 126),Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z6936,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3653⟩⟩,⟨⟨⟨Z139,Z4008,Z139,Z139⟩,⟨Z933,(R Z5014 u96 96),Z933,Z933⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5741 u126 126),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u60 Z2636 60),(R Z7244 u118 118),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z273,(R Z4274 u96 96),Z273,Z273⟩,⟨Z1127,(R (R Z5150 u78 78) u96 96),Z1127,Z1127⟩,⟨(R u45 Z1892 45),(R Z6261 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7392 u16 16) u118 118) u119 119),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z470,(R Z4604 u112 112),Z470,Z470⟩,⟨Z1340,(R Z5325 u126 126),Z1340,Z1340⟩,⟨Z2178,(R Z6777 u16 16),Z2178,Z2178⟩,⟨Z3463,(R (R Z7737 u30 30) u118 118),Z3463,Z3463⟩⟩,⟨⟨Z616,(R Z4859 u96 96),Z616,Z616⟩,⟨Z1430,(R Z5588 u96 96),Z1430,Z1430⟩,⟨(R u109 Z2323 109),(R Z6998 u119 119),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z696 u30 30),(R Z4915 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1492,(R Z5620 u112 112),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7066 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z177,(R Z4124 u78 78),Z177,Z177⟩,⟨Z998,(R (R Z5071 u78 78) u126 126),Z998,Z998⟩,⟨Z1773,(R (R Z5809 u112 112) u126 126),Z1773,Z1773⟩,⟨(R u49 Z2902 49),(R Z7310 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z328,(R Z4452 u112 112),Z328,Z328⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z5198 u96 96),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1976,(R Z6434 u118 118),Z1976,Z1976⟩,⟨(R u128 (R u127 Z3244 127) 128),(R (R Z7457 u30 30) u118 118),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4751 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1360,(R Z5375 u96 96),Z1360,Z1360⟩,⟨(R u43 Z2224 43),(R (R Z6850 u30 30) u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3561,(R (R Z7785 u30 30) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z776 u111 111),Z4946,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1518,(R Z5666 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2514 113),(R Z7119 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4165 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1039 u116 116),(R Z5094 u78 78),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u107 Z1819 107),Z6062,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u60 Z2962 60),(R Z7330 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4515 u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1283,(R Z5248 u96 96),Z1283,Z1283⟩,⟨(R (R (R Z2043 u104 104) u111 111) u119 119),(R (R Z6577 u30 30) u104 104),(R (R (R Z2043 u104 104) u111 111) u119 119),(R (R (R Z2043 u104 104) u111 111) u119 119)⟩,⟨Z3352,(R (R Z7536 u30 30) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z551 107),Z4787,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1394,(R Z5441 u126 126),Z1394,Z1394⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6918 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z894,Z4993,Z894,Z894⟩,⟨Z1584,(R Z5711 u96 96),Z1584,Z1584⟩,⟨(R u49 Z2531 49),(R Z7173 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z255,(R Z4216 u96 96),Z255,Z255⟩,⟨(R Z1094 u87 87),(R Z5132 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1861,Z6194,Z1861,Z1861⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R (R Z7366 u16 16) u30 30) u118 118),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4562 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1317,(R Z5280 u112 112),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6739 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3433,(R Z7608 u118 118),Z3433,Z3433⟩⟩,⟨⟨Z602,Z4838,Z602,Z602⟩,⟨(R u60 Z1417 60),(R Z5467 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),(R Z6950 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3672⟩⟩,⟨⟨⟨Z150,(R Z4012 u96 96),Z150,Z150⟩,⟨Z944,Z5021,Z944,Z944⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5755 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u60 Z2648 60),(R Z7257 u30 30),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z286,(R Z4296 u112 112),Z286,Z286⟩,⟨Z1138,(R Z5157 u78 78),Z1138,Z1138⟩,⟨(R u109 Z1918 109),Z6293,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u45 Z3113 45),(R Z7402 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z476,Z4652,Z476,Z476⟩,⟨Z1344,Z5346,Z1344,Z1344⟩,⟨Z2199,(R Z6787 u104 104),Z2199,Z2199⟩,⟨Z3488,(R Z7745 u119 119),Z3488,Z3488⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4863 u96 96) u112 112),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1441,(R Z5593 u112 112),Z1441,Z1441⟩,⟨(R u109 Z2327 109),(R (R Z7005 u30 30) u118 118),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z747 u16 16),Z4922,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1497,(R Z5636 u126 126),Z1497,Z1497⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7073 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z182,(R Z4138 u78 78),Z182,Z182⟩,⟨Z1005,(R Z5077 u78 78),Z1005,Z1005⟩,⟨Z1778,(R (R Z5845 u112 112) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2930 113),(R (R Z7315 u16 16) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z335,Z4480,Z335,Z335⟩,⟨Z1254,Z5211,Z1254,Z1254⟩,⟨(R (R Z1992 u104 104) u118 118),Z6506,(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨Z3319,(R (R Z7474 u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z512,(R Z4757 u78 78),Z512,Z512⟩,⟨Z1381,Z5382,Z1381,Z1381⟩,⟨(R u107 Z2229 107),(R Z6857 u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3575,(R (R Z7792 u30 30) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z4956 u96 96),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z5674,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2518 113),(R (R Z7139 u30 30) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4169 u78 78) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1046 23),(R (R Z5100 u78 78) u126 126),(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1833,(R Z6078 u104 104),Z1833,Z1833⟩,⟨Z2992,(R (R Z7349 u16 16) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4528,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1292,(R Z5253 u112 112),Z1292,Z1292⟩,⟨(R (R Z2048 u111 111) u119 119),(R Z6594 u30 30),(R (R Z2048 u111 111) u119 119),(R (R Z2048 u111 111) u119 119)⟩,⟨Z3375,Z7589,Z3375,Z3375⟩⟩,⟨⟨(R u107 Z558 107),Z4791,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1400,Z5446,Z1400,Z1400⟩,⟨(R u43 Z2249 43),(R Z6924 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z907,(R Z5000 u126 126),Z907,Z907⟩,⟨(R u127 Z1611 127),(R Z5720 u112 112),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2558 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,Z4232,Z262,Z262⟩,⟨Z1105,(R Z5139 u78 78),Z1105,Z1105⟩,⟨Z1878,(R Z6218 u118 118),Z1878,Z1878⟩,⟨(R u107 Z3045 107),(R (R Z7378 u16 16) u116 116),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4567 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R Z5301 u126 126),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6764 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3451,(R (R Z7699 u30 30) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z608,Z4842,Z608,Z608⟩,⟨Z1421,(R Z5479 u126 126),Z1421,Z1421⟩,⟨(R u45 Z2310 45),Z6963,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3682⟩⟩,⟨⟨⟨Z161,(R Z4052 u78 78),Z161,Z161⟩,⟨Z970,(R (R Z5049 u112 112) u126 126),Z970,Z970⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5762 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2688 49),(R Z7293 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4331 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1161 23),(R (R Z5163 u78 78) u126 126),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z1931 109),Z6350,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7413,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z483,(R Z4675 u112 112),Z483,Z483⟩,⟨Z1348,(R Z5353 u96 96),Z1348,Z1348⟩,⟨Z2203,(R Z6800 u104 104),Z2203,Z2203⟩,⟨Z3495,(R Z7769 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R u45 Z633 45),(R Z4889 u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1460 u96 96),Z5601,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 Z2331 45),(R (R Z7022 u104 104) u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35980 ok35980)
