import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s32362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539273) (lf 1153052359107919932) (lf 57349)) (node (lf 130303739076749) (lf 123156845821992) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1004396184921784334) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 828750301493657608) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 1135017068803883080) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 127558315409512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248690353) (lf 792721504877281294) (lf 17248690353) (lf 17248690353))) (node (node (lf 12282159251) (lf 927841584031490102) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211743) (lf 9298077853035035983936) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 1004407181917274154) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 846773497706807344) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 417827) (lf 1144037463741677664) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1135023662652391508) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1004410481660166204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227925) (lf 8707709969688055742500) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 16040583345) (lf 954868679756480552) (lf 16040583345) (lf 16040583345)) (node (lf 61028197556239) (lf 1071979316391034894) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906676941) (lf 8560036922513145774088) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835717) (lf 94568940027934) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505322675) (lf 123156846018656) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777875) (lf 1004406082002976804) (lf 1777875) (lf 1777875)) (node (lf 68727329415253) (lf 8560226076996030562318) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118759605141640) (lf 1008911880586788928) (lf 118759605141640) (lf 118759605141640)) (node (lf 17114325151) (lf 9372081002112122585152) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 1004400585250062384) (lf 16980353237) (lf 16980353237)) (node (lf 14093884494345342271550) (lf 846777895753318456) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10847144904496058220550) (lf 918828892587393054) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877828) (lf 1004396184519131144) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 1044957721847988286) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 8707718980185845383210) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176731336846) (lf 1144026463994478632) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535523156041) (lf 116011227922452) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718443) (lf 8560136001704948105224) (lf 17114718443) (lf 17114718443))) (node (node (lf 3288457229) (lf 1144021518340046878) (lf 3288457229) (lf 3288457229)) (node (lf 1405189058262908968) (lf 9298059833138968330294) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 6510288981) (lf 140752454975524) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 792723705108496420) (lf 2023543) (lf 2023543))) (node (node (lf 14832607373) (lf 1008916280780783688) (lf 14832607373) (lf 14832607373)) (node (lf 7121298999747529801888) (lf 9371954905720602493000) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1585320401457348696) (lf 950360688390766642) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002305) (lf 882809991307231294) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 57728185999399) (lf 8265006123018195828766) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311039013001) (lf 1071972718918615048) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 1098994321514725456) (lf 16577798375) (lf 16577798375)) (node (lf 3195187) (lf 8560172052492199690288) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (node (lf 16443187379) (lf 954863188104085558) (lf 16443187379) (lf 16443187379)) (node (lf 14027432137) (lf 116009886548010) (lf 14027432137) (lf 14027432137)) (node (lf 16040960177) (lf 747685508469276684) (lf 16040960177) (lf 16040960177))) (node (node (lf 3422724115) (lf 138549404860456) (lf 3422724115) (lf 3422724115)) (node (lf 8389140541) (lf 9298167919530025418806) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 1044957720237375526) (lf 680011) (lf 680011)) (node (lf 13872496542763149099064) (lf 936839992696242214) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191210140627843104918) (lf 113260637388878) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734143692805) (lf 1135019264605880396) (lf 46734143692805) (lf 46734143692805)) (node (lf 942187) (lf 1004407182856798264) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 1062977066146562152) (lf 3285391) (lf 3285391))) (node (node (lf 1053936882281627786) (lf 8265096195010743402526) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772278987) (lf 1004406080392364044) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 720652915320127496) (lf 15638257865) (lf 15638257865)) (node (lf 3440961) (lf 1153055657374416952) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 1153049060707205182) (lf 155659)) (node (lf 8707655931444491223180) (lf 864791188308672552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 1004403881503293454) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788191944845590604) (lf 1044923083607834632) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 112161729740876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 134155385176180) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153052362061512880) (lf 936836692953399310) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 10805764233) (lf 1008913531129298998) (lf 10805764233) (lf 10805764233)) (node (lf 8523341879) (lf 927847084408291392) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 1004417077522071594) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 1044931881311469616) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1466531) (lf 819741997224230942) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 1144037459111116896) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 1044957721713770556) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 6789194543922755797030) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 16040419495) (lf 1144019866924613672) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929465358) (lf 14161281044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 6936768480020026228744) (lf 15906480301) (lf 15906480301))) (node (node (lf 2080497675) (lf 864780749256523806) (lf 2080497675) (lf 2080497675)) (node (lf 7010591510958326464662) (lf 139649520484472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 1004410480049553444) (lf 1777815) (lf 1777815)) (node (lf 13724936103172250681444) (lf 101165807632404) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 253979) (lf 107215269593152) (lf 253979) (lf 253979)) (node (lf 35738356260913) (lf 9298077857433082495048) (lf 35738356260913) (lf 35738356260913)) (node (lf 2072797) (lf 1004407182319927344) (lf 2072797) (lf 2072797)) (node (lf 141304358953151) (lf 1044936279357980728) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15503646887) (lf 1135001674701570078) (lf 15503646887) (lf 15503646887)) (node (lf 99135754527527676485861384) (lf 1004403881100640264) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 1071979319612260414) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 6936804530807277813808) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 12953460909) (lf 1135020364117164072) (lf 12953460909) (lf 12953460909)) (node (lf 5436465225) (lf 122609505796116) (lf 5436465225) (lf 5436465225)) (node (lf 16040911055) (lf 1153025967338799112) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219407) (lf 107214597963816) (lf 5436219407) (lf 5436219407)) (node (lf 1581241) (lf 8265060179407863906358) (lf 1581241) (lf 1581241)) (node (lf 8120967257) (lf 950357389050527782) (lf 8120967257) (lf 8120967257)) (node (lf 8523800679) (lf 882795697656070180) (lf 8523800679) (lf 8523800679))) (node (node (lf 990895282853200012) (lf 1135017070347386952) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9445602264933327044768) (lf 7822347340931912024140) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 950373882530496562) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249050849) (lf 1071961175657136190) (lf 17249050849) (lf 17249050849))) (node (node (lf 57727649128485) (lf 7600959365160463040542) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 1004380791624548364) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 1071984268823871592) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 8707709977384637136946) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899282953) (lf 3277173) (lf 4899282953) (lf 4899282953)) (node (lf 12685090981) (lf 1144014372453990454) (lf 12685090981) (lf 12685090981)) (node (lf 696403) (lf 116010423418930) (lf 696403) (lf 696403)) (node (lf 17248936145) (lf 846764700271607820) (lf 17248936145) (lf 17248936145))) (node (node (lf 1243039678052057092) (lf 107215270019136) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16980123837) (lf 9372080996614564446262) (lf 16980123837) (lf 16980123837)) (node (lf 104576584825608356753915930) (lf 1098994318696153126) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833459) (lf 140748629737510) (lf 8523833459) (lf 8523833459))) (node (node (lf 1319071) (lf 1144027568137027662) (lf 1319071) (lf 1319071)) (node (lf 97926681115943859833552900) (lf 954876378753957966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 1004417078461595704) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 140753864228980) (lf 3350935) (lf 3350935))) (node (node (lf 103915460059301) (lf 1008893186003435550) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551710789) (lf 1044957718492545036) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 1152998479547695112) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 8560172059089269456956) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1153049061109858372) (lf 1204357)) (node (lf 11879669927) (lf 954863182198259752) (lf 11879669927) (lf 11879669927)) (node (lf 8707854109071898132676) (lf 1004407180038225934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441399468108) (lf 6125057697579801018376) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 5167489035) (lf 3408255) (lf 5167489035) (lf 5167489035)) (node (lf 135802102669491) (lf 1008919577772163150) (lf 135802102669491) (lf 135802102669491)) (node (lf 680007) (lf 950352990869733412) (lf 680007) (lf 680007)) (node (lf 16846332147) (lf 140748226936846) (lf 16846332147) (lf 16846332147))) (node (node (lf 14563942537) (lf 900827140743299136) (lf 14563942537) (lf 14563942537)) (node (lf 106115691372703) (lf 954868682172563520) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 1062972119015325738) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 828760198708920370) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773348921001831055364) (lf 954849988058611742) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893165191) (lf 1004380791356112904) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 1071979319478042684) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 8560118003799113007142) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 12819161231) (lf 109959216431144) (lf 12819161231) (lf 12819161231)) (node (lf 131405666967695) (lf 116009885581332) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127393965) (lf 1153018270757289992) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113810124955787) (lf 927848736225869854) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653869361651826838) (lf 7600923349557583544374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827015) (lf 1044957720103157796) (lf 1827015) (lf 1827015)) (node (lf 139104664576213) (lf 846773490995822612) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671579283) (lf 1144021520621748288) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047702576) (lf 9298086864632337252424) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1040479) (lf 1044957720908464176) (lf 1040479) (lf 1040479)) (node (lf 140204310388927) (lf 855787294031331388) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 26940786663461) (lf 8264961087021922041886) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614601) (lf 950367282642059272) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986815079) (lf 950373883738456132) (lf 7986815079) (lf 7986815079)) (node (lf 3260715) (lf 7010609521500759752752) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 1135023662652096552) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 129757338238996) (lf 6510223437) (lf 6510223437)) (node (lf 1958095) (lf 8781587002582412951560) (lf 1958095) (lf 1958095))) (node (node (lf 5436219401) (lf 113262784528424) (lf 5436219401) (lf 5436219401)) (node (lf 4094058539) (lf 927841586850152502) (lf 4094058539) (lf 4094058539)) (node (lf 1777877) (lf 1004406082137194534) (lf 1777877) (lf 1777877)) (node (lf 17114783975) (lf 1071946882005975076) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960965571011592206) (lf 1008918479804039244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 9371873843126332932172) (lf 581699) (lf 581699)) (node (lf 9445746397716005126304) (lf 1071972721737187378) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1157564759124213952) (lf 1044942876427747396) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 31339370061833) (lf 9298059819944828796958) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443753096) (lf 1004393985764278284) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500754985) (lf 1071986467847127148) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227961) (lf 8707709980683172020280) (lf 3227961) (lf 3227961)))) (node (node (node (lf 109960357789828) (lf 3408249) (lf 109960357789828) (lf 109960357789828)) (node (lf 103366442500260) (lf 954868685662224448) (lf 103366442500260) (lf 103366442500260)) (node (lf 1728659) (lf 116011094507580) (lf 1728659) (lf 1728659)) (node (lf 15906709713) (lf 1153018271025725452) (lf 15906709713) (lf 15906709713))) (node (node (lf 2080563219) (lf 123156846370912) (lf 2080563219) (lf 2080563219)) (node (lf 1548461) (lf 8265042170506912530496) (lf 1548461) (lf 1548461)) (node (lf 2056413) (lf 950356289807319082) (lf 2056413) (lf 2056413)) (node (lf 16980599027) (lf 846770199171924010) (lf 16980599027) (lf 16980599027))) (node (node (lf 15100813471) (lf 1135023667417153620) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 9298167932724164952142) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1071972722139840568) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 1153012775078117412) (lf 3244301) (lf 3244301))) (node (node (lf 130303739125901) (lf 1144001175227400222) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 140752454778892) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 7674485120582419595272) (lf 7449960491) (lf 7449960491)) (node (lf 3293509) (lf 8560226102284798001212) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 12819243175) (lf 1144014369366392872) (lf 12819243175) (lf 12819243175)) (node (lf 8707854107422429315212) (lf 1044951121556996110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 8560027915313891016712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758472331) (lf 3539327) (lf 13758472331) (lf 13758472331)) (node (lf 101717107859607) (lf 1008922876307046484) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 950357388916310052) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 7674674275065304383502) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118757994446984) (lf 927848738507571264) (lf 118757994446984) (lf 118757994446984)) (node (lf 140200686117023) (lf 9298167925027583557696) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 1099000916034355242) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 1044932980823097394) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284114751620) (lf 1144001175226744862) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 1004392885984198664) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 140750105600060) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 1153018273038991402) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 855780697633505422) (lf 954875276826345512) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125297806) (lf 116010422517780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648386740300103782) (lf 8560117987306438590472) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 13892706439) (lf 89620801847326) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 9298023804341949300790) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630359) (lf 1071979317867429924) (lf 1630359) (lf 1630359)) (node (lf 16980549861) (lf 140750105313300) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684845197) (lf 954873085252239432) (lf 12684845197) (lf 12684845197)) (node (lf 141300197744829) (lf 9298113886230101524552) (lf 141300197744829) (lf 141300197744829)) (node (lf 2089183) (lf 1098994319367241776) (lf 2089183) (lf 2089183)) (node (lf 9445881518900173848766) (lf 1062952876890751036) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 31339370061863) (lf 7379562407478526738462) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455598217) (lf 1004417075240370184) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 1098994320709419076) (lf 7449927719) (lf 7449927719)) (node (lf 3211569) (lf 8707709976285125509168) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355786375) (lf 3162479) (lf 13355786375) (lf 13355786375)) (node (lf 16308920467) (lf 1144037459110920232) (lf 16308920467) (lf 16308920467)) (node (lf 14027448525) (lf 116009483894820) (lf 14027448525) (lf 14027448525)) (node (lf 17114718415) (lf 720654015100207116) (lf 17114718415) (lf 17114718415))) (node (node (lf 1225023082331209736) (lf 123151745310760) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 11585104751533025017882) (lf 954863184614424630) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 761939) (lf 1004410480183771174) (lf 761939) (lf 761939)) (node (lf 66528306077753) (lf 801732003874881574) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86441664369572064459407374) (lf 1144026466477916236) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 9371900864724097204300) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 140752455090226) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 1044949473497514064) (lf 3219847) (lf 3219847))) (node (node (lf 1400875) (lf 918821193455861790) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 950357387305697292) (lf 5167996939) (lf 5167996939)) (node (lf 13282128667113555558440) (lf 1099009165123027054) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277117) (lf 8560172056890246201400) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2885804043) (lf 3506553) (lf 2885804043) (lf 2885804043)) (node (lf 134153036513444) (lf 1144019870012129344) (lf 134153036513444) (lf 134153036513444)) (node (lf 102762974726248130400632900) (lf 116011631378500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906513073) (lf 1153024868095590412) (lf 15906513073) (lf 15906513073))) (node (node (lf 1302679) (lf 864791194952532022) (lf 1302679) (lf 1302679)) (node (lf 1564735) (lf 7600977398250670227520) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 1004403883382341674) (lf 1826971) (lf 1826971)) (node (lf 1144052860663513322) (lf 1062942981286101034) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 15101075617) (lf 1135030259721961539) (lf 15101075617) (lf 15101075617)) (node (lf 7822338331541218279556) (lf 9372081009808703979598) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 140752455139384) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 8560081973902582349860) (lf 3457297) (lf 3457297))) (node (node (lf 103915728511117) (lf 109962706092072) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 1004392886386851854) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 747685508200841224) (lf 15906726059) (lf 15906726059)) (node (lf 3375433) (lf 1153049060572987452) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 1153055657642852412) (lf 90117)) (node (lf 130304812884109) (lf 11543707688) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 1004399483456716814) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 846764700003172360) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 34638441930791) (lf 1144024268058640456) (lf 34638441930791) (lf 34638441930791)) (node (lf 990910679573217476) (lf 129757338665068) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153052362330144944) (lf 801728704132038670) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10671546503) (lf 927848737836482614) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956087) (lf 9371864829330008408128) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 950367284923760682) (lf 1663131) (lf 1663131)) (node (lf 14020088513050138345532) (lf 855780696961564720) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351843) (lf 138551552344184) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 1144030862041350228) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 950373883201585212) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 1153024869706203172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 16040468623) (lf 1008911876090232872) (lf 16040468623) (lf 16040468623)) (node (lf 61028197523471) (lf 1098994317085540366) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906676909) (lf 1153012773199069192) (lf 15906676909) (lf 15906676909))) (node (node (lf 13758734477) (lf 107213927727134) (lf 13758734477) (lf 13758734477)) (node (lf 100617327796375) (lf 1135030262943416416) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827033) (lf 950363985986175012) (lf 1827033) (lf 1827033)) (node (lf 68727597867093) (lf 1153035863346249742) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 1008911876090257472) (lf 1269787) (lf 1269787)) (node (lf 1144019871287656606) (lf 7600977402648716738632) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810645) (lf 1004403883784994864) (lf 1810645) (lf 1810645)) (node (lf 115457101795695841518534718) (lf 855785095008075832) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120682653817520134) (lf 954857689606422558) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135164195684672269221896) (lf 950356287525617672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 1062965523287736382) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 1153049059365027882) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 954876376337989672) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 122608297689108) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 8707709954294892953608) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435940877) (lf 100059182333987) (lf 5435940877) (lf 5435940877)) (node (lf 12953526455) (lf 9371846809433940754486) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 950352991003951142) (lf 5973385289) (lf 5973385289)) (node (lf 8523817079) (lf 828752502127525924) (lf 8523817079) (lf 8523817079))) (node (node (lf 103364831690892) (lf 109962102505544) (lf 103364831690892) (lf 103364831690892)) (node (lf 9445602264933595545776) (lf 1135017065582624840) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457348688) (lf 1004403883919212594) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249067233) (lf 936853186835775550) (lf 17249067233) (lf 17249067233))) (node (node (lf 57727112241161) (lf 864777997927317534) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 1071979315988381704) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 140751650029648) (lf 15638257863) (lf 15638257863)) (node (lf 3227955) (lf 1153029268558086192) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 12685041829) (lf 1008906383632629814) (lf 12685041829) (lf 12685041829)) (node (lf 15101206733) (lf 122606956314666) (lf 15101206733) (lf 15101206733)) (node (lf 17248936169) (lf 765699906978791436) (lf 17248936169) (lf 17248936169))) (node (node (lf 12013723795) (lf 138551552344104) (lf 12013723795) (lf 12013723795)) (node (lf 173731159212093) (lf 9371954895824997842998) (lf 173731159212093) (lf 173731159212093)) (node (lf 1007691) (lf 1062965521677123622) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 1044926383753330726) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 113262784872526) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412128261) (lf 1144026463994839116) (lf 46734412128261) (lf 46734412128261)) (node (lf 876611) (lf 950367285863284792) (lf 876611) (lf 876611)) (node (lf 3293443) (lf 1071984265401319528) (lf 3293443) (lf 3293443))) (node (node (lf 97318390292645) (lf 954849990474891294) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 950363984375562252) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 6493884492663606050824) (lf 15638241481) (lf 15638241481)) (node (lf 3506497) (lf 8707718990081450033212) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 1153052359242137662) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 900819985864507432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 950362884998135822) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639378441399517284) (lf 1062937482117349384) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 1135019267827138636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729159) (lf 17181696160) (lf 729159) (lf 729159)) (node (lf 1153051262549885104) (lf 1044923084010487822) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 12416458903) (lf 107214598504502) (lf 12416458903) (lf 12416458903)) (node (lf 8523341855) (lf 9298086860234290741312) (lf 8523341855) (lf 8523341855)) (node (lf 6510321749) (lf 1044951123436044330) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527037) (lf 1062946279820984368) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1351717) (lf 864777994169024542) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 9372081019704308629600) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 1062965523153518652) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 6936768496512700645414) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 12819193999) (lf 918844280247222312) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929432590) (lf 116009482878996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 7231916385199915925512) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080497671) (lf 878307491057238046) (lf 2080497671) (lf 2080497671)) (node (lf 9076653869361651925158) (lf 1144052855360962684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 950373881590972452) (lf 1728711) (lf 1728711)) (node (lf 13724918087124272316500) (lf 103364830920724) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1302683) (lf 1135012670153392192) (lf 1302683) (lf 1302683)) (node (lf 35738356228145) (lf 7822347338732888768584) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826911) (lf 950367285326413872) (lf 1826911) (lf 1826911)) (node (lf 141304358887615) (lf 1062950677867495480) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503515783) (lf 1144008873956327454) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614661) (lf 950362884595482632) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 1099000917376532542) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 7674674293757002055728) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 1450157) (lf 1144027563506122792) (lf 1450157) (lf 1450157)) (node (lf 6510223439) (lf 127557509644308) (lf 6510223439) (lf 6510223439)) (node (lf 1958119) (lf 7674728314962298044424) (lf 1958119) (lf 1958119))) (node (node (lf 3288440841) (lf 105564055535656) (lf 3288440841) (lf 3288440841)) (node (lf 4228358195) (lf 9298077847537477845046) (lf 4228358195) (lf 4228358195)) (node (lf 8120901705) (lf 950360687585460262) (lf 8120901705) (lf 8120901705)) (node (lf 8523800631) (lf 936838893184614436) (lf 8523800631) (lf 8523800631))) (node (node (lf 120958896783500) (lf 1144024269602144328) (lf 120958896783500) (lf 120958896783500)) (node (lf 9445602263833815416992) (lf 8265069198701746569292) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397716005191888) (lf 1044951123972915250) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 17249050817) (lf 1098982773421408318) (lf 17249050817) (lf 17249050817))) (node (node (lf 31338833158153) (lf 7822320294045380313118) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 122604941901836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 1071984269629177960) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 1153024870645727282) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205152082650513412) (lf 3309941) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16443220153) (lf 900825490133680192) (lf 16443220153) (lf 16443220153)) (node (lf 1745107) (lf 122607493185586) (lf 1745107) (lf 1745107)) (node (lf 17248936113) (lf 936836692819181580) (lf 17248936113) (lf 17248936113))) (node (node (lf 1243039678052057092) (lf 109964250415176) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953559213) (lf 7527172407557188288576) (lf 12953559213) (lf 12953559213)) (node (lf 1827037) (lf 1099000915765919782) (lf 1827037) (lf 1827037)) (node (lf 8523833451) (lf 792727003643379754) (lf 8523833451) (lf 8523833451))) (node (node (lf 12953329823) (lf 1008922875703066708) (lf 12953329823) (lf 12953329823)) (node (lf 117111747322053) (lf 9298113889528636407886) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 1044951124375568440) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 6494001601647080685604) (lf 3383707) (lf 3383707))) (node (node (lf 95119232770189) (lf 9298167906335885885470) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 1062972117002059788) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255283307) (lf 720654014831771656) (lf 8255283307) (lf 8255283307)) (node (lf 3195205) (lf 8707746011679214305340) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 12819243179) (lf 1008906378532012072) (lf 12819243179) (lf 12819243179)) (node (lf 8117504253868195217548) (lf 950367283044712462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484331) (lf 6493992579054663139336) (lf 16980484331) (lf 16980484331))) (node (node (lf 5167489029) (lf 3441023) (lf 5167489029) (lf 5167489029)) (node (lf 105015777091751) (lf 113261241368654) (lf 105015777091751) (lf 105015777091751)) (node (lf 974931) (lf 1004396186398179364) (lf 974931) (lf 974931)) (node (lf 16443662515) (lf 6936768483318561112078) (lf 16443662515) (lf 16443662515))) (node (node (lf 14564139169) (lf 918839888039215168) (lf 14564139169) (lf 14564139169)) (node (lf 140200686117047) (lf 9298113881832055013440) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369941) (lf 1071972721200316458) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 846774597218435122) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1315106069256880132) (lf 1008893184392364062) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15503777927) (lf 116007603699720) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 1098994320172548156) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 8707709970787567370278) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 16040583335) (lf 1135017065582231592) (lf 16040583335) (lf 16040583335)) (node (lf 131405532717199) (lf 122606955347988) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298226494919463764140) (lf 7674647250169005228040) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13892706443) (lf 954870333990141982) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 1062965521542905892) (lf 2023647) (lf 2023647)) (node (lf 16980549875) (lf 140749299908628) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671579275) (lf 918844280247222307) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047669808) (lf 9371873840927309676616) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 1062965522348212272) (lf 778271) (lf 778271)) (node (lf 9445881521099734106334) (lf 882808891795603516) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31338833174565) (lf 819742001653530654) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 936823494854443016) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 1004417079266902084) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 7231970450385677025328) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3260781) (lf 4765048839) (lf 4765048839)) (node (lf 11289920813158002606098) (lf 1144030862041055272) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510223433) (lf 130856044576788) (lf 6510223433) (lf 6510223433)) (node (lf 140203773485263) (lf 9002947931467330224136) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1225023080049508360) (lf 116561319460904) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 4093992987) (lf 9298086854736732602422) (lf 4093992987) (lf 4093992987)) (node (lf 15101272265) (lf 950363986120392742) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 140748495519780) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777399830) (lf 112163273244748) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 8265096220299510841420) (lf 614467) (lf 614467)) (node (lf 9445746397715736690848) (lf 1071979318806954034) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162371) (lf 1062957274937262148) (lf 3162371) (lf 3162371))) (node (node (lf 57728186064937) (lf 9371846796239801221150) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 950352989259120652) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 1099008065611399276) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277113) (lf 1153024871048380472) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 1098981675520901284) (lf 1008911881190768704) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1744981) (lf 122608164274236) (lf 1744981) (lf 1744981)) (node (lf 15906709681) (lf 1153019370537369612) (lf 15906709681) (lf 15906709681))) (node (node (lf 2080563207) (lf 123158389948512) (lf 2080563207) (lf 2080563207)) (node (lf 16980091053) (lf 900825486644019264) (lf 16980091053) (lf 16980091053)) (node (lf 1810587) (lf 1004399485335765034) (lf 1810587) (lf 1810587)) (node (lf 16980599019) (lf 855777398426681386) (lf 16980599019) (lf 16980599019))) (node (node (lf 1581217) (lf 1144030866671910996) (lf 1581217) (lf 1581217)) (node (lf 117111478853765) (lf 9371954909019137376334) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 1098994319904112696) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 1153014974101405732) (lf 3293453) (lf 3293453))) (node (node (lf 103915728511141) (lf 9372080983420424912926) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 116008006352910) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 1152999579059339272) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 8707800054874742849596) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 11879637135) (lf 900825483422728232) (lf 11879637135) (lf 11879637135)) (node (lf 8707854109071898083468) (lf 1044957718626762766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 1153011673687425032) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 138551552344099) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669479) (lf 116559776251988) (lf 135802102669479) (lf 135802102669479)) (node (lf 581655) (lf 950360687451242532) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 7674692289463813898254) (lf 2007157) (lf 2007157))) (node (node (lf 118759605141654) (lf 954868685058244672) (lf 118759605141654) (lf 118759605141654)) (node (lf 12819292319) (lf 9371954901322555981888) (lf 12819292319) (lf 12819292319)) (node (lf 16980386013) (lf 140751649718314) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529118) (lf 1062947379332612146) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1368103) (lf 819749700785061918) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 950350789967396872) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 140752455172156) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 8707664936990316838954) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176731369638) (lf 1008918473160097832) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8781650092566125265038) (lf 116010825220116) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648378493627318350) (lf 1153022668803866632) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 13892837519) (lf 107212987891742) (lf 13892837519) (lf 13892837519)) (node (lf 66524279136297) (lf 9371810780636921724982) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 1098994318561935396) (lf 2023575) (lf 2023575)) (node (lf 16980549845) (lf 140750642249748) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684894349) (lf 1008916274136809507) (lf 12684894349) (lf 12684894349)) (node (lf 141300197744801) (lf 9371900862525073948744) (lf 141300197744801) (lf 141300197744801)) (node (lf 1826975) (lf 1099000916437008432) (lf 1826975) (lf 1826975)) (node (lf 9408965512754617893054) (lf 1071960076145508412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26940786663433) (lf 7527136360068471586846) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 1044951121154342920) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 1044951125986181200) (lf 7986798631) (lf 7986798631)) (node (lf 3244337) (lf 1153024870511509552) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (node (lf 1089971177395601554) (lf 139646433427496) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573321) (lf 122606553661476) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040960233) (lf 6493893502061884063756) (lf 16040960233) (lf 16040960233))) (node (node (lf 1204243) (lf 123158389325864) (lf 1204243) (lf 1204243)) (node (lf 11585104751533024952346) (lf 9298113876334496874550) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 761931) (lf 950373881725190182) (lf 761931) (lf 761931)) (node (lf 13872496543863466164312) (lf 828753601639153702) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521357582479) (lf 1144026468625399884) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 1008918474770874444) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 950362887816708152) (lf 827459) (lf 827459)) (node (lf 3227907) (lf 1062963872007028816) (lf 3227907) (lf 3227907))) (node (node (lf 1342130965958639626) (lf 9298077834343338311710) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13893214411) (lf 1004400582834143244) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 140753462091886) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 8707746009480191049784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885902347) (lf 3539321) (lf 2885902347) (lf 2885902347)) (node (lf 134153036562596) (lf 918844286689706056) (lf 134153036562596) (lf 134153036562596)) (node (lf 102762089264516544363790356) (lf 114359947386960) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248886993) (lf 1153025967607234572) (lf 17248886993) (lf 17248886993))) (node (node (lf 1237127) (lf 878307492667850806) (lf 1237127) (lf 1237127)) (node (lf 4362592311) (lf 7822338327135587500096) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 950362886877184042) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 140748898172970) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 1144037459110920227) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 1008922872817385556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 950363987596787772) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 1153018272636338212) (lf 3522833) (lf 3522833))) (node (node (lf 130304007577741) (lf 112161729380392) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 950350790370050062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 765699906710355976) (lf 16846282987) (lf 16846282987)) (node (lf 3424585) (lf 8781713131959281877052) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 7674728344649111994430) (lf 90119)) (node (lf 6936768500368374268044) (lf 138550008840232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 950357387439915022) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 855771899257929736) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 34638307680295) (lf 954875282731991116) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269854716114) (lf 130856044986478) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1071986469257216176) (lf 828750301896310798) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12282224791) (lf 954870335600754742) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 7822347334334842257472) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 1004410480452206634) (lf 2056347) (lf 2056347)) (node (lf 141304224768245) (lf 882802294725836848) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1368227) (lf 139651063988344) (lf 1368227) (lf 1368227)) (node (lf 6912811079) (lf 9372081013107238862932) (lf 6912811079) (lf 6912811079)) (node (lf 7315726437) (lf 1004417078730031164) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 1153025969217847332) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819194023) (lf 105561169854504) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465414) (lf 140751649488910) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484301) (lf 7674611221371986198536) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891447050372) (lf 819744752982736926) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418983) (lf 1144037462198173792) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777863) (lf 1004407181514620964) (lf 1777863) (lf 1777863)) (node (lf 66528306045013) (lf 91270202834964) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080595987) (lf 1008913531800387648) (lf 2080595987) (lf 2080595987)) (node (lf 1581121) (lf 7822338331533634011208) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 950362887279837232) (lf 16980353229) (lf 16980353229)) (node (lf 141304358985975) (lf 882806692772347960) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10847144912192639614982) (lf 1008900885134966814) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754491495030974873608) (lf 1004399483054063624) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906676901) (lf 1062972120357503038) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 1153052357899960362) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 13221601413) (lf 13221601413)) (node (lf 4362477609) (lf 1008919572671741992) (lf 4362477609) (lf 4362477609)) (node (lf 5436465229) (lf 122608700391444) (lf 5436465229) (lf 5436465229)) (node (lf 1958123) (lf 1153024867827154952) (lf 1958123) (lf 1958123))) (node (node (lf 3288457225) (lf 100066497314856) (lf 3288457225) (lf 3288457225)) (node (lf 1515703) (lf 7600977392753112088630) (lf 1515703) (lf 1515703)) (node (lf 8120901717) (lf 1004396186532397094) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 846766900637040676) (lf 8121147447) (lf 8121147447))) (node (node (lf 120957017735308) (lf 109964249989192) (lf 120957017735308) (lf 120957017735308)) (node (lf 9445602264933595545760) (lf 1144024264971583560) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401457315920) (lf 950362887414054962) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249067201) (lf 1044939577892864062) (lf 17249067201) (lf 17249067201))) (node (node (lf 31339370061861) (lf 9298023791147809767454) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906121) (lf 1098994316682887176) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 1062977069569114216) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 8560226095687728234544) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443220147) (lf 100067101835318) (lf 16443220147) (lf 16443220147)) (node (lf 15101206729) (lf 116010289201200) (lf 15101206729) (lf 15101206729)) (node (lf 16040927441) (lf 792721504743063564) (lf 16040927441) (lf 16040927441))) (node (node (lf 945853788618670227) (lf 139651063988264) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953559213) (lf 1135007169977974838) (lf 12953559213) (lf 12953559213)) (node (lf 614427) (lf 1071972720931880998) (lf 614427) (lf 614427)) (node (lf 8523849851) (lf 1062940782262845478) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843072142) (lf 1135020368882270286) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 9372081008709192351820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 1004410481391730744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 140753058922600) (lf 3318163) (lf 3318163))) (node (node (lf 97318390292621) (lf 9298113863140357341214) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634004080183119200394) (lf 1004407179904008204) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108541542600) (lf 6936606350433440595976) (lf 128108541542600) (lf 128108541542600)) (node (lf 3522881) (lf 1153025970828460092) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 8560226106682844512324) (lf 1106053)) (node (lf 8707709974640019669132) (lf 918834384642424872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1004406080526581774) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639370194860933196) (lf 1098966279136378888) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015777091763) (lf 1144026467081896012) (lf 105015777091763) (lf 105015777091763)) (node (lf 974937) (lf 950350791846445092) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 1062937482520002574) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416376969) (lf 1144021519950659638) (lf 12416376969) (lf 12416376969)) (node (lf 69823216672799) (lf 9371873836529263165504) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 1044957720505810986) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131228) (lf 1071953479075741744) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1315073083908046852) (lf 918821190502776862) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 13490512007) (lf 1144052852273938552) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 1062972120223285308) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 8560081975002093977638) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 16040583339) (lf 927851479636181032) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967755) (lf 116009617113108) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127590573) (lf 7674638242969750470664) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301854223) (lf 900827138461597726) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651925142) (lf 7379562420672666271798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 1004417077119418404) (lf 2023635) (lf 2023635)) (node (lf 13724936101522781798484) (lf 104464342564884) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269907) (lf 1135014321366990912) (lf 1269907) (lf 1269907)) (node (lf 35738222010417) (lf 8265069196502723313736) (lf 35738222010417) (lf 35738222010417)) (node (lf 794719) (lf 1004410480854859824) (lf 794719) (lf 794719)) (node (lf 140204578889919) (lf 1071957877122252856) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 127005875298439) (lf 7084369466302363254814) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 1004406080123928584) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 140751649882174) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 8560118009296671146032) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 1581233) (lf 1008922871206674472) (lf 1581233) (lf 1581233)) (node (lf 53331750395977) (lf 127558314950676) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718415) (lf 8560226073697495678984) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435924489) (lf 107215269134376) (lf 5435924489) (lf 5435924489)) (node (lf 4228358187) (lf 9371864823832450269238) (lf 4228358187) (lf 4228358187)) (node (lf 15101272277) (lf 1004403883113906214) (lf 15101272277) (lf 15101272277)) (node (lf 17114783987) (lf 1044925284241702948) (lf 17114783987) (lf 17114783987))) (node (node (lf 120958896832652) (lf 954875282128011340) (lf 120958896832652) (lf 120958896832652)) (node (lf 1597507) (lf 927853681478058060) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 1044957721042681906) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304224555201) (lf 140750240350270) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 57728185999397) (lf 8265042151815214858270) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 122606285062156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 1099005866588143720) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178809) (lf 8707718984583891894322) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13490004103) (lf 3252619) (lf 13490004103) (lf 13490004103)) (node (lf 16443187365) (lf 918839888643194944) (lf 16443187365) (lf 16443187365)) (node (lf 1728707) (lf 116010826072120) (lf 1728707) (lf 1728707)) (node (lf 16040730801) (lf 6936768482219049484300) (lf 16040730801) (lf 16040730801))) (node (node (lf 151738241949700) (lf 116559776604244) (lf 151738241949700) (lf 151738241949700)) (node (lf 139101174472877) (lf 7600959383852160712768) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810643) (lf 140751649685542) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 801734202898137130) (lf 1040507) (lf 1040507))) (node (node (lf 15100813471) (lf 1008922877850550356) (lf 15100813471) (lf 15100813471)) (node (lf 125907840344261) (lf 9371900865823608832078) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 1044957721445335096) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 6789149506826970382372) (lf 3293449) (lf 3293449))) (node (node (lf 130303739125925) (lf 9371954882630858309662) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 1071979316256817164) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 6493893499862860808200) (lf 7315742795) (lf 7315742795)) (node (lf 3227973) (lf 8781532987974186729532) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 11879669903) (lf 100063611633704) (lf 11879669903) (lf 11879669903)) (node (lf 8707800064226900869260) (lf 1004410478573158414) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 6789140484234552836104) (lf 15906726093) (lf 15906726093))) (node (node (lf 1207006482449645572) (lf 3473791) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015777091735) (lf 1135020367338766414) (lf 105015777091735) (lf 105015777091735)) (node (lf 679959) (lf 950356289404665892) (lf 679959) (lf 679959)) (node (lf 16577880243) (lf 7674638246268285353998) (lf 16577880243) (lf 16577880243))) (node (node (lf 14564139145) (lf 918841539252813888) (lf 14564139145) (lf 14564139145)) (node (lf 12953575583) (lf 9371900858127027437632) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 1071979318270083114) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 855781796473192498) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11611185285) (lf 86869471985694) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 122604673466376) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 140750105501756) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 1153024869840420902) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 16040386703) (lf 1144024264971190312) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297862) (lf 116010288283668) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 1153019370268934152) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 1008895937332641822) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 8265006136212335362102) (lf 1515577) (lf 1515577)) (node (lf 1826967) (lf 1062972118612672548) (lf 1826967) (lf 1826967)) (node (lf 16443662549) (lf 140749836845076) (lf 16443662549) (lf 16443662549))) (node (node (lf 10805797005) (lf 918844288233209928) (lf 10805797005) (lf 10805797005)) (node (lf 1441187618913452080) (lf 8265096218100487585864) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843423) (lf 1062972119417978928) (lf 1843423) (lf 1843423)) (node (lf 9445881521099733975230) (lf 936852087324147772) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 22542605918217) (lf 9297978755151535980574) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013061) (lf 950373879711924232) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 1044951125180874820) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 7674692308155511570480) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 12282388627) (lf 123153356161064) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 134154579509268) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773452495) (lf 1153035862943596552) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225023082331226124) (lf 123151745089571) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 8254890027) (lf 9371873831031705026614) (lf 8254890027) (lf 8254890027)) (node (lf 1843417) (lf 1004407181648838694) (lf 1843417) (lf 1843417)) (node (lf 16577781943) (lf 765703206855852070) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777399822) (lf 1135019267223158860) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 954875279242330188) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1098994319501459506) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 1071964474192019524) (lf 3187075) (lf 3187075))) (node (node (lf 57727649128457) (lf 7822338308443889827870) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 1004396184787566604) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757368004680) (lf 140753327775852) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359035) (lf 1153025970560024632) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 134153036562610) (lf 105564659974208) (lf 134153036562610) (lf 134153036562610)) (node (lf 64327672045589) (lf 116011228725310) (lf 64327672045589) (lf 64327672045589)) (node (lf 17248919761) (lf 7674692288364302270476) (lf 17248919761) (lf 17248919761))) (node (node (lf 3691241495) (lf 11543707715) (lf 3691241495) (lf 3691241495)) (node (lf 2072765) (lf 9298059838636526469184) (lf 2072765) (lf 2072765)) (node (lf 1827019) (lf 950357389318963242) (lf 1827019) (lf 1827019)) (node (lf 17114816755) (lf 936842191719497770) (lf 17114816755) (lf 17114816755))) (node (node (lf 1843361) (lf 123158389522528) (lf 1843361) (lf 1843361)) (node (lf 117111747289221) (lf 1135020364117508174) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 1099000916973879352) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 6789194542823244169252) (lf 3326221) (lf 3326221))) (node (node (lf 97318390243469) (lf 100067101294632) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 122606285078542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 936823494652624904) (lf 16846266603) (lf 16846266603)) (node (lf 3211591) (lf 1153035866433257532) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 16040468647) (lf 918839882200645672) (lf 16040468647) (lf 16040468647)) (node (lf 1695823) (lf 1062965520066510862) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 6494001586253917896712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11610988677) (lf 86865915215902) (lf 11610988677) (lf 11610988677)) (node (lf 105015642841255) (lf 1135023665873649748) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 1004403882979688484) (lf 974871) (lf 974871)) (node (lf 68727597867123) (lf 8707709957593427836942) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 118759605059720) (lf 954870336271843392) (lf 118759605059720) (lf 118759605059720)) (node (lf 17114325175) (lf 1135012667536113728) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 140752455024682) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902398014) (lf 1071954578587369522) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10846928731713944436742) (lf 864785697058848798) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729259970569) (lf 1004393985495842824) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1004410481794383934) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 8707709972986590625834) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 1071953479747289230) (lf 112158239719464) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092016033906830) (lf 122607894986772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740300103758) (lf 7231970428395444469768) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 927828394254614662) (lf 1134996726899245086) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023593) (lf 7822320307239519846454) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 1099000915631702052) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 747687708834709540) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832377997) (lf 1008916278633300040) (lf 14832377997) (lf 14832377997)) (node (lf 141300197728417) (lf 1008916275747618888) (lf 141300197728417) (lf 141300197728417)) (node (lf 1843297) (lf 140751649767472) (lf 1843297) (lf 1843297)) (node (lf 17249067261) (lf 1098981673909780540) (lf 17249067261) (lf 17249067261))) (node (node (lf 57727649128487) (lf 7600923336363444011038) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502109321) (lf 1044957718224109576) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 1062965524495695952) (lf 6912794663) (lf 6912794663)) (node (lf 3326257) (lf 1153025970023153712) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (node (lf 12685090995) (lf 1144052852273938472) (lf 12685090995) (lf 12685090995)) (node (lf 14027448521) (lf 116009618112550) (lf 14027448521) (lf 14027448521)) (node (lf 17248936173) (lf 7674485122781442850828) (lf 17248936173) (lf 17248936173))) (node (node (lf 1543675923) (lf 10939727912) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532353863706) (lf 9371900852629469298742) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1007709) (lf 1004417077253636134) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466033208) (lf 846768000148668454) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014166282383) (lf 954876383787122766) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734412161093) (lf 9298167931624653324364) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 1004406083345154104) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 1071971071261786192) (lf 3252619) (lf 3252619))) (node (node (lf 11611234443) (lf 9371864810638310735902) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1004403881369075724) (lf 15772262603) (lf 15772262603)) (node (lf 13282196222757367775272) (lf 140753864745076) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375425) (lf 8781532985775163473976) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 954873083708735560) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 122609506451536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248886961) (lf 738678309348737038) (lf 17248886961) (lf 17248886961))) (node (node (lf 1499287) (lf 918841538581725238) (lf 1499287) (lf 1499287)) (node (lf 4362592287) (lf 8265060184905422045248) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 1004406082405629994) (lf 2056403) (lf 2056403)) (node (lf 68727329366077) (lf 801737501433020464) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 319523) (lf 1144037461594194016) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 9298167936022699835476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1004407183125233724) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 8560118002699601379364) (lf 3178773) (lf 3178773))) (node (node (lf 103915460010125) (lf 113261241024552) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1004393985898496014) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 792721504474628104) (lf 16040943819) (lf 16040943819)) (node (lf 3457353) (lf 9003074060844199149628) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 1153035866567475262) (lf 155655)) (node (lf 8707709976289488486564) (lf 139649520484392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 950360685974847502) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 936836692550746120) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 34638307581975) (lf 1008918478260535372) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109380) (lf 134154579869812) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153052362329948336) (lf 846764700405825550) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 12282159239) (lf 1008906383028650038) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 8265069192104676802624) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956932425629850) (lf 950373881993625642) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224768237) (lf 936845490254381104) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1400995) (lf 94568603516958) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 1135030259722158176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 1044951124644003900) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 1153049058962374692) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 11476983951) (lf 1135012667535654952) (lf 11476983951) (lf 11476983951)) (node (lf 100948774286038799349235726) (lf 140752454795278) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484269) (lf 6789194527430081380360) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 878301993499017246) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 138550008840312) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023641) (lf 950367284521107492) (lf 2023641) (lf 2023641)) (node (lf 68727329300565) (lf 96767761055764) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080595979) (lf 105564055994432) (lf 2080595979) (lf 2080595979)) (node (lf 35738356260921) (lf 8265060189303468556360) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810637) (lf 1004406082808283184) (lf 1810637) (lf 1810637)) (node (lf 141304358985919) (lf 936849888300892216) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12282290311) (lf 94568604172318) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527527676485877768) (lf 950360685572194312) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 1071972722542493758) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 1153019372953288752) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3260777) (lf 13221798021) (lf 13221798021)) (node (lf 167130062790696) (lf 113257751363624) (lf 167130062790696) (lf 167130062790696)) (node (lf 53331750412361) (lf 116012436029460) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 7674701293364533772296) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435940873) (lf 100060054863912) (lf 5435940873) (lf 5435940873)) (node (lf 12953526455) (lf 7822338321638029361206) (lf 12953526455) (lf 12953526455)) (node (lf 6510288969) (lf 1004399485067329574) (lf 6510288969) (lf 6510288969)) (node (lf 8523800691) (lf 855774099891798052) (lf 8523800691) (lf 8523800691))) (node (node (lf 120958896832666) (lf 1135017068199903304) (lf 120958896832666) (lf 120958896832666)) (node (lf 9445602264933595480224) (lf 9372081006510169096264) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345474257) (lf 950367285460631602) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358772929) (lf 1062953976402378814) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 26940786647049) (lf 9371810767442782191646) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 140752454746120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 1062977070374420584) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 1153055656837546032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3195253) (lf 1122313) (lf 1122313)) (node (lf 16443138213) (lf 1135007173199233078) (lf 16443138213) (lf 16443138213)) (node (lf 1008921229322191048) (lf 122607358967856) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040927409) (lf 801728703997820940) (lf 16040927409) (lf 16040927409))) (node (node (lf 151734014066692) (lf 105564660326464) (lf 151734014066692) (lf 151734014066692)) (node (lf 1581245) (lf 1144014369366933558) (lf 1581245) (lf 1581245)) (node (lf 1007643) (lf 1071979318001647654) (lf 1007643) (lf 1007643)) (node (lf 1024123) (lf 1071947981517602854) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140077751713934) (lf 1144027563506122787) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 8265096221399022469198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 950373882933149752) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 140753461575790) (lf 3326211) (lf 3326211))) (node (node (lf 130304007577771) (lf 9371900839435329765406) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 1004417075508805644) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 7674476113383164837896) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 7674728343549600366652) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 9003056050843736145988) (lf 1138821)) (node (lf 8707709976289488437388) (lf 927841584031383592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 950363984509779982) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788191944845590604) (lf 140748226887688) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 954876382243618894) (lf 101717107957927) (lf 101717107957927)) (node (lf 729111) (lf 1004393987374891044) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 1098966279539032078) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416458889) (lf 900825489529700416) (lf 12416458889) (lf 12416458889)) (node (lf 12953575607) (lf 8265096213702441074752) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 1062965521945559082) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131196) (lf 140749300826160) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1315106069458231330) (lf 927828389891735582) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15503843527) (lf 950337595827666952) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 1071972722408276028) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 1153018272770555942) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 16040419471) (lf 1008916274136809512) (lf 16040419471) (lf 16040419471)) (node (lf 114912858300559) (lf 122606686879764) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307497500845) (lf 8560081958509419560968) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480971) (lf 918841536971112478) (lf 10671480971) (lf 10671480971)) (node (lf 9076626847213796245654) (lf 7527136373262611120182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 1044951123033391140) (lf 1728663) (lf 1728663)) (node (lf 13724936103172250566740) (lf 17181179924) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1269899) (lf 1144019869408149568) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 927851482454802504) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 1044951123838697520) (lf 778319) (lf 778319)) (node (lf 140204578824383) (lf 140749837697080) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1035927981061849222) (lf 7822239229252087496734) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 1004407179635572744) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 140752455188542) (lf 7449944167) (lf 7449944167)) (node (lf 3244331) (lf 1153022671488221232) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 12953460909) (lf 116556286296104) (lf 12953460909) (lf 12953460909)) (node (lf 5436448841) (lf 129756532932628) (lf 5436448841) (lf 5436448841)) (node (lf 2089199) (lf 8707800026287440527368) (lf 2089199) (lf 2089199))) (node (node (lf 5436219405) (lf 112161125400616) (lf 5436219405) (lf 5436219405)) (node (lf 4228358171) (lf 7822347328837284118582) (lf 4228358171) (lf 4228358171)) (node (lf 14564368585) (lf 950362886608748582) (lf 14564368585) (lf 14564368585)) (node (lf 16577880247) (lf 1062939682751217700) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 954875284275494988) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 9298086866831360507980) (lf 565315) (lf 565315)) (node (lf 9445746397716005191840) (lf 1062965522482430002) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248821441) (lf 936856485370658884) (lf 17248821441) (lf 17248821441))) (node (node (lf 57727112224777) (lf 900806794946347038) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 1004392886252634124) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 140753059438696) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 7010609525898806263864) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13490004101) (lf 3375481) (lf 13490004101) (lf 13490004101)) (node (lf 16443220133) (lf 927847087897952320) (lf 16443220133) (lf 16443220133)) (node (lf 1990867) (lf 122607895838776) (lf 1990867) (lf 1990867)) (node (lf 17248919785) (lf 7674638245168773726220) (lf 17248919785) (lf 17248919785))) (node (node (lf 1237015) (lf 116561320181844) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 7822320312737077985344) (lf 16980123837) (lf 16980123837)) (node (lf 1810635) (lf 140752454991910) (lf 1810635) (lf 1810635)) (node (lf 17114833147) (lf 828755800662409258) (lf 17114833147) (lf 17114833147))) (node (node (lf 12953329823) (lf 116561319755860) (lf 12953329823) (lf 12953329823)) (node (lf 112713432342661) (lf 1008919574282502222) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 1062965522885083192) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 8560036937906308562980) (lf 3178765) (lf 3178765))) (node (node (lf 103915460059277) (lf 1134993975838441502) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162573) (lf 1099000914021089292) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 6936615357632695353352) (lf 7315742763) (lf 7315742763)) (node (lf 3260741) (lf 1153029269363392572) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 16040468651) (lf 1135007169977434152) (lf 16040468651) (lf 16040468651)) (node (lf 8707854109071898132620) (lf 1004417075643023374) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 7674584199774221926408) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 135802505339063) (lf 1144027566593523790) (lf 135802505339063) (lf 135802505339063)) (node (lf 778263) (lf 1004399484933111844) (lf 778263) (lf 778263)) (node (lf 16846315699) (lf 1153018271159943182) (lf 16846315699) (lf 16846315699))) (node (node (lf 101165808402568) (lf 927847087293972544) (lf 101165808402568) (lf 101165808402568)) (node (lf 17114341567) (lf 1008911877701107776) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 1098994318964588586) (lf 15101305045) (lf 15101305045)) (node (lf 9445872510601273245884) (lf 936846589766008882) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15369347237) (lf 1134993975837786142) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874311) (lf 950349690455752712) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 140751649865788) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 1153049059096592422) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 16040583311) (lf 927853678659469352) (lf 16040583311) (lf 16040583311)) (node (lf 8191291231262545068174) (lf 122607358050324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538450182222) (lf 7674674271766769500168) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 113810124955783) (lf 1008913529518686238) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953558569) (lf 864791192066850870) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 1071972720797663268) (lf 2023623) (lf 2023623)) (node (lf 139104664461525) (lf 1062952873400696852) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12684894363) (lf 927851485340483656) (lf 12684894363) (lf 12684894363)) (node (lf 106115691421857) (lf 954873080219074632) (lf 106115691421857) (lf 106115691421857)) (node (lf 1827023) (lf 1071979318672736304) (lf 1827023) (lf 1827023)) (node (lf 9445881521099197104318) (lf 1044938478381236284) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57727112241189) (lf 9371765731446508404766) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 936823495659749384) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 1062965523690389572) (lf 7449927751) (lf 7449927751)) (node (lf 3178801) (lf 8560136023695180660784) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 1135030259721961512) (lf 16308953267) (lf 16308953267)) (node (lf 123709085573325) (lf 17181696020) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 1153049057083326472) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225023082331226120) (lf 123156241842216) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4228276267) (lf 8265096208204882935862) (lf 4228276267) (lf 4228276267)) (node (lf 1777865) (lf 950367284655325222) (lf 1777865) (lf 1777865)) (node (lf 1144050111280365750) (lf 792724804620124198) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10551960982613777367054) (lf 1135019269370642508) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 9298113888429124780108) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 140751649783858) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 140750643003460) (lf 3195139) (lf 3195139))) (node (node (lf 57728185999369) (lf 8265060166213724373022) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181279307) (lf 1004399483322499084) (lf 7181279307) (lf 7181279307)) (node (lf 13282196222757368004648) (lf 140753327874156) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244349) (lf 7674728341350577111096) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2885787659) (lf 3473785) (lf 2885787659) (lf 2885787659)) (node (lf 134152768077988) (lf 1135012670757371968) (lf 134152768077988) (lf 134152768077988)) (node (lf 64327135043605) (lf 122608298491966) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248919729) (lf 8707709956493916209164) (lf 17248919729) (lf 17248919729))) (node (node (lf 1237139) (lf 13087637624) (lf 1237139) (lf 1237139)) (node (lf 16980091053) (lf 9371846814931498893376) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 950360687853895722) (lf 2056415) (lf 2056415)) (node (lf 17114816747) (lf 1044928582776586282) (lf 17114816747) (lf 17114816747))) (node (node (lf 15101075617) (lf 1135030259721961507) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172896167502018) (lf 1144027563506466894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 140751649833016) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 6936768495413189017636) (lf 3375377) (lf 3375377))) (node (node (lf 130304007577765) (lf 105564659515432) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827885064449117683724) (lf 950349690858405902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 738678308946083848) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 8707908141265799938108) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 12819243151) (lf 927847081589604392) (lf 12819243151) (lf 12819243151)) (node (lf 61028331806735) (lf 1071972719321268238) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484325) (lf 7674593206973476683784) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758472325) (lf 107212987236382) (lf 13758472325) (lf 13758472325)) (node (lf 105015642841239) (lf 1144030865128407124) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038938879508502) (lf 950362886474530852) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306159701) (lf 1153024868229808142) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 972878685320429704) (lf 1008911876090232867) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 140200551833759) (lf 1144019866925072448) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 950357389721616432) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544365527102) (lf 140749435043890) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10847144912192706764834) (lf 900814494077878302) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729796874249) (lf 950352988990685192) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1004417078864248894) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 1153024870108856362) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176731369614) (lf 1135019264605519912) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1712209) (lf 116011093688340) (lf 1712209) (lf 1712209)) (node (lf 1648386740300070990) (lf 7674692286165279014920) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 1006739465) (lf 1135014319085289502) (lf 1006739465) (lf 1006739465)) (node (lf 1405158271937331240) (lf 8265042165009354391606) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1777753) (lf 140751649669156) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 765702107344224292) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14832607393) (lf 1008916274136809539) (lf 14832607393) (lf 14832607393)) (node (lf 141300197630113) (lf 9298167929425630068808) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517712) (lf 140752455073840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002337) (lf 140750106132540) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 31338833174537) (lf 7822284265248361283614) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 1062965519663857672) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1071979320820219984) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 7674728336952530599984) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 12416606373) (lf 864791195556511798) (lf 12416606373) (lf 12416606373)) (node (lf 15101206735) (lf 122606687879206) (lf 15101206735) (lf 15101206735)) (node (lf 16040960209) (lf 1152999579327774732) (lf 16040960209) (lf 16040960209))) (node (node (lf 1812111379) (lf 13087211560) (lf 1812111379) (lf 1812111379)) (node (lf 1548349) (lf 1008906380142968886) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 1044951123167608870) (lf 761883) (lf 761883)) (node (lf 13872496543862660726840) (lf 882796797167697958) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191075032088930599054) (lf 1008919579315667022) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 42336097181701) (lf 9371954907919625748556) (lf 42336097181701) (lf 42336097181701)) (node (lf 942183) (lf 950363987328352312) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 140751448309840) (lf 3260675) (lf 3260675))) (node (node (lf 15772000427) (lf 927828392710619166) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 950362884863918092) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757233557544) (lf 5239505895649074839560) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3408193) (lf 1153029269094957112) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930803) (lf 109962706485320) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771141) (lf 127557510103144) (lf 134704738771141) (lf 134704738771141)) (node (lf 15638077617) (lf 765699907113009166) (lf 15638077617) (lf 15638077617))) (node (node (lf 10671546515) (lf 927841584031383587) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 918839885153534016) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 950363986388828202) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 828759099197292592) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 352291) (lf 1144037459110920259) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 9371954912317672259668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 950367286131720252) (lf 1597603) (lf 1597603)) (node (lf 3195157) (lf 1153022670682914852) (lf 3195157) (lf 3195157))) (node (node (lf 130304812884133) (lf 116559775957032) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 950352989393338382) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 801728703729385480) (lf 16040943787) (lf 16040943787)) (node (lf 3490121) (lf 1153051259596275772) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p32362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d861698e37211a38fc0c185a5033207b412f90751c491d763e1886d0f5d1c3e2f485af0c161594426887d10711aa68398e53211a38fc72786fd0b1a37d41698e3703061aa4726859f0cc60664728825f0bd238cc30580e110a21d743c082d11c4a07ac6f3803101cd1aa68468e3f05a638dc35485cf0d0a097c719870f0eab0b2c723470fa11a38fc116908685ab1c3c278871685a70b548398e530d5238b472a82d30eaa19bc726475583a61b640ca8a0285a70b4c6f382d5211e07b4712807702fe423471f8e550d5238b4196876103b61eac3aa87b70cde091c0e98e4c8ed7017c25e47619caa0b542f8865d1ca111d61aa837e85ab11d4023835520e60b540cb876107ce0dfc3ac84cf176a41da3b0c6a91c5a423471f832d20e6394c72786fd0b1a0b8c3ec876110a6184223ace4b05a6379c72790731ca61aa4716908d1c7e0cb423a8df48c1f217c434447587e200d41a786fd0b1a11dc171836920de1f5a16ac2d320e6394c8348e4b1bea11dc84442d39bea423471f8043211e08048398e531c9e1bf40cb858d03d638942f7817f011e2edc5d990ab08e611dc23a8e4b06aa0dfc1f3860f109a1d543d581db05a60b5403e807909d2208c3b5877701a542ae8468e3f0086423c10090731ca6393c37e858d03d638942f7817f0c16213442887550eba1eac3c081db000642a600480e8a14f08cc723509f8c16091c852884ea11f1aa4716908d1c7e0cb48398e53030606642cf85a51c9a393c0e986fd13ee28143a5868aa11b41cc72986a91c5a060c1348e37211a010c0fe81990b3e39340e986d9140542361318e331bea41cc72981831bce00c484f90691c960d3c2c9847721460da484683f11c9e16942fc8199001e0782846cde7213e41a472590731ca637d4018847704c638cc0708e25211a01dc6fa82631c6603848398e530d1a06041348e370f561efc0ed8253211e17c41408e471ca208cc70f50a381c21fbc3b0878301d1427e6fa803104c638cc07090731ca606040f481ff032a065c7128e4f0bde01dc2c681db0f561d543be884d213e0f9c1f88e4b06aa0dfc23980e8a13f1834727508b8bde05fc84f5073a0e6422c85181eb1bce1aa471682671c660b2c723905984564162852c87f0f71428e84585a90306066413380431c6642863548e2d0596391c115905aa11709bc8458e3ea13f01dc1f8860d109a1d543d581daa13b394442bc2371be11da63b48856a13721f43cf50998cba39523d1c75d0f45425e3da883f8aca1da441f50958bea17dc2835093848e42463cf887d0f6d06b62c08025035a160401286d5020e0ac2840c7a10edf21fc3d646a98d524204354876f211f0b3416b8e3304c638fa846c7550efa03aa3b7c2111c491aa63548e5320e6423472386a91ca60b2c3b747c58ec21f12846c6a91ca609bc71f8213211738941339074a0e709bc71f506b8f7e21f43e6476f84ce38ca354ce1f1bea41cc0c1869b0d5239342cf90690332392c02184770ce64222355c8650edd1aa63558e3304c638fc35486fd10cf393c33b8e548d5341ac71b86d90b0e07042da86a90bad1d661aa80470b560dea357c355008e16ac1be46a9a0d638dc36c85871bea210442187550eb21e7c3bf884f10ce1abc354847308ee15847258355008e16ac1bf83e72116183c727508b881a379c0188e37038216d40be80e7000e06823c2c17d033d1d963b28784a113379c7258bb51c9e10541f88a850a461222432c87d0f551aae0be8df520e641ac71b80e10d1a0a0412987bf0eaa21948348e4b0b2611dc35586d91c9a19f472a508785a23892842c7a1210721fc3e050818432391a20dc181000e0124129827d035d105620d84ef082941fe1ef8416a0f740ec0a55073a0e6392c2d581f71c9e07cc71f81f51bce078c712819505a238cc1338e530b1a394c37e8df5006201dc2f78bb520f6183c83ec09510aa1dce4148772a0f70d541f3837b06fe41e626790778a461212839c1f51bce078c712807703ee393c0f98e3f0b1e0fc4839907585a238ca839c035069e099c6fa8e5308ee02541b490718ee241be43687eca0db01dc04a506b84be09a47198e3f05a20b2c71282131c8d41a60c180470b560662833c85120cb21b43cb50638b2200dc0c950618c06022c0f0483b8eba20ec2b2505f8c1a41763d5887d1099416e6f39059818237c282bc517099a153282ac17f009e0682829c0ad161141464478788a09f01342da81a0a09b0bc40ca827aa09704bc0458506a0931a4c2cd86bea08f1b0c36f90458666410e43988750fc11ff643187fca08306f40d88e18a07f04ac0af502b8a6e40aa5f1c3bb075a12f21e8cbe317ca12f2099c13300490f2e1e884a5079517ee2fe85fb0a0d40f626b811ca07704b40978024a073135c08f5037905a177e44288148bbb177c2aa85dca06b2214416503387aa0fd2818c3e3087940be29c84bd0e4a141a396c539097a1cb42834497893a125c38e502d8a6e0e241ed8455086d116e29a845b20570e2421d502987b61042813c53302521bb40aa90258e3a04863c88835112d045e09084a9022d408e2f7860aa04316bc2f8863a8c57186431585808c37186c3168580a03f0c0480b501d8a5a13042858540a03704ac0b050198a1a11442a1501781ea054a80ac50d08a20fd2040c081010a141a809c17b0321) (ReplayFast.packedGroup 6 0x14943128712a0b714c436583030e39416629886cb061a1c7282bc71d206b2234729c88f0fba0cba728c3050a661e7e287879f1c4a220c2468885105a1502727c5350a3a153a723c389079d38de44288829c6714cc17e812902a5205e43a88169c4b14c4372879f0e3a220c70fc8851121385e0a9849d0e3937d607c811a9be31c042a090351105379e373870097c720d43c8486b906620d443c4867865e214e3c487c1911e1f723d5c0fd0da60ab23cfc6e50e011e5e29a9056832300ec0c84755899e148c24146018a3e0dac241419f8b96172425e4063830a172c031419383be16020a0c7610f2504e60c98e470c0238cc16b8e25033e089c0a0813920b638b2109c59d17c6179209cc1931c8e180471982d71c4a061c1658e3f03de2ed45dc8138833f064c72386011c660b5c71281411c5a0b4c70b817b1c3e0a140d882131be208bc72885b90f3e067a109c1411c5a0b4c70b8e1f0362180471981931c8e0a140bd804f0f3e06720a0c1931c8e180471982d31c2e05ec0a08e530d1a0b5c71282150422085c6f88e1f1ca2013c14285b9034a1e8443f87c104a603846fa41418326391c3008e33028221fc3ca82d71c4a084470f82cb1c7e09ac71b82d31c2e06cc84641418f42050471b826b0ea905060c98e470c0238cc0a082128eab38fc3008e3303261d52109c2d71c49064e10981931c49084e3d582d31c2e084c1128e2d0362387a0c9c7ab05a6385c0bd819310da1ebc4358e2d0362387c11982312171064e429879705a6385c0bd90610325214e3d586011c660b4c70b85951ca60b4471f88671c5a071442948678f560b4c70b82191c3e06cc429c26b1c6d1eae1698e1702f61eac70f8225046608c47128e511be242dc3d7886d0f2e42323ebc3e70c191eae3d58e2505a6385c84687ad0f2637c443e823720b11eae3008e33045a39442dc88530f3f42f43cf460185a6385c0bd87d71c6e219c71681c51c9e1e4c43e879f0f56387c85f8e471bce389411586011be1379e85f8e470f56387c727879310fa1f5c71b82d31c2e219c71681c51bce1eb484e47aba17e391c727879310fa1eac1698e1702f6089411982312172389285fc8671c5a1f5c71b832b05a6385c0e290a11c9d42d62fc808303e20782857c2830b7242ba727c7d71c6e0b4c70b88671c5a0714846486790ce084c7128e4f05a6385c10c821f216a387a435c22110d60b4c70b817b043e4302727c7d71c6e0b4c70b81cd1c9a42fc3398e4e90af062434a82a510ae06ba85ec87d0f264232433c867217a42fe1698e170fae38dc0bd81b31c3e086c6f882111c4a17bc03c81db0f5e21b43cb90631be942f61698e170b22391c3eb8e3702f6063c3c9887d0f3e1eac85e8e250bde42fc1418e1f043643068588df0a17f0b4c70b817b03b6001403c819d1be2086c70f50bd8fae050471b50bb8b821a5415087290dad42e67288df1216f17c4858508d85a6385c0bd908ca16b37c43d6c04f02f61eb40d085550aba063c85590b08f5b05ec3cf87a110fa21fc3c987ad031e155c858508da11a0632859c05b09791f6642f87d8a16301e40ed50af82f606cc0cf414185a6385c10882131c3e391c0d98140a15b0d3c1f88368a15721943c947f190521fc2853d09b0f25103e0bd81928803100420785069cab0ffc283440b8816141a434c5c10b011f5e3eb8df504ba38fc1308e5305a6385c0bd8595006e064c3cb886d10a23954335867710d1429637e860a9c970e3401247d783120b4c70b817b176a2ee471687d70362072470f8e4d051e17140d7801900c2096c130856b0d2a37d472980370b2a064c3cd85e510520e545f187f11c9642661a7847706cd215e00c825a8faf1f5c85290ab00ba37c412e8e3f10ae1e4c43e87ab2132429c71250a59c5a1f5c1698e1702f6171472690a704ba162c712818f1c7e42943c98e4710fa08c43d58df1213301e484c50ab8fae0a3c0c481aea14f38b43eb82251c8e097471f90a590ae0ca4850c795214a091a84cc2d31c2e05ec0ed85f1059a429c72847d78fae21f43c9885785a6385c42b82611ca542361698e1720c300dc6fa485782f616540c747d79c3e06241698e1702f61eac12e82611bea38fc7298037031a1e5c43688510fae38941668e4710ae426482cce511bcf16e42f8906090af0b4c70b859502f6393c37e85ef10ae42323ebc2d31c2e05ec71f8037031a1e5c43688510b2a1f5c2ff85f910d321a484647d785a6385c0bd8e2d1c7e00dc0c6879510fe1ee43eb8de720b2391c847c329048d1f5e1698e1702f638b401b818d0f2e21b43eb88510b2a020c0f081f11c9e1bf4846822d1c8e0ca4171508d9c9e3944844c5e90c15416682c8e2ca10f133c25e50758c2e1602839c17b0b16064a031c063035d21164368844a0c305fc3cf87ab034200140ed4bb7865a091a42bc1db00f2215a5d9c7af0f464152435c5f11ca121a637e8e4e8ea71d4c00546018282013c723860103411d5e3ab800a90a705f40cf81a1050a013c723822b1be118062dc8852828305f4141819f033a16e40278e51045e37c209cc083028204e483081e10c02141a3dfc86d10a10dfe1aa840d06fd1aa61a7859308ee0da2169c6a9211a38fc02182d31c6e097c71982d1214238923b0c87d0f7d1aa672a87610d51214e1168e508ecb1ab4075876510d5)) (q (ReplayFast.packedGroup 6 0x141a4fcca03140227dc264852d140e1b0c37682ff0e3a261c4468a05111e20ac80e85450a8227fc284846b0d761214267845313f127d609089f5063a281a4fac2f914062804264852d02421b0c4c38a050dda1c74446888f105640742a089ff0a1211ac35d848920d209ec1468278930f14b428786e5220d0d1609089fd06890aae442887085530aa425d82aa868b27d40908a010622261c50184c90a5a44ac502850f0a8220ac44790ed140e0c4c416888511061b9c163912913fe1a8c38082df0e8a0d1287fd0ff0db540968128152a22b1b4c88a512ba25627d417781210622261c0948a011406132416383450e82281c18586ed2186142c89489fea25727d41878120a25303f488ec4d10235445629c8741222943b637690eca22f11a4351847ca1930b8419749f593ea04844fec4d521f127d65008a0313ee132429689f5140a143c2a0882d110a220c88b90c709a244724fad079130e27dc29689f502420bf40949117094a13444ff901d1056223c3c482f5058a05548648117029a029c281812f094600f405280ad13fa116421b5117824243e607e82c5023543264fa8146a0f304ac88c4df18d860bfc82b49fb82a6214e429833293eb27dc50185090a3a148c2948a0113fe281480e86a3219120ce81d8144903b177c438473f8d863892090c73f05ce048240ac52d0992143c6f841218e7e05cc090479188d641e2090c7911402147429a90f9130e1cfc4fa84d50a9e048409181468f2343e44c385330f22281450184c90a1e1504415888f0f1220540a3853313ea048c88b481593ea1e4450290f9130e280c26485330a1e1504415888f111a43f450388370fce1dec419883510f220b44428815103a03d439f86c509e6148c29389ff13f611a43518479093e1b6c36e835b06ba0e042e782b513f2050c08b84d7011e019c1e3843f01b2090c893c317068143e639f816b224e43e4500512782561cfc0b58147140613242968791140a143c2a08833106a21e44168885102a1cfc0b589f50d8a148c29389ff13f611a435184790dba0d7415a89f901f2135c08d512388d20d7423c47c7911e1f1a87cc73f06731474095853b01f2135480d854f0672051a85fc523028d1e4639f81730e7e1e44500853509aa440a3c8c73f0f22281c3a086ef217e261c39f89f5060e0c5c7a647918a5a1cfc17785292246261c0a389f5061a048c80b87910dda43e2892c07f0049448e39f82ef0a5244860958146a23f4234437511b911e207424f50f18d9a1b442c050bf82d614e4873831909761cd2729c3011ca6437a39fc73f02ea280450184c90a5a1cfc4fa89f705721b140b4898701ea0c04875832f05be42fc502850f0a8220ac419888f106a1f1c43c82890dba094434d86a304ea27fc089907788d641da85fc73f13ee27d40b48987060214b429490bf0e7a281c878888f0f12223480b910f89ce4162878ca03099227d44fb82b90d8a21bc41586dd203a1a6c877c9ff219b11ac2688484a17f14a44fb89f514060ae439f8169130e0c0429684c901ea43ac19782df0d8a437c8778789140e223c377886f0e22416e34d86dc9ca71e241708e528e7f1cfc8668a010a6a135428e854f13ea27dc85f89870a9a281482d845f221d1cfe8668a010a6a135428e854f217e261c4fa89f70e7e43c2866c9f513ee42fc4c3830101ea14cc50182b9099243ac197911b2199447635189fea23727d44fb90bf130e280c88d911d0e7a281a88ed0ef13e9446e29482b9060214cc07a84c921d60cbc16f86c52232048c282901f0e221e2434d888f10de1b723f2c7e70fc942fe29d89f713ea03e481f80a7217e147426a854f0a9a1d2482d8a04a17f42fc50050b990660b8485c50bf94061324296853b01f2406c17c812b13ea27dc15c9119140a143c17090bea23314a417a8146a0b710fc3a1845f08c6119450389fd13f627e429886e507060f5482d8427112a2046431881082431d1c3a68a070242281288bc307202d44563778734a2271aec2908710824314cc1868120a2230b2408b510f815a27f2886c64d07120f6c21a510b85d20b241a551098a5a1b143768309220f1c7484e8540a2071d3488151058e7e440e28d854ea1db0c2c876431182560c42880c081004943fe24c83a6a1fb1b9482c50fb8a621b2c184871c82431b940909016a1f320d444b9058a1ef131c229853ea1a31f743f1888f106a1e2441990d102a543d614487c990ea1f22879c51d21c1385e4478e16a1e3281c877c6ed21be0486090905890cf219c0a950b9a1720cba876c1291c2d43ae3ee87e3111e20d43c4883302a6137c2a05035860640d482d47c18f822232874c64d0869439e29c83192035431686287888def1bdc37a8580a1cb1e4485c8330a1c711ac28f8484a1c311ac24250df81ea38ca86ecf23065a3c0a86dc3d3083112062358480a1b314a417a8710a1af20d4419470d8a521c3285fd0bf0a8143561c684bca1a720ac44787891c6543462478540a19f193c39950cd85c22812865c50f203a432641688851106431e37382e10e01191e29487128c8319043238580a18714c486150c5911e20aa70bc5311c2d0c4629d8311020a0582861c5411056223c70bc789111a385a3cfc5310f3d43060ba851d028d42fe19790bd906642e641a87e29c3f387c40a509d90564236447888ca0c3) (ReplayFast.packedGroup 6 0x204052510fa0a2423480bd10f202d1cd6369831d0e6946be3618860a257029c056912aa033133480c51ad8b02190e1f08643086946ae2f485850bb218348d4c8291085469e0a884e70dfd46962b886bea2ef04048bb5199813246628c9c12902a14166186919320b1468e8788732a3431bb42fdc6c30e3910ce2fd843307c9467e1c48436a33b133c242519b85ea1c528b6c381071245b28ccc3df0825465e3618986a32b0e0c213516da2da29ba447c04106f1041e083888ea327225c5f18156a3230bd40a5518f88ea168c2d38714a31b194421c518b8dda1c6a8c4c50b0d46407481bd03708f1461e84e8540a30b201c40c5183905a14fa419c51d1065460607f8024a2ff1b0c8bec6e50e3945ee03383a2a2f30c1c0a94723893e224c391517784aa03928bac5a706f5207640e8478a2e70f6c21a51718a3a15328b7c6ed060e0d128b6c3d5084d45ae2728426a2b3162c809513b8a161a8c29f903708f944de07f80e4a2131d8c41041418282094a87bc59d06f543ae36d84990741434682890b190561512856c3d5084942261c483c6a0c710dc537504f8082120a820c107204f016425e50198a2e152a447c101004922162979158910714b480c487f8a1e220a43ec52d21d521d629690d08837061420d4873825244ea436c4c3226d218e2649108867305cc19c48618616409a40dc45d1035217e29690f68323165c0c848598b0a4222427c17d2161212e2c790ac907b06ec82048398386413a41ac17b20c505562998154833b05f40ce45458a5a1512129c18104a506860be81a0834b05f40d241db82fe076a1b2c34f06c90d9e1a7836686d30d3c1b4418f82f6063a213c52f084d11f6234847c88f311a423c45438a5a150a38ec5310e390566299815882a314cc0a841578a66055a38fc5310e3d1c6e298871a8e4714c4391442b8a5e10aa212c52f084910a62978428831b05ec0c647f5906a1fd23ffc8350ffd1d6e436875a8f0321b43c047d190da1f423abc87f0ead1fae43f87ea8eff21fc3bf479590fe1e52414c87f109d201e43188068ef3218c3bc449f90ea127a413c87510e51fde44287f6900b2214402481f911e207a3eac88f0fa91f6e3ed8860904b1f6c42547f38fb61fca1c3c829070d1db6414876c8fa7217c3e9478390be1e0a2b2c87d0ac91d4e43e8752904721f442c456590721592410c83d0ac913a641384e8903f208c27447f7904a13a224fc81f093d1fd6410849e870f1fdc1c347678fea0e1a005c76700151d7e3af800a8eb71d6c00551698d8627e6376812913f1459e2da81a382fa068a8b2c0f502a714cc0a9453f8a5a14fa8b1c12b02d203e40b047218a621c8280fc533203d4096377902493fb05d44fe50e782d6439a3aac46b0ea9441629c9104a20714d488148578b92215a354c0390d5142de0bf90b6a07f14ec81f50318a6e40c21bbc35506ed0df61aa837c8d3311bc34c40e588e203920ccc183033106be0c281ae8aa314d42a8454f8a6a153a2a6c5350a99152e29a854a891311ac244448388d6120a1f2c35907c90de61aa837886f70d541bd44378a6e10da2a9c5350aa507860c381e0887314dc21c44358a6e10d221dc537087510f629b843c8e7714e439d47338a721cca39bc5390e6d096e0c4825a82cb14ec0b2501b8a76406a0afc53b02bd058629d816082c714ec0b147358a721cd239cc5390e710c460b58310a22b0c4c88a50b5830e42d28b0c02501ee046289bc44f226d059e29d8166a2bf181c1ad808f07e243b453650ef8a7243ba8aec38b0979456e1ae83a2a2b305442728426a2af0f541f9511fa23e1b728aac2df1bcd1c5e38b87130c27184c87847178c3e1ae438b47ed8a6e0e2425e47bf8f7e1fb2404c8351011454e3f388888a8314b42a048838992220a8a8c2bb0d8a1b72441c8830e01453e16291288f831f04199514d891e1e228a5c7dd0661452637986f10b01451e27991458a0a1c523fdc8750ff5450e30f86130b0137c62988df0a2831cf437790ce9be31bb46f8451b8a6a146c3a4854ea27f1b7c437888d911e14c4446871ca19f14e486747c390da1f0a87dc6ed21f5430e861913d891e12341a250db8c0e436a89dc4c90dda0c2c861513985761b1436f51378ba601a41ae83a8a26b1344242513390161fe223dc46908f544c60348e3093f714cc4fd47898a660ccc3ee87e1111e21d43c4887302a6127436f512f815a29ba896c5250a4229b41ae8a70a25740b45374763801620a43b144858d761212886c5990b01441e0d88efea02f14cc1869016a1df10fc225845114de443453650e98d821b1425e80fd14bd206e1c490e88fcf20d440d477b8fce1dea405c88f1015409629c9024a1db118420a460188d6180282bc5d3099601a41c18449074d409639e864f0e6d121623585210909281622e902a94071894292871494031ad42c048678a66219a3d5c2c50f55220e36e82ab8556220a4ffce370fbd27e618583458a624092090c12102ea0d124fbc81d0db927d62989056824304840b98344890f1d2c09fc24d068504865018a01099214b41a289f7024204fc17a8a050a1e150441688851106431c34d86a321dd04865018a0113ee04844fa89f921da281417086e7102a1a6c351848713fd43b609086d30a721bbc39e8734890f11ac16284d104f641a42434a0787a6))) (q (q (ReplayFast.packedGroup 6 0x120c5398a770a1e44bc47388e90c020dcc5368085022e046c033806d07720ebc25a80f92076474c4ce8451217e051437182df0e0241243bd888a810b0d84268860114da148c2418373225e29cc47388e923be01b41dc83af021a40ec2288145014a021403f815f086e267453780ad1d11477e1b0852309a2438489788e711d2046407d903b238144be1b09135225d477641386dca25f44bc53b51dba3a2052a8dfc4b7079d44be539850f06c21344090852321c21a6c8978a6b098e114c42f882f104e1fec8778a74a25f0d8429184d121c21a6c0b4899d09060484539850f11ce23a4300837314da11442a1882b105a20bc41b880b1c6e209c3bd912f14ea13248a88a5f01fa0b1408e806700da0ee481d9049237d475e1c484348a3f147c87184830d360d6c87551cd89c60fe28ddc6592061469e86b85428c27187c3095199808a0de28c9c4bb023546462818416a2ab169c1be50ff815a0552874c37d0b46105a1b7c0af016a00921b0c36f14d629cc538850b09820d8487f8a6d089a0d7429f882f104e1fec53a9155022e019c87483a8a2db14a48af50ff86de29ac539845321fe1494312836106de29ac5398a710a16130429f882d105e177c41387fb22da11e41ad902914de0e0c53a86e1022e019c87483a6a2db43fc292862506c21a6c8afd11905ea45128aac2c50242297c89cc5d3227144b6053912b88b20f6c8c648858a4e1f3e81d814686c30dbc5358a7314e2407441787fb08a643fc53a912b06b60d841ae912d14da18948148a6f20ae0e0c8aa816914e6142c80e882d0bbe130423e882b10164144234852d133a02b4442849d0f9d4556539850b0d364552895ca7114e61304285836f14d640744159051105a177c41787fb08a643fc53a880508f21a6c8b683a90742126c8af8a6d02d22674294912b0c0e0fec1f980bf23b1457e5398a710a16457a8b6c36f14d643a453a515f8c4a14948aac169225729cc4ce82f50e2a1bbc8ee502988b240a287fca7314e213041b78a6b203a20bc41387fb08a629dc53a86a321de04823e7c82f104e20ac36e911b01ea03c415f80e70efe1f3a877c0690ba643fa370c2b50dc243a62e98120a0c7019c15a81169d43129425c811c9d3316ac23a436f94e629c41b7806f00da3a647509062a0ff14a43128461013241fa831c8e711d24792750c8e711d201bc036903b00ce142c2608169133a3a8453684510a7e20ac41b905110161dec897916d0a524644824c08f014a034c042807f20c53a864ce846122563a8422591cc9d4314a428584c10a7e20dc3bd80d3011e464274cca7714e60dbc09084d714e2142c2608e9914da11447508a750d4614fc417882722a243e452f4ea186de29c474c8a6d08a229dc037806709ae142c2608169021e14fc4ce882b105a20dc828880b1c6e1dec8978a750d4646241ad8ea1078e117453783d5015a109c069849b22be469a750ca7714e229d435185e303324554138904904f53a6653b88e711d201bc036903b09ae149c74c8145028e026401280f701ca097408d4e9988c2149c036806f09ae142c26088e711d23a642e783bf076629d48cc86a3004a1504238882f104e1b6c36190e90a7229e274cc169133a44ac08784610a4e0484036806709ae142c2608a75231215041ad883723320f1c3bd838914de02f42258e991d42074c06b4a07902220c240ec49b084d0dbe538881d140e0dbc53684d7023203e4877899c86df239c474846109ae046425c80fb07920dbc8f24a07903a29c40b4899d140e29b4877c4510982142c29f882b10164144877916d88ba29bc1ea80ad2326109a877c4510982142c29f882b101644bc828882d09ae239c47483c9079e0d6c2ce85e1229246ec8ef8503014e418e0569062940f20745388169133a44ac2858a75140e43bc8ee4a0788c2189429484d70a16130447388e90a7e20ac416880b0bbe281c1e483cf06b60db42f0847922921a6c8cd4a078a52135c47388e9097212dc1c084ab09620e241c58a6f084e0f4c208836d04264524503481d94e229dc8b684d7103a10fc8eb8a74903b142c2608a750d46135c08b8119056a12bc25a84b921d20f2436e835b103945b626b850b098205a44ce91db14da114429f882b105e202c4138a750d4646241ad912f07920f3422e85cf14de1b6c05683d50932109a897c389225e45b28edc4d7098211848ed844b14de0e241e4835b231229d28edc169133a44ac23084d70a16130429f882b105e4144405882714ea1a8c8c4835b07920e248ed8a6ea3cb40ec88c51e3860e04a48b2516181f645828f0c4af2079477e8dd812302a203bc07a903d058a297a8c9c49b232547764398a78940f0f2c1e7836f070212ac1c6903b140e109a8edc4b9070240f444282b5236d47662728150a3af1a8c28584c10a7e20bc4138119022e12bc25a84b9056a43a436e51d59082208c31c47358dde1cf439a4161863e05828e9c46b0a0e120c0a2804507fe46c28e8c04506f5473e0478144a39b29bc1c483db0ca210d28e5c07f0149467e22e919ea393119428e84d30a99471e09591c5820a0c6c0b051c38ff60e8a8e0c26b028d46fe8aa814aa2df04a48b751bd90221e3a86ac05b21a946ee2ef88050a5211e434d82f50e2a052c8dcc607011e0fea8dbc49d0db946d636782570d3146ce273871ca363) (ReplayFast.packedGroup 6 0x122c21346c98d9214d444e9033180221843618a54980304a4185815520a220ac29b8861091a30042a28451014628da819c1290a6e14e429a84b509462964525844b1a322864819882b106e41443bd815501a60bf40338a2905860472819c5390a6a296481985449a3314e429a8a5902520c1c68c90338992296a68cc5390a6a296429b90d11495344626091ec980312342258544913b1b2429d8535132614dc4c7844b0a722664376889d1316028c17f898d0a1a0f542a1882b1016423421384990e3922760b98bcc8d932f34064817317aa14dc29d80a30d92262c0568a1e8d9305fc29b85390a6a14ec6008999113a264c4c7898d0dda0bfc28683d50a8620ac416908d100a1c7438f903307f21b1c36485f1216e163c84b4c018a6e14e429a80ad02520bf45258a45146e1bb428690c297ab2f345ea81fd19fa080429b8535096a14ec2518173012e028c9438d0908ce344467c811d065a01b44c58a1f017a02b46004d1199fa344427b85390a7613ac13682c51a321c5419186fd1a020ca4513528b818a3002944c8250f514a1e29b853b019203446008ba1250b015405e4bd5991233cc0fa8bd49913078c0f58bd6990713e427582f1028d2f365e681eb040207f40fa8c63190631cc633928518de0cb42f782470f7220a41688c6b04ce32242c690a4a50b31cc631825f05a231aa941c03303194a0685581daa4fb49f46b68d230392327293fc4d50a9d49f693e8d31039a325a93ec1c503a632c2713c1c9039e389a93dc02d202549e62c8927324ef419c30652758b5e162c92492738066404a938c3b90eb149be2aa855d0c1949b603b81daa4d705cc0a150d1815a112c8688154a4d313540bc811a8c9319241c78434a4cf0efc2ce804106f949960ba91c8a4bf11145365183898e1512387c5850e1d225629380a30295109644a88971022435c212848b0a7d1496020859d077e0dea290c5210a4a11d270ec5a30b4e0b52708c44d2305191e32381c9037a075470846478c8e073c0db8e1c8c8f497c70943438c8e1d0417783430e821bbc33087368c8f1d0417786ef0c8d498e01f92618b4a06621a1c2c90685440e0bc910290d721ac36f525f83863daa92ec4c90a81496e26d853ea4b31cdc39c86d10ded495e286853e816302dc05880249d230314748525588ce494e34584310d0548660238482a3fb03d436284c9061a48648fe8540a4a310fc2a244e18f1e20443c68533015a0e0c24f84e1084d186e30d8712a49f031474f524d87c60092300c4cf0c0117de2fb83e4a497133c1e7414d81ca0092099c0450905040e07f816502c6040c0994143828613cc0a652498bb2491e412879ca48b04ac2938146a3070d742859033100a460a921c6ed240d490677e8f0105a23baa91fc78b23c547a68f49164a47b1d2c830523b813a009289bc8e706c904c6098913681ff03fc80d52398c4e1c4a8c0c103230127de35189f68aa314642a8523786ba27de4fb8478a46b04b41f28506a46741943b852318d8a1b0c574522f8c4e083a916c627040d1c8e1c18722a45713742a052298e42427429f52278a2211f2912c5c30b8212f2911c437046e10d2910c17f0321487e31286270149481e903853e88f70d7423d511f8dca447c38e521d8dba21ae435853ea4371b0c3628ae294df0d74537521989be13741a2455188c6154290bc35d1e8148562f4909ea1eb43d444952139cb237ac0658e80a4230c0407a887d065d483e1b98754a41b1ae416a520b8ed21832904c86503b5481e446882aa40b14943128410a4071a8c36e462186da1884208400b8fe6002a900c0bb087915962b287e8890f0c3c24351ffa03a47f6887882aa3f719448fcc459087147de1ac8506a3eb16a435f51f38c9e1ce28f8c06901ad47be2879184a3db142c29f51eb8c9a10d28f4d0c52039479616f8700a3b3069c01251d38b7e166c2c051bb8dee1cca439c50b10e5405e4499016a32b142c8c2c12906161bb486151798b4244162f98580a09320843f883649f8720ac82891e29d6703d480e882b20a204a48bc4a79801e29e2727c389237529e6293809920f529d605691d9085129b605680d294d702b454b4a5fa0de0d924cec1c71f5d23a620788e78fe61e7232acfc308ee3aca329c6550ca61602419c5a306f502168f2899d010a412447388e90a2e135424190e10b4e20cc1bd904f14da045a419c51709aa4384241879706e60ee44198117014a04bc8e0483389aa053441980fb04d6046a4ced049010a13547278a6b2092021426a910514f229d4361911913fa04ac52f899d22df03d48b74a6b94d6267407c91e52092021426a851d025640fc08c8145007a472a53bc0ad232929ae5358a7694e3003405e4a6f8a2240cc8c2847894d729c453584c514e929ae824808509aa14742a68a6b08be29ba535d049010a135428e854d23a60e0c2328a6aa3cf1b9c40f51d3810a27f452f853308d2474c3a18a78a3cb412404284d523bf1464231854ca3a703d487e86cb093e224a897c05500e141260ba8084903b20740a843618b4e0dda042c361226a0212370d0d70a810216897836109a2148c04286e1022e046c8278a7381f601c2370ca73010a29ac26383610a461344870869b14ee143c229853f105e209c3708a7494db148c8708483008a09ac0a6408586c2148c26890e10d36)) (q (ReplayFast.packedGroup 6 0xcb45a54b9599a208946be47bb8f76429c2c14b4b8a7214ec401822506460b14666480398ee2ebc0878d608f7718d412185390a76066c2dc8785048209f42dbc323064a091a2c1c18d031e00dc2c88c5087f30fe460680c91b090fe619683f901922fd40878c0887f331f40878d6884070ca41958d5c80fb155c03e8247018a034460b8d85065208ac6cf407d810607c42ab807d072a3134016818d0f3a1da43c9909b0a6e14ec12380c507f216442f4860b0df6160c60680bd044e01241014583864a14e429a83290ea2309c1158dae87f3371c33d8dd680fb028c29b853508cd009e0f786c91796090c27a8207004e1e4c3cd909b10ca208c3f8858300fa0fe429b853b0b6e03140688c1700fe02f4024805d10523372295c5f103b50fe603384b109460f2433883cc80fb1eec01d85970c0e0fe41ca8c4d00f90fe629583650a5614dc29a85b707f211242298629169516de29b85350812119a1fcc5370a760fe2295c5370a6a14ec1f3846707f214dc29a8451088a113c59643f99a122ee42f890b703b6305c039928480fb1eec1ca836706ca11a428883e7180217c485b81db00fa01ec2958b9507f2200c405881f0dda18f431c85b7084d30065d08d0d078634245cac45118011eee60a85f11a09160e0138045081a168c1bf837b072a160c62687ba804f0634013818e8f77168c022840d06f62e542f887930f3221943c181db000630cc3dd4583872a31345ca85f1005a160c855818c972b34346228b94989b162c2d79249031d160e1ca802d031a1e643ce8783104a160c2c58c498b5e17622c1c5831a1a31161db80d11a11160e239858301a231341db8c48982b34146c090b703b60b3460a80051b3a20a41188cd898670114206837f06f611cc2c18b9597420efc6864583a152076a013c58b0b2e160c013802d006e3114206837b0f772e541df8c4c8aaf1eec3db906510ca06340c78003006e155c2c88c5103e2076c6194bcb8d92090c0f784f5245e32243dd906517960632644c5390a6a091c5f883250ea12f2e01b8bca8d93092c3644c839906087c10c8bfc990730445e6c21b19a91b2636481ef1a52320c6798bcd0f26426c4328c891a6e08cc11b8cc70f5a300a644c5f1216e076c6018005046220a46634c838d9234a45eb81ef03e234d42c8818f0f26426c1158225045a300c6638d37179f013c414498980ae0092364c1ef179e26240f286c90f26426c6418211042a2f445e48bef809e06724c4cbcf03de2f5c0f88d350b22063c3c9909b1312331c5f78c838a7214ec184830713312fbe3c2819d0b72013c69b822f180526260f88d350b22063c3c9879d0ed2208c04181870452089c69b8c0317de262469385370a720b2c690825519060c2c0568a4a990714ec44f923a931317a429d81af0b5a18e4184830b13112fbe69a85e91a4e00640d382cb1a42096c34990a51a752f3e1258d27059a33ca5e6c18d006e30da364c18d031e00dc2c88c5103f62f2a101c82919a107e602781a083df13d45e781ef040607e45e68cb883f3324c3648ca517de325c0fc82cd19412fbe31a85370a76090c11f823b17cf01fc02e80bc8d93324c36482f117ce081a364c2190d9216e46474be78cde3302414c5b90341080e27a81ef19262f3c5f38cb504062fbc62d8ca110520cec6604bf982e6320a5f7c4f5196a14e429a8cc10c4e1d425f5c07f01792f9e658860717ce0bc46504be799260b7c103882904421b242d78cb890530b3465246c98432088410f8c8f19722fe482a9081216d07be27a8bcf0a7214ec0f781f103ca328465a8c9703be1b24414832506520cb46528c9d14030b14191482983e232d4658858503ca325c29b8535048e1eec3dc88450f4620a45008cb90d0a17a42d7860d0bb20f9c5edc39508cd2806117822917f2323c4c7c04f0b6a0682364c1870d92323c1148225044e171465c8ca517f217a4194824719821edc411898f0c76107c33d8cac931f091c3dc88290aaa49bc84f83e70dfa32f42cd867b195a0fac6548355008a280423a46c9931e1b245fc4bcd8cc633024c7c0830a6e14ec115822f194a32e419485b9048e1eec3d181a1009202f2364c0c9195a19ec66044f5896614e425a853b0d9207a40f681eb19122f8427a8999131e2fb4116822917ca0c1c1948a1914520b0c158498f8a7214dc525853b13322fac2f4898f17a2089c8f6498f8a7214ec4cc85b90c7221743d18d190f0913d636481eb191207b45f5928703d22f845e6819703be4a345f884f50cf619a45ed44f58a6e14ec4c784f509d62f9a5edcbed251a060c5f48585212e2f9417f82cb242a2f6c37e826717dd425e29d889f09ee12c42598539044a0cec2e683230b02425c35991b4a51b12c425984b509460c2c1e8822b044a08b45e48bd117da013c2dc81a10bd21ea43ed80ad0c754a1e29b84b1096614e429a84b50a76128c52c8a4513260c2c1e8822b23db02b45e44be797ce105c221898ca12f14e429a875117e1300629b8535148a111451d46c985e21b245eac4f909d6052a524c07f25091b2610081f50d9234d40fe8d2717aa14dc27b853b09d6300484b82670e2a34ec37e8997015a292284bcd2720670b446904c0183ea1b240fe8d2717aa14dc25a853b0946300c03f80bd00aa300244ec5430a8a136c44e4c0185a2348412f811c913b) (q (ReplayFast.packedGroup 6 0xbd46194c1b8a7214d43a84c0984d20ab2013c24b004d30062ca8c1a97fb375c68e8c271bb633046628c5697f335e41938d9a9697077c0ee8d9f169606ba5decbf9177a071c6584bf9839230825d4c1dd00492e962e381ae804f2fe40134b9997522e6464b81cb17492e660e881c517312ea66918c9d038e2ea25fac3c300e12fbe6bc81d31b9d2fb62ab823e978736ac37e8da4804f0bc40138d0517862fb45fa8d2917fa2fbc6008267044a30ba5f7d27d196a08945f7820697eb30240138d0517da2fd45e18c01044a0a74617c2f118e631ac1688c62981334145e18c7697eb14e429d832317ea36fa600cbc317da30040134c038a6a14e46194bed9786341429c853b058a0c8c63b4bc39a0a14e429d8bc317da28046944bfd9a2a35d25f6cbc31a0a009c27b84b30a7214ec5fe8185058a043c1918bed175e17140e381af194a006c02e819704be09b434c858103be191411f4bfd9786341429c853b1402009c66a81bb021e2eba5e1c027178609140138d0505e2331c5fa8bc317fa2e543318cf91806349c6868d2898070bc401384f909d632d461e823c97fb12d4251811c9787009c68282f1198e2fd425a84a31786047429d8537137a14d44e088ab11520bc427c84eb094645dc5ea803d112a112c5fe8525137601b4241846719ce36ca5fac5390a760c8c5fa8d289787009c1788d05198e14e429d8c0317860c8c5facd61037207446454bc3804e12cc25a8c09031209545fa8d61056207140e881a7194a2ebc0ca8bc304ce2ff4933891d1b56310c23b8d9c981312d425982af034e061417884f90a7214d427584a304e245dc0ca8bfd126224948c283550a16120c48e4bfd85e2009404b8bd497eb0bc401384b509460a746568bc304ce2fd408e8c2f24ce336423b8c0917fa33e62ab8bd499b335940dc8cd8981314dc0568b0497fb2ff40dc8c089807009c1788d05198e14dc29c84b50a76128c6938d29064633e414e8cb51786099c69d811d186e499c6968477160a2f542ab80ad180533e629d85391a520c8c25984b51a1a0aba663c5390a7633e46938d291a4634c419181c1198e3436112829d206633ca67cc5390a7636fc1918dcb044a0a7467c81d31b1235341688d0c99f3357467c82d11a85372e6e58ccd037a35b26e5c1b903a633826dfcd6103a63682600cc0118cd367e2b981ab0049364664b8ba5039e34c26c0c5c5035d35d629a85390ea234fa6b4c05700aa08f25cacb951b3534165d082f11a0a0b141014d0597420be417884f9096612d42758d05058a0ac41568185034e09540a5809d1aa7025c0124d3583ba476268cc1df040d345627b84eb1a13189c38a4d058a7214ec498830b1155339e4df835d13712e8629c853b1742339c1848ceb860e271a673cba10a7214ec4d6830b1575337625984b5056609741584cc5a16e1ebc8328834997b42dc65cd0ab081d32d66568d23192e06cc6634cad995a323c0e28ccc995b06e40d88c9c9953163c8454c938eba094a645ccd5175e32262e28c7d80ae06ba628c5ef03b5311634680e10282103a61ec1eb029530be61e81b9185d30ce3a88c8a984307545cc4c1b8066103a60bd05d216d30562f892089803317c0dc8c6e97eb35d40dc8cea97df19bc69f4bed975e07546d04b9d973a331c5d281b5192d2e765ce81b103762e625cecb9d038e323a5f4c5e90c192f9e20f902097a32f445f38c8f039233825f3c1bd036232c25e8cc971a6206dc6634bcb94a62f26365916e978713ac251826721c12ee68538bce8407080c69383271a45009e1788027011e2f525d0c2ff0a7214ec17d82fd136d2e566bc832d1a7d2e4629c853b06452d2e00d858094931d446d747bb8a7214ec3dd880393160c2c51447bb8a7214ec364c2fd05fe26622c1c4b30a7212d429d832304620aba27ac04d10510fe61918219055d07be1418784804f0bc4013407d80f2076a013c4f503de1b24013807d005a06343c9909b0f2a1ee42c183f88b6f0e7c2ec4583818a03442c1822f045636448478da88b07308460b8669184d0fe6121817b040e08141fc85830b6e196c3dd80c5183620e45fe47bb81a208dc32f82471b3e0ca46c245b78a7214ec6c88ce7009a067413e82cd0b6e36a22c1c5370a762f9c2c180c51841160e32f80c501a2305a1fccd150cb6343441c8cc5046a4a2a03ec0270d92090c0f784f500fa081c10283f91a2a36445e1855718421eb4673803d0a7214ec2c18dcb0b16063c3ca87b905a20b346a98da9053a16da2c1c05700e20f0c0648dbe8aaf14dc29d8a4887f314dc29d865b07f234345de85571492306a2abc65b1b121eb46708233059a36821fcc58b031e1e543dc83f917422eb42ab8b910f5a2e741668233175d155e1238329046e2eba1fcc5370a76197c524858b031e1e543dc83f9048d01f601381ef00fa07c45f6865b17d2162c0c787932136155c1148bd08aaf16d40d0804f045e2f2203ec0270d9207bc2c187950f72091c03e83250a7214ec2ab8583065a1e4c5a58803213608ac191822d184209f45f745579b2208b46be407d8652080c5dc8bac804f1b240f785370a762f2c2ab8027010601f412387bb017a08ac02a8baf06522eb23ddc1ef0d922f2c2ab802703e201f412387bb17ea2e5419482031773043c6394b95848e0c945dc8b9497eb0c945d683291773) (ReplayFast.packedGroup 6 0x4826dfc3d5015a05448de84269b6704a417e89fa911b13748e647c18d860c1419989fb0fba139c446477785fe1f0465840d581aa1ddc6d5d051211a055427385fa9b533c8c79082cd1ddd29ae53589aa9b4b1b143618aba9b4302746cfc2f1028536766ce8fa11f9a0b447f14d9d9b3a3e741658f9a9b3b0b5c1668fc89b2302b44df4d7d86ae11b425e4d79803a11c491a4d75843a086439d4d6d980613448ba90769acb12a48b04d6181ee03926aec4a1095e046a6acc4a72325353666081ae9a8703ec0324d3f89e214140a24d3b825e0f8c0464d37831206141574d319fc23ad423b8fde936f0bf44db4d2d879e0f242ce847499cf148c2688ce69a53015401e80709a47300c29184d120ee169c1bd904f0266045c13581429a4309145094d1d825a062412d857b2075345623485110fed343632891d69a0b42346584d018252479a67cc27b04e21a4c12d48a7816640c2452c8a5114e0092679c8bd117e0092677c0fb00da0462673cc0320ee169c0a2813306f5338617a916d2372050a66cc2ff05c2336266ec6c3060a389266cc6c30a221a8c71249f78a2a0d744fb4cc78a3a331a66ac5150d460d74863915308f133361788fce998f133487049b785f60bfc4db4c4d83923132662c0f520b133060c28d9e903707347134767898246221a8c3510ecd0e1e1a8838682c304140b041918a72206a0bdc17b0321212e01a884a978713345e14bbd82ea2ef265ac4d5220532c637682ff0bf532b63728305218532968728154993b10ec21c839124991cde0958169028d1b4636886cd0dee190439b4c9788d6421a219d0510a661b9c7198129092a207a044c507011210ca647c1691be9322e13d82710d261afa5f7c35517dd320e86e832706523bfa62bc3170685310e1648340987b224471b86fe9807148c6014349862e0d2261bc355180530ce37c850697e314a435d915e907b141438946478c8e2fc441e8f6f038e3882617c30b184f1c7424e8152984314e4236835717af1b4c5eb4c1b861643fa608c35506b24812214c4db0851300e268848297fb1bbc29c835908da14a4095850697f3201c4184bf18c8e38bc7bc81b51f192fbe291848297af03f425e4bd5922a0d7448e4bcd87c610da5e3c45d21112f0e28b8482977b147493f4baf899244ea5cad09d21f5280686281549073132486847bb802e02921bfc0450b460dfa325c64b0c8a1602043c087004e0212251c6050b0112060be883884072ef46c84087864a14e429d820306460b14013808702410fe62869184810f14ec29c832504060c8c3dd8087004e0fe45ca8481053a128c2c18270894749f402181990b4a16a461744818f762e5429d8539064a080c1918087004e12cc25a82af196a010c0cc82670b4a30ba1fcc32504061eec0438027096a128c1fc8219023a00f4500867324c21202500c325004e28045d78be5186d2ebe6bc8cef0382373a500c67d185e099c240c481140232c40d98ce0940307040e68c8e890333346b681b71939080e3dd8027178e28042408bef04062fe40438325004e12d42518d61023a19f433b803d185e36840e68c330b520662240ca01178e1eec0438c2118ee043c5d78c43090232940e381cf1a52368433e8dae8903009c27b84eb0946010c834826d033212046ce8dab0b4a11dc38a8bc315392926021926094031eec0138bef1af9080e1018bcc8f77021c09d82f5064a300a2c1c59f0963010c0cc43d1a1564a0a043cc2114021eec25884b3096a128c0438583043e08541118c831ac20f446218d011b5216e401880770be2076c3d787a30f02039c0038829056e06922c1cbd50f760c942c1408797aa308450087bb064a021c2c1cbfd184d021e0438d2917ae0bd41158cf300ee160a043c3250a6e14e429a853b1822015405e82f500e6021c5248583864a08dc118858304c632d460d8d1d19822fc46ed8033031a17c49404c11864a304401385390a760c8c2c1829d04c632d40904c11896212cc25a84a307a2032c5d74bcd9afa34a41968d6094031eec5008bcd182230860138bef8a7214ec6104bcd97de280401385390a762f34610c2ff05fa26aa5e6cc77194a043c5d78121038e06d45e68d2897df13e42758bdd84d2052a500c32514012f1e0138120940314e429d8a008f770c9429c85350f762f743a84b99839204823ddcbf10f763084192810f178e00a45cc8bd504d209741358cc118ae35646ee868d01c216545c8827d0526094c6778761036a1e4c8094b9997aa09a46608bf1006636bc5ea825d04d6315c6ac8ddd01c21a342ca840f0f261d8417d82528f77009c61e812117aa1eec1928b9917de086461bcd79198206cc6774bef84c60fe25cccbef0f76322c65a8b99191208cc112829d048a2f5c6908c371a6e33cc01880e1216e039c3c087ae9917009c25a84a317ca04725f7cbef1a7d30f661e8bd498c7132c7084be58b3e2f8601f819897bb0bd45ea43f9896614e425a853b07f11eee19287bb17ca2f741938bf117c22ff617a8c1a8f771eec5fe8daf1a7e0cac6bc4bfd8f762ff41018c3d85ea0c9460d4bfd8f76030469447bb864a2f5417a8c1b014e36bc19284b3096a2e8466e82ad0422087413187bb198235e40e68dcf0ce62ff25fccbf91b5d30ce6528327193930be27b84eb0e2a306a610c32509f214e429a84eb0292))))) (q (q (q (ReplayFast.packedGroup 6 0x20142ef849f07ea11ec07880f3012602443af504585ea1c4a22dc6c3211a36ac22d872090a704a417e885302a927fe07a8db290131b0c65889f91126123c8ee477d88f220642ef87fd10e243aa301d0450db90d7e26280d4824f0b8417e90c713fe0cba092c60307c9035635185150a661b0c18286e506be33743ff88911126177c75a8827222e11e409281270dba00e407383f107d60cb43be80d501561d4a1a9c51506a6431a3ffc30522fd1d6e3fd83a087b302b41ea85150a6604a417e86e702aa12443c584950fed0d4e1a982e105fa04a4227851511022224445905108661ffc3f28e3302aa0fa4198849b07af03141d1435f860a30f21a9c6e705c20bf4094844f0a2a1c0c4408889111641443ea843310121f940a98155242a0b6c1a983d707b20cc407880f30182076c1fb87af06be1d6a959c445084d29de22783d514ed4ac60cb82069c970d5c72550f3899a04cc87949178dde245c48c8716a55f091452e52ad8da60c7439d51f38da60c748f952ab812e041a453c389114d4aa6328868488b7029c31a845aa54f43bc51444918a6612426dfcaf7233e2c32248c3d5015a11146df815109221fdc3c547398da60c7439c475f8ebe4a963c180e6a5471b1415c86dca5430ae4729529f857203d443352998cba08f291cc30506022b8a38bc2f50a521c5a902c24514b144ee27887f4991709ec2d08c8aa24f1a8c38050f592f245fc58d50978dde1c5e39e871722813f86281814a9c4b1ae435986408d7b1af483b462d8c5a1c52386c6ef22821cf4309870c9afb1bbc39e92389867204440c497985fa0c2c58d497785fa2c3a3fac505029500760b9801d196a147426a854d13fa0b9c164903102364304935803d01f601c468e83b904ea09c460181830b5240ec2bd86be8d4b067c0d745d189fe12f2211c5730af61b5c6be43878af615dc1ac8c32803b0f9c00e82c90e960bbc0b9834b0a5249ac08b81471aba00f427c8505236207ec389424f8e12083a028c1f50b050076173801d02e60b24902401d85ce38940b982c9206249ac7f082e7059238941278b7d098a11a44bb89790a662e2c361801d04ea094452b909705f243d4352869f061e2b8407a82bb05121f2c3e387c917c61fd443788930dbe17ec39085d30ba2139c375882102b201442118386a1eb0be40b990f4a12f05cc1649096886f10f43348436803b093c5c582e71c4a2df40b983e70d36295c00e82f921eb468428884c51122224c2ef882708f245441ae8ae120662cfa00ec2c902e600741a0508789c60fd2127c2c9049d3f867f09127007a421c87a81f50962066489d8274a10f00f400c80f7210e046a87acc8b227609c2127c74505ce05cc712824f04ea094484b82f925321a8c18790f4a53305cc173824f04ea425c17c82511c4a0c3c87a84c5253143d690d8b7f149a2b5c8bf82bb01ea43d2847c0fd0561093e1738e2502e60f9c34d801d0682423c262824f25334a6c94c529d81ee009294dc53302521b9c75a529985f221c4448917f15c6454452c508f82e60d0417c869b16fe45fc0948893112e209c5f1824f15ae03d40ac80a7015a2d9c328908f140a47b2847d1511499093e0b9908e803b40c4935803d02e6093c25880a5191609c400b801d0ad601c4819825a9c4b05cc2918c3709a20f9c71283e7253138969078cef05ce42fc164914f1c4a3e6a94cc1731a453a660238e9889d3127c274513f8ba61b0c376830b227d4a5e1c8802499c31a6c6705295825a096a90ac17f03020b722b4c5690ad61be28edc0450295122629184890f2248548ed52938a4612243c88143242a4742948c5670dad4a3e05c8064a1e71334879917517854a361dc904f06f50fee0c1818704090fde1fb84db07f545be3a0916ea517129c25482aea1ef0edc87b42b3834e0aca88bc4c5222d4a1e01d859706ce1fc43cd90129d23383c7488f0ea5031d3c93fc24f069549f6124908ea4c31a4437c5257815a109a61ec6e5187912c62d481f50961493614e825aa49343743698107004a069c158523b83ca473291ac5a70543011423a429f85420a7c25e4e278a4609b47134c3d987a45fa90ac5a10b461222904c24906814816126834a9a0314cc68051ed898a132c59a43498e8a0d228ecc44324ad473604180a4a373197411d4e278f22389a8c9c5a10d7d405e3c69016a3130e4421e516f8dde1c4a8b0c5230a0d457e328843a914f229c21d914d8172009289dc56b04b544462918488a2071a0c328846686a311a49138479223603841b180530b7a039c3bf8350a1ff1d147b446d18da247ca86ec12d22ed429634d8fa0a13f0c2c8d05097849a0d02847c30f068134d61208d35047d416e15a905a868f0be412683469a1b1174686508b82d203e481f82e7059240c49358c8f2113015401e908789ae01c282ec2e7028d41663768451240d354e6a98084a08f029c21e503785e20212819c4d721f140c60b991109fc31b4c18980fd058e05cc935811702363f7e26b803d1f9f0ac47e6c05700e13ad671b85df0a2a131435184791d6a34527d0c44d06ba40dc29f4f9b89a2348c85f8cef20753ad61f486fe9c4f1d642444e259a3a38860c182709c23134483b4df59ada413c08c47cf9b420bc43e74ddda332050a6edc6d90665375e18287c1091e411a6e7c12905fa45346d94dcb848a) (ReplayFast.packedGroup 6 0x2afc483890906be02441ae8819102e221c1f192b68c071d6c1f380fd0c060ad4961835f01220af439a92b88c0703f43ad83e7100e180c3be8a4c8eb71d6c04882bd1012247a40cc4c50a2211e23adc80906be02443ad881914261a6c708893b12da25ac729870d16f924ee34d86a314ae2366377873d21b12066048839510120bf43ad8a1306a20d7c3e391351ca6295a3e3c96d12d6394c1f18b7c86a303d43628533098a144436e886f10e241443e385df06a2055a3adc80906be024412282fd06661f74828875b0d36384440c91e315ad206634d82fd06661f7482886a323c62424483870d15c120261af809110120af436980fd09ae2064429c64f2559206627e86ef0fda295c1ec8a4490130d7c404869b1c22214c526869b0d4603f436982c51a6e135c610881914ad214e404869b1c220d7c048824511b2214c05380ad16ce193c50248d9812220241af86a3048a135c07e82fd10a602b432782c50da60c749568d5f0dde1fb45b848198a521bbc17a92ad102746d413d87150b4a1902404c35f0c06201c8238a4c900f02443adc24508f711ec2478db28c070d7c04885110c060b1417e8127063a295c39e8fd48c070244262824508f70bf4301435f812211ec1af8ae3057223621afc35f07ce03f43ad877d858a4b0a3adc35f08f62d04265844f01220f9c5bf92150a220d7466a875b0d361a7c16282f504f61d64727897b12fe34c47eb867b0cea19a47ec8fdb0e1e3f723adc77d0ba6296223dc35f0122204c403869b1c2247b4404844f08f60ae436c875b15ad20265e48abe900f204c361801d12f20d7c04883e7100e202415a92c301de27e2403d1ed179224ec4038ad690270d7c04883e701fa11ec15a82bd2586293440c844f08f60f9c1af80fd056a4b0c40986d923da02443adc35d0d8632c44fc889309361d6a40cc35f08f6024415e8a2e9027024423d82bd003a25e41af91ed12762934403c44f0d8614441ae8479102620644039051211a36ac3fe80bf0e3a0e8c273849b02a524ee8f686c3127624fc59a8cb110c227e42888891015602a407885df08f2489c1b1875e88f70d7c04888090d3638445b9913f0122113c1af869b1c2247b423d4b73979a28ba404c8090121201e4098819211a201c843871c92fb300c6b6852323b5194e7388e31017e3a5a1afc09106be248c3298ae311b303d49028db28ca702443bb8bc91a410d7e26b86530d3641dc04880fd06be26044be8b7f0d462e2c86e82c505ea14a481e827b14b201bc0368245057a009483d88531b9e025c05685cf20d22f1c5b9435f81fa135c329869b20ee024466282b5057a0d7c29488d8998b03f426b86530d3641dc04890dd058a40f4037806d198a2f341af4cc58a520bd413a8189179a236c46a4bcd848a1dda329c091198a248c3298809098a2b8c7298bcd171533160488cc519ba2e2c28a81271c9f0af452c4cdd998a024440482bd14ae0b8428a8cdc998b00744bc8091198a2f342628a59048a0af4301cdb3093a180a662c52901fa024440482b5057a236617a90dd207a236c46b806f00da235683d8025012e04821afc091149a235446c835f14ad30f636a915c979b44d45bf46538ca6248e15e891f8572284a329d23924361b743018827048a348480b8a58812707ac8e6409181260244294801d05ea247c58d8bc90ca62ad248fc01d0122249449083e286a30a2c14480ad06a1194e492892101fa4374162903d00de01b46a9907a8127024400e892512420f8c04944918c4e02121f1c6ef0e2d024e00e8af1012244d45878b1b12f21bb42fd88930ff621b45114091803a2c640488093156a248c1f18b0f253648fa1f1c4d720ee1ad435e920f08d614e407a8515124a248409486e723c612443c78b0710220e24329819108ba0f841f1843b21e2435494e891e9247007458c8bcd003a2c640498ab516360c3437287510122135c28a8925124241dc35e869b0d6a30f43038085198a02b4125864b160e117434340938122135c00e8b190a2a249449080fd21ba0b1481e806f00da40ec01289230da61b9c8238b0f25361e2c4068e4f093640dc0428097029613b43f680929c9f04a42488151160e029c7275047a57e300a491c091003a2c641f38b1b0d86248c5e6cb0f21ea4a6c448492381fa0b1481e806f21ba2494490806d004a135c60185230d7a4a341d78861014e02b45e68b06923f11ac64b87ed0702024e0498b068123007458c85151246247c29983e715e2132c9628ab50d8a03d48ee8b0f08d20d74351809108f22c1c409908d223643f41c08b1b0c9a414407a8129060e34040ac83d3208d477655a86c515e2132c60184d120ee35b43ac869b0d6a00448f191e50f1a0ad48ee51e58dce478c12d878b04e238dc8f252c5803a2bc42278b190a2a0f9c07e82c51446174c9618b0f06ba1a8c3be52c38a4613446b692c1a09e047295fc53901fa1b4c1628c97075e40f295ec5a306ed1df6265877c9afb0bdc6be52bb85ea050a95cd1ed149a28bc66a8a56a56f4acc570513fa3da2cd489f8a4ca56b0af409052b38a2a431a90ac4cb171633545bf51c381fa0b1408e50eb8d721acc2c0480f899614441ae84790db20e8223dc6c3196245a43bb835d10c2224c24d80c52385024e1ea80ad2565024628884c508d211141ea853307060d7453b880d101e)) (q (ReplayFast.packedGroup 6 0x1062408c4b700c910ae215881094eb1fac4214811889629d2215c49b085506b60cb81ac88ab0f6c22a91d68feb1fd4389478f8f1e4144408882b24b6109a727c44b0a1a14fc41590511016375a70ec4df0a7d375e1ea8dcf815a20726d2c4530c022d1a6cfc44b169d34fe225845315a634fc5604d9187b611648f54d3f87b60642698c45922e5348618e8d750561337625780fb220133560cd8635047933361688ef6998b1bbc488890f0e2d30ce377873d20c1306e8b48b0c979745a458a4b8b8b4611d25bfc6ef123a246c38b4b7d9da606c47744b73805a2dc62c8901290f321e47974ae38b22063a570c875066121e6787832d1e7d1ab643786ad10f129de3ed87a894b303f41914483890645d487049fb889a203a4fcc01d147518ae8da862b0e2925de264897693ef03d4180815692ef1f743f186ada11a435c356496b8f2a404a46cc1bb09e921ce193832b1e01219e6418f30908f387423a47ff870611041d147c980ba06ba3e0c6e5103d1d76173926a86830be416f834080bf017c85946dfa3c62ab226cc0550049116e2629202872f132c4fb42ab898a144c35192a30556431a159c4cb22710a2e26286a322a1049e09382b3072e0acc145812708b62f2450b445b89b20acc1458305024e091419987c11bae1f7407a85d31b562b0422d80ad15a51366159828b024e136415e812705160acc26c8305048a0ccc3e087dd0fc6123c07a908d21ae2b84356d22b0bf5136650b91fd14ad0ace4fe828b024e0acc15e8a57229e21cc52842b385161c641928751058a3cba145c127025213641458ae905724abc159428b86a60a2a307d0e9082513664fe828a86bf10148cc42b3860203d44fd428b824e0a2c1af8aa30eba2d72145c2b3024e0a2c1cbc2bd0572285a145c2fd0252132409385330ffe1b1407a91e30512230c6d9878d20a21a3441387c910561b7c145901d0a8a15042c381bd0b6a1ab426c860f093e211c1cb85d88fff049c533875d1596143443a8333048a285a159c127064a0b1415987511e5e0af452e47e188a60e8a3c4c31d10a61eac371825105b10ace0938789057a0bf487c84d7058a03f43698d37229e0c7442988e314a228cc69f82b32332485c51f4789858a0bf446c4127864a053c09387890e320c143a88f4d06461ffc4488e37112e435c49d914f058a3cbc15e897f14991e264bb8433024e1e2415c801d15921d7453147898f1225ac9508ad68f130bf409482e10f12219c3f08e11104e1a6c40449778866049c19282c512ee1d447278f2e92ef10cc0938977057a43e426b82c501fa1b4c69b914f10a64ae446d82b3147525de162914f0866049c4bb896b8a2625aa4bbc32512ee236618e8f2288674a8421942b38a0a0c7429386d321ba34fc0a38099013e4924083802504ba0aca219c4c910f620b471b882b0faa4144287812905fa0b84219475d8146367a1a8cbc9158d049e26a812709aa45c42318350824f1a8c28990c7024e220415a905111b238ca1a8c4d522e227f429e812905fa0b849508351003a2b1a1a8c4d50a2e2f0c87085a7251a046408b80ef06a110ce37390c7086638cc16d815505b21c0c34e85ed01e201e43ae825292ff144c35190c692fb04a460d497b814e05524bcc597081d25ae3518126927f0c74924408181020f9249ed0e502a524ee264887a923f144c88b49078a26431a46cc0ef0235231e85e887a910f115c2a647cb88a6460a144c6c501ea0a243e590d717c6221a461d2a310de21e482890d7110f407c26f854090f7143c2a048198fb61e7240bc4c92439202624791b6900f1964956475d8eba076a3e3c6510d051e2617e90c88efb04a43adc2fd21a1035615e82450665024626482b924210076048801d02ea0f9c3ad401d803a03541af809102ea147409489fd15660c1c07a86c509aa15349328aef099610fc0a7845f160a3644270815886bf02440ba83e706be1d6e8e48d2286bf02440ba84d50a3602440ba851d13fa035426a854d177a00740a7874308be1a04191835f06023c0c1228bca86bf2b6c1ec8ace86a30ad443340d58122135428e81750a9a2ef400e835f01aa27f46d2845f0e920d44185853302521bb438e8891253634541ea8b0a86a32c84351846508be2bdc586835d14ee30cc40c40d586a20d7c04889fd003a053c0ba851d064613542a68bbd0e921a045e48305098a3c0c12288c3118e035450b435186be02444fe81750a3a00740a7832309aa15345de82fd08be1d24340875b06a23c0c35192ae8eb72b541ec8ae88e1b0d7440c435f81220d4e3a18bbc812302441a9869b1c221d6c1af82bd14990d7e1a9869b1c221d6c1af80910e1a2df43be8e5315ad1c364b6896b0e191df63ad83530d36384400e897706be02445be82c505c20c746668a988eb70d7c1a9869b11b202441a9877d057a1d6c34d8e1125711df61a986a30d360d7c048877d0f1203d446c8db3048a295a3c4c909120e0f8c570477d86a61a8c3ad835f0122180c34d8e1123da0c748128a5702520bf412285d30f11180e4a0893d07c62cfa1a9c75b06be02441f383530d8a0ae418083510c06132c36e886f10f61f1c82887e522ca0cbc09182df12f9180e15c8b351ca644d459f435186020ae436284c50a2248dc1a843538eb602443018abf09961df456b8353226a2b823bec6030eb6) (ReplayFast.packedGroup 6 0xa2607d811c826f11b48fb40f381e6243c07985d10512132409b901d105641443ea812905fa10cc8688155014e104442987890a0a0b7c44a8a94882319347914137826e132417e8129086643445b583db0c9a06447918b39014e28047a6413781fa1b4c162853908d6134460186010fdd03ce28f86250512174416282f50822149c26482fd01e61a6c738827b20d240a409490d1152d03ce26485d10a3e104409b86250dba407441685df05fa20ac828850b0a4e11f423c834f06b600e481481291c6643440aa80f301e2259c054875e8dbb149c09482fd21a22db41ed8459082e028c54f44118ba2147c09b82890c4a0c14361852709920bd416286dd0d361c5413d8e710dc6140438e889721ae151421f906908211b7618286c309920dd42a0901d0a8a137c26e871d1126225c4138be30dba055415e8453014e02b43ad912b16551d6e8168a428a3f04dc2e8851f09921d6c4159051086604a417e815521a2029c8958b788eb721ec80e8b848c9347d4138451f8992147c2bcc3751e99147e26486c3060a261c1ba8541203a151426f84dd1672112c38e8b6b112e0f6c480919e86eb34144154137a26a174414484c90fc204dc43d8da4826f17443008e1118060d5414487e110de169c235852706ea147c495853707b6116432484170c2a49842838137058a1ad430c85808a3f384434d85270992147c16f814b02461d6a1bac82f0ff617443008e1118060d5414487e110de0dd426481350132101448d892b0a6e395486e86b50df215e494b8642925710cc5bc451f905e20ac26484470a3e174c52e881d1029246e601835b09a203f4223838307460b147ed486f88662d1a3f0cc0306b6384434d84d101fa1324182886f1e9a1324361882b105e414484688270ff617ec36e84e7056a054c08e849b00ce1f82437c4c90d860c144c38e110d361804682886f0dba0af4519490197c625ea42dd09f125d1d9e31290ec8caf427c58a462ba13e2bda2e8c4c90ba23d3414484c902e620b42ef86571056423484f862b0ba2216c3b3882f0ff6114c480890f85ea30ca480ca270ba601a482b83a712022c2a3b3c52716422c5417a86250ecd216e239913510b62c823b3c14b1ca614141ad87150d3611e232bc5d1051205cc32b451f8ff6209c268851e8caf149c81287670cae216e41787fb0992114c42d8a210ba601a482b83a7160a24061c08d9090b71b4c29c8395058a03f423584d118061fbe08e8375208201c232bc82b211a427c41787fb104e132458a84531c221a6c953462b82e6409230cc1891c41174614482c501fa43740b984c90ba221ec80e86190c0240f4589891b123a01b4037907f0049186657a913515dd174614482c501fa437429381731056423484f87ef0c56216c81b814b025e1744487852702e60a24415908d213e18ac07e82c50fde40dc0a5850521ba216c094882d0bbe132457a913515de4ab432c850b0c32434457645d1858a03f43698d370a72437432b890105ea135c72585d10295216e590885b125e24c417a801714f118ae16280fd21ba026404f885b0da634dc48084d7207a30843154901922224fa3f7c82b211a427c16285270dce409448087670fdd216e42d8af7121f01bc81e47678dce143c4168e37105611a435187671a021bfc1ad90da920303f4293846b1c2213446018601186e1a6c08e8375121e2bdc40a85390da60b7c820907a8caf2bd4496892b0cad230e036903c90b72bdc49789310caf40f4315c06d0049186628282f90da61cec17a85271222243c32b86190c551fbe58a8853010a141417888948eaf1e0c3f744798a1611e2320c47108de096a30cc6ef0d361acc35c84790c820d6c72986190e12468a144c52709920a243128bcb0eae03d415c83010122230c43e833305be1a6c38a8505112a372a3abcbcb0512132489a82f518660bf43ab8add203a04a441590d120a22b5489681548eaf0bf431285270992216c73880a3112a1a6c281875724a2105a42dc2fd0c4a1324530901d10561d5c846869b0bf61b8c38a475790561d5c0558daa8eaf1b0c415882d105e41448468dab0bbe209c2fd8721014e02b405486db09ce137437586350b5e18ec0a9885b01e23c8c56788ff120211e423e80390ead2f2e69f828902e603d489a82f518663acc5e54d3f82e60a2489a82f5156630cc28591851575124e1ed8459082d0a260b984c905121274362849324622ae469f90d30a89124e264887b086620ac828850f0d8a124c24e81291a0205441e980a7015a47ec558428982e6149c26490171fb2418407a82b906020244461828910fa0ccc16f869b04a2384413c8dcb0c52028c44a8197032a140c729841708c20df2830d06102520bf4430815515d2414469f90b09fb32ae47ec91e30c02414457a882b1e99418605380ad22562b4a72ac52708d63954601501782e610cc264887b105641448f190169d430e048bd8ea0a02f132443d882d1c6e20ac28785270dce405c55984690ece1a8c680835b0dfe0f4c3038419204b028c0425017899221ec41788271c22180434d8aad0db6174c5044fdd865a03627edc06702393f6655c8eb316253f5616f814a9e9b114c2a24f2387b647e240ec44b015a202c82884e709c620726d2d01d0a8a36945c24e9781664532729c5271ca539c62938631228a2252729c503026a))) (q (q (ReplayFast.packedGroup 6 0x10aa208d10f082117461c1878e8af318a420c44e7860a385a24ac44b02a51246225854302a620aa23cc3050fba1f8c43e908d21ae48ac24b44119056150a1fcc35906aa10621f0c6e50e050e8672e80cb1d290ade15b833286c7435c43d434587b6462216ec6cb068906468d3889682a7202c82880ad01e7055c0aa849b22d502ae26486ac81530b7405486ef03220bd4079815309ae02ac1628c210c321c5a055c15305fa04a426b86ef05ea14a426490d1015614342a0887510563f0c06a90511c66055407780a7118a232450781210712196421e84fb07c21fb487886b90c59054e1b183a1099214342a0882b20a20bf409481551c66126c41b87e501aa43441fc8153226a1bbc4038a4287f31bbc4038a2c87430d8c264850d0a823f0c415905105fa04a40aa8e33093620dc3f280d50742054c50543a181aa44d4508436385fa02ac89a84c90742142c59284530a8a20dc3f28362874304a426490d10dde21d406a8807146d02ae17e9135035a142c05541ad8dde253c4a68716815704a4264854110ea3f0c06a8a0c8153064416e82f50a5203cc26480a921ba44d407e82c50c3202ac81e806d00de06b42868541106e1f948c282fd01aa239446a41ad85fa0e840d643d790ea03521d0c977232a0d8e06a8a38815744d426480ab0a1a1504415883720a21f941fc836305fa04a4719815509360e840a9c35d02a50e8606a8a3486c713242868541106e1f9417e80d514a502ae17e80ab035b2d64094850b10ea03545204153a03a20bc3fd882d0bbe114c264847907460e840628dda815746542648579164902a60c882dd01e6132417e913502a614342a0882b106e3f0c84687e501aa02ac0b980f303220b741b182fd099244d40a9850d0a8220dc3f280d51f8620ac84681ad20a20bd429480a90296048c281815521a2029c8cf8cb115a902a604780a914310d8e17e84c9226a054c2868541106e1f947e180d5105642340d6814f06460bd4294845106c60d747d0869b07ae02ae37180aa87af1c4438a92bd0cea40121b1ccb1158506b66588adc82a706b4285901d1f86461456640ab8bf62862054c451099214342a0882f104e20b4402882b211a414436185fb0e4236ac27384e3103a1ba4375888d0c6a029c05580a902a64054303858f140a03c41a783630e2a23fc884869b0b5e1b6a0d6cac723fa2d620c8c17305ba0bd429480f3099206b41eb8191058a1b4c07e8d37226a1bbc208871709ae30820c8c4c902e603cc16e852905ea06b41eb91350922052c2818123082206447278916892305cc26480f305ba14a417a81ad07ae14342a0882b20a2124424a44e588e2096a24ac6ef05ea14a439e87170e26007c009921e87af44d4377891512262bec80e882b20a20f5c9568e25058a204a248d1e311f5104628686ef0e7a2dfc66290a521b106b60b982dd05ea03cc26491350dba14342a0882b106e42343bd885b0ba2125486e80fd058a104428086f30de244ec04781ad072a40f4033803d00da009403f925f230a36fa0d6c08f226a1b742868495058a13242a0882b211a195c2e8885b105e1fec416880520a214f43159199089a3e841ae8c630d360fdc1fa827b0c0e139402182d50922119c0d68ea1086d06b602180a700fe055405282f9035912461ae850d09923e842268541105642342e8885b105e1fec41685df20a23f5c4fd86d9093640340a88c1b0cc6029c64e4411a26a1b742868495058a03f42648541105642342e8885b05ea14a42088491207a01b4037907a882344d436e850d092a0b1407e90dd09921504415908d0ba2216c17a8529092240f401e8410892b13242a0882b20a2461424a46df808a463a248c6570992124431546dd9606465457d45d1a13e24c2248c50d1f421a6c2488714893b178c3af4495a3c62aea23ec043012510460368d5287af478c55742dd82e603cc208843305fa04a4264853308fa193c2e8850d0a8220ac82887d523c638cc0aa80ef092a126c24e80a707ae214c8f9831d0dc614043d5881f04a20f5416e81d9047e1a04125918d15290f5e264850d0a8220ac8288155014e20bc3fd8827105a177c43a84511c9e2b4c5028ac10dba2b6c407835d07ae0cca36ece1120b64b0a2e8c43305fa04a436e8acb0ba228fc5ab82bd048a142c43a83328dbb10cc07a82b91b66091451f447d882210cc17e8129099211f42868541230a20ac41790510ff6393c8f18e3302aa2de457480ef014e19441628a0510de4b0c5c2886d14b911f609484c916ca11f4361909f230a218486880fd058a225c28580a7169e435c5ab86510a8a4b0c21f902a88231324208882b20a2478c41787fb104e20b409486dd0dbe2c0455c8e4f10a617445858a270a022c4c0c8886d15e91b7e8f18e3702521b9c3ad929b010a0bc436f82c510a6174430c84f10a0a247438e814a8dbf092c287864f099223ec47c8ab308a2393c70884d10d7a2ac434d86b50dfe181c50490ef0dbe343422e83e10d0a1d7e2f085808eb71b9c557891512260b1442985d109e2141457d86a3102a0b7c0a580850e3b025c04e893e8dbb1324208882b211a427c82891e3105a04a442d8b2112622c0c55d8e4f253603f486e82c5161a195c32892c3241e117445345d1858a03f482392c28a3f0ae4180833288fb2b2c8fe8b64882321ec2a0850d1601) (ReplayFast.packedGroup 6 0x11dc3ab4ce7843e249a66ec2c50d4932b613e825a99070ee463a4c7788ee3d5a5c2c04506f61e4423a4b6588ee00d4851884a92b301044194765a13612023abc75701d911ee42287ae885711dc01c8764856f091415b42f7951a0bdc15e8a4085ef31dc4ac89dd170a10ac5b291190a0a0bdc294847b0d36342263bc24514812e164ac89dd015205d45af495988562d94446c12b170917f609585fc885722342158b58911b22345af86fb02ea049c93289dd0256339a446c95b12b210cc4ee816909a22234647442b8d4610ac8658b5e959b38dc483442b8df605d409389dd09aa10ac64740af815e4602215cb65056a0b145b18acd098a1a8c2159043254531d66b68378956305d4558449791221e2c37684971c6503ce406878b01e5239e473817a98c7134408e471f8dda1c7a06bc77b0fca0ccc06b82b500ce40e2271c5291af9136e26486c309c6136c90341459a52051261ec50b152d231e17088c7066130be15c842a984314ec8e384229837131435186c3223d2f5e0b480f9017640fa5e5c6f123692ee6172920895a703c45694a6f872a0d742278e6b23323d3a404c4cb0d4629ba077c0ef10122ece15a811a970b05a488c45fd82ea44621f2c5fd07c9047e6b2811e8feb14a43fa4ac181f22b02154c189030a0aa2248c5890921243e2dc85f1121d213e84d886520aa15744274b7f82d240fa5bcc0a900392db619080bb0e761404282843d0972059a39fc5130d461cfa5a7c36f045603fa56ec17315b92d2e15c9034963b17bc03b8095162b1aac0ed416182560582589c1751a452c4647b812711452c3673280bf1bf92c2e8388094961314e45eb4b0581f6409a580c185030e08f2574c0f719b92b7607e82c921f240c43ae84a71fbd2b567e98f8303663e523b3c4b50ecd23a647483648c3f187c9064ad3858241ac48d4ad18226042c25e4acf8b2249ca443c80b211a42b424c871a8a331464443436386c622222a8c74f0aa104fe17382c9027d2b0e26491968dc312343704ac182e2135408d4ab988de12f2559c32122c52ac626a9170955f087c11b8688952f13248c38cb088f31f7423c8875211a12348d941058636041253cc0fb00da40e2247c48f0cae20aa050c09b01420092439c34f2091219e4338c8310e63c82539cbb3109d128e236846f09f613f4251407d8bde01f2521c3eb07360d922a9c4d50aa51d9634680e10ec928b6254829900c1283e63b8c75097928165008f3105960b5c77842a18b3a0a82500c2cb05a23bca4fdc5c500c3018c0d780610979261e833840e92030efc480497b9772404a4bbc017001e01c24b3c1ed17c925860618e6481d300e4074493f806e00ec75d492f8d1e1a5413c492b85363222493c05522c602f248dc68d04a5245e00781dd0331244e0d990128f531ea43da890f834200140ed49018b3a179247fc31906850fd640283f4820b041405d812b02cd23e604e814a91ab046c5398116918b10140a1488d9c22348c135920f1f3503a6074875706d121be07080e690db06d40e38f8e90d739141ce8fee803f008400a80a48027007c00980a490bf169c8e8485b8f2a05ea40ec3f124f11c5e264886a8c5b18b438b43f586ba473c1fa4159825203d418381588b6f16142da85b69027162424083650fd61e823f7c16b0fdd203e07c875d20620b9c81f803d248a472a3f7c12b0a4641723f0c1b903dd1eae29d812b026d0dd61ba878f899215123c4c173058e44a23b3c505025a33723afc1c924e51c767ba8f7d037a3db238bcec11d86074c76646498256058a316c62d03920714794462d9e12073477f462b8da61cea310c16d2391055e41581568a9f14740bb854e89cf05b480d449b805216141f88491873a0d92215c2fb21910f6e3248274874704a417e8154870302a41c081730f964074215434581720d121c0c173106e1dec41787fb105605441ed80a90a4e124432c8455144a2bcc22984c71e4636440538381074512460548657163d123e09486ed227a1512214c30b05fa2c320abc15702aa123c70e436d848a47c20a8c0a90a4e12440a88429087e112c229896312c22cbc3128c330276105c3b383dd06da43c48a04429815210a424d8d1116d218048c18b2e893702a40a88491105641448f1873515a110a624881510dde1c840b980a9060e0bf455b86d3255a18d42148a070c550546094817301520544225849a82a304a40b980a902a2126e5848b7505fa143c17088750662091452341518e4212440b980a90a4e0bf458e850f02a2344442f842a82a30bf41838ab710a6140427e8a2501fa249c49480ad0a7220ac417883720a21fec3bd8151091e126c1d18af309ae30f423086210ded0e8e03480d30746023c1ad857901091246273844b0921139e05481730e2e04a45848b770dda430c273850b10562da43e5862c892302a40b987170e3a12423adc44b0e43054c248c82b09211c5e18587168e3b41444be81530e2f0bf458f41518252054471990528dff13248f646f389ae33ba375c18516951ba626590ee8dbb143c65644e1889213822e8c4c708a602b42e846ad87ba181232bc129211a41443768c2e85bb03d416e462d8c022cba248c0ad089612442a284df09b6122c0aa91bd24ad18ae80e918308572c443008af2885302b421480ad089612442a182f910561cec828880b0c6a)) (q (ReplayFast.packedGroup 6 0x1bb43618347240d0ade294801508da14e445886ef23621d720afd08b01af057c1c382e9026e0d542368357056e108c26b8c031612035c37382e10a1e205454b86a312e5035e264844b0a8a0dd441b88e50ae61f9406a80d705fa2302211c2b702be0e1c174846d06ae135c9328b0911b6260415e8bcc856f057c1c382e9056e135c93289091246236c122842313fe22da211c53b01f2458c1908422856f057c1c382e9026e0d546018447056e1f8c86b844b0f1d0ade17d8577056e234a2bbc2b905f60ccc617850b152e15ce1228dcb11ca138c471444786aa300c00a80230042006c48288c90a16112c1228543106e1f9406b80d505fa22920afc2e9088e04dc1c3890312de25d428584c111be0914225853f106e112c06b877d1175035e09580f922c605a40af82f9014e035a223d265070d104e45b801d12a10e1e174844706a6147409b85770af62ef43a488d10df21eac1c3841312a6260c1ec88ba882714742bd85770df21eac29e80150046008400d841312ae007467944138a3a15ec2bb86f90f56104c45788c119b222ca209c175024d0e1e28e857b0aee1be43d5846d0a6a0e1c1aa835908c615e42098135162113362318ab0888f0ba409b8447128a250426484cd115a15cc4a58cb1112e435c8ec89350af223aa2b9c94517fa252417086e706aa205434d86a3222224e2266c4c90ef9111e2668573026e131c8ec882b101620bc3fd908d07aa0f9c22382e9002a006c23380710c4232c41c1925720ae2394559889e8c43237c03481388ae704dc266844705d2008400d862112a6119c3e58375105a0bdc71b857312ae2ff439e88af017a02b475145738dce0b8428785728c4304dc2668447098e15e42a2882f11ee1fec82b81208ae71c0434d835512a61a8c888894e899b133428dc9510af223ca266c13707ce11042338975002a15cc2b6801b0bca236c03885d300d23932174c721125204dc17489250896133449888ff105642348d082f922c51336559872085d30d4c390853b119a24a41aa846d0ae615b4095851d02da18841c3851b122217941748749099a174c5ea90108e4323344948137115602b4390892506a646bc498472188da0d5c225872111fe0c2c183882f126223ec3fd8b0920ae135c4884903899e2fba47fc3551a22300c48e48d1899a2fba2bcc52706aa0d64051857891630bbc619487f89823e82431cf3114023c523f7c2d11e3d1d361838309118106460c890fa82af04dc010801b089602b40ab8151017a3444744846112710ba62318c10826f04dc481874d11620ba45e48968826f04dc4fe895e8e9b0ba409b895f09aa05c407c8c2085d304dc1a9895e826f0ba448c83551806257428589630e9a259429487ef12d214e45fe86ef116204dc09182fd10ea035446847ef86aa300c4ae850b1de61d3444689648e9b258c1aa8c0312ba0ba448c86a3086622c40b4916305f21d3456189688e9b0ba448c843311620584481854f85c21b9c36282b910fd0d0e18086e885d30ba42bd8f230046096c18ac2e706aa15ec1648c0307b50ba61748c5712d10ba6791890305d2257c3a6854f09520c545e488b085d33c8c481896305d225a48fe88631162142c3f7895c85d30ba4791890311fe0d0c377874111620be4889812923d22572791c9fd12be3d344b29135222a25744b4850b1e453d364fe895f1e9a38744b44f4d8a1e3c8e1888ef3a30a22c275dc35518053ace27e84f709793a8627584ed244920f62f485910c16419c93d463f89e620f231ec63d0aba18fa74ac62320e939c63ed87b49cab161c1ce8d049c4303849524dd783c62f825e5c5ef24d92aae2028c74954f030474f4aa38182378254ecdfb1bfe0b447014a958d1e4a4435f47ff85d64a02213c38306ba0f543ff9133084d17ee37685fb213a4972545c87b091a45f241fc17d0b7220fa18ac31509cd2a060ba831b09aa146a533c1b31f5926a63598bca8dd304a48f4431b8636299c3748e55154640744d48b95155526a65408ab313510c6e54089a922c62a0418d89a895031ba472a8aa3203a20ac8288aa70dd23954551901d106e1f945408e2101092a0672a8aa30dd2142c8c28e1d15551ba672a8aa31ce226a474a8a8b110620ac405905108a2143454e86e9150213442358129230a478c6eb8aab14ce2a541c48b089d2b2a743748601150139c672e8a9c8dd3395455186e90f952a9e8f18a668dd3384434d882f0ff6209c5538e551546114c37481209cbb148c70884d102d204ac8e08c8e9cab05d426a91df151637d41ca8aa70a7a45c45de8547003a05144d4474f89aa1d3c2a74d218da63482712c657229527de4fb84f49c43048417e80d5154d38761898adc9beb49946fa4b7f81f22dfa6facbbd1bea385e3a780849beb29fc1a98a830a3a135429e91df0a3629ec540801d133e03e46fa8cd914f92b361708df093ef429c93d48718d46116c566887089c31b144fb80f509c11746053912b1521055e05685d1092a055a1a4c24d0691124601784909bb73e440e48f889b7f0b9c30c4db39d7a07247714dab838e3af20a2c0f902d240fc09581450231369620290f69b2316748e84d7d897a0a6c3524d6d8b6a35b23b2c5af0bb21d944204d6d8bb24a2482a4d65904618ea6a9c2810f0934fe01e807f1a52088c67384550149341601c909899df) (q (ReplayFast.packedGroup 6 0xd860208b8a86bf162c0db85b50bb105060648bfe827704ec5cf871d1a0e0d845cf814119e2086c66181b5005a0d7a38ec71d028219fc678471d828233c45cf8d0b0e3a0e7c68386811a351c766858b9f005a073c0c6879b0eda1c745ff804b00d51c760a08cf11a162e7c01681cf06bf06343c9909b06bd05065cf887f173e090c38e81410fa51c765cf871d0fa7342c33d8d1a8e3b071c016818d018a2ffc3ce88250f26426c2c58c491a2608d42408cc2828305040c5827f041211ac1ca839d1a06100c95e4361818e2ffa1afc2230436344c27a8cc2867f16fc443427f88d60d7a0a0c12104fe346c33e814084ff342c0e7813b173d066e23b83f1150904ee09d819b19ed068e1ce871c8337043c6304141827633dc678819b028209ac68b414199e216540cd813b19ee068c12e81c90362071c67a8c311a16330c5cf868d006e0384644840f04fa05020d1c595027633dc0c787990f0630c401b81a304ba33d20d1c86f1861066e0cd8b991a15066e0cd8cc3036204820cdccfb027633dc09081c7173e32241498cff06520b0c042413b8336330c09d81a319e207141b0833f0f321f4c13f488788de11b42cc910486770cec68d427f99e219dc13f8bfe8cef030406280c917a62e7c68384e5807a10a602b8bf484ff08c467d8cf1065a11bc2388cff057e09f413f825b19e90cfe0d18cf1038a06340c7833f0b22343a1b0c1a319e2071409d8cfb065a342c2c590a1031d0cfe235803b0066340c1bf8bd2864f033c5e941a383460cfc63041a3827633ec0cd8cc3043233fc19384ff09fa12bc10d816717fe12ac27d821d087a12b46ba81a313160734685867d1a35068e05684288277318409d8361173e2f4c0d1819b1986086c05f8bfe86c3068c0cd8cc3056a13fc27e846b095a12bc1b081cd1a16086c9338c891a06348410c8cff02ce0ab41328c311a2e11dc3398d0317a613ec23584ed1a1e10641f88b59061627521b0c1a30336330c10e8bd3030a13ec23584ed18620d8468585c524ce19cc2518d030832343c2cd83f109ca28e21b0c19b1986068c10e8d13006645643cc87830cee343c1b080ec8cef19dc68d4361806645643ce88250ed216bc2c5846b0bd217642eb860d072a1b641f3835d1a2e0d8468141a398c204ec0d1435f872a0e741cf8d0306be341a272c4771a2d068e67881c50336330c0d185c5030a062c237846d02423a5410441a397a600cc67881c5031a1e6c3f887990f06342c68d84e51862068c68188870d52345c132886f19e9221e1f683f11a0e19d468748698cd2344a0d1c19b1986015c2c58bd3006607140c6879d104a1da40c284ff09f611b42388041004a02340d1804108d64554447837d1a2e0f9c2d186d91a1e49bc2eb44e599e22f4c0658b9e83470e5462682351a25066e0cd828119ea11bc13e84e48337068c3c9909b033606cc434487f81a2341a434c785033a16e40278d13046e2ffa41cc08f0aab13fc276814a8347068c0d9846b1071066e0d9846b03361e843ca85551073165c2c88d031a1e0dfc9418bd28aab066c3d087950347244c01b8c30833733fc14181b308d6066c3b087931072459c0d18d0b0aaa244c01d802d1a0621669338b9e907306cc2358001009a244c8ac8b9f0b2e342c9338d02833733fc14181b30f0a33fc14181b30abe066c67a8253000e06720cdc4ad056a12bc0cd82b10c810cfe19f8d1a89b300f4236847100fe1362419c5b9179e29dc31d481385ee2c0a407c8830f962c923ffc46b22c11eae26191228f1f2bc457980a913711cc625b873108690bde17b8b628efb17c427a908103b51d3e36788688e9b0e641c3470d8d461c323a2c5850b5e21648d485d888f30c1423c4721897628b238ec02f1025123e17e848e870f00ec1c3470182ee1ffa215c593085519562c78a428c4305bc40745798a1a21fa1b4c59706d115de1648dbe8ae7164c68241278df6049a2a2c2011491022e04581248a5f2c0469a451b8a2e43ca1b4c03b06d113167878f2f03723ba224ac1290a1e0b84570444783520ac2211c5270a4611d21c3c597226e05ea1a3c04506fe10349258832862b19547e3430f862a0c3c38e81b903823de218ac3151bb607140e68f8c862b3db47b581d31edd0c3e0d881b714cd0ba612390910f090ade4e289bf0d46270a0afc65916d9055e221850d091a126429f8a07215904fe0e981cd1c2504de28683d5084a221c38d882b091a14fa06bc13f02be04fc0ab897501ae04dc1aa8c03089625bc68888370eba40c43bd808f00ce29b20afc15f1175055e3a780d6829f0c3c56e413f868e035c3a7857b004604fc4c08e1d04b60adc18a413f85d20d1c1aa8c030252035c09b84c91c9e053c17c830715ba04fc3a2890c829f04dc225814f092a20ac6888157129d0d1e06b82e9025204dc185883906161bb43a78355180604a44b6851b015a14bc1ea84451a2a03ca174c0d7026e0d540af8c03116613143a788b7068e2304361844b05d21d2c21188be868f057c1aa8c0301ae04dc2bd856d068e22fc35f838685d30d5460188b30e9e22dc28584c502e60b9c174442391820d5460188b30a261b9c00a80230042006c225920705f21d3456e88a4870f0d5460188b30d4605cc87f434786aa300c45984c502e632d4177874b116e112c28582e911820ade27182b685d3) (ReplayFast.packedGroup 6 0x49b484082e484eb1c74046c0c1011a09d416b8745046a08c46d3474585ae307c1198c0e8677303c11a8da684eb0cdc046833b03720a0413a87450f4a1f1448d800701c2067462787a10ede2f2a3d2c7a50f621f46172855d24d91d1613a808f09fe13b43a2826f02951d161408c551ba603845e587af0f861e8c129855f05c909d614081b903060944237846d0b4a09d43a285f30b0216b417287a121061dbc936856104a6038461f826f18a91d166c7826f1bb109d615a869b04ea07fc090433b99ca086419d8ce30cba33b219dc58d00ee31443da87690bde11ac19d408d866e01dc29587af0f621e8c0468745185a00c4710433b9952183419d8cd68e8b06e4140841b8b721e12172c1b91aa5023603b852b0f6618d416b8745032e065404685c50fa209bc0ff82f305ca1f4c03b852b0f6a1da43d987af0be211ac20d8dcd1b8a3a642c687d68fa70ad403b863504861cac38c86830d0a35742a487508fa30764121808f0416033c6cb86751b0502360c1807703b205fc04784ff09f611bc236846b08e21604251861d03fe2e2c61f8d7b1afe00c4070834f0ec6012404680248e8b01dc29587b30f5e17c415a81d9024241a40e981d108362f945d58bb104de05045e2441b80ee05fc6258d871b6a00c4070826f0836373219bc07702fe0cdc3a287d10be214ac3d787b30f6a1da43e98c3b1ab600c4070826f1ae611ac20d8d631d3241a41f381ff1ade163430647d380ee07640bf8243011e11ac134826d187e364c01880e1083635fc74c90690416100c0678d8288371a343e1834f0b261d8c41d85ad08351f4616b87d104d235ec1198d8e8fa30b5c6af82331ae11d1619b871d85ae1c72395c5f10a5616bc3da87db0c711c7665182310e250cde03b8337191a326c38e8cb70a561ebc3d188d9172e043c62c471d85ae328c11b871381822fda33bc1bd195d0cde16b8251066e09a466780770cee14ac3d787a311b20c9c0878c708cef363c6bd82370182302a19bc077095a12bc1578ccb1abe0cdc628852b1ade35c432e8d76866f356c3da87db18da0cdc33b83230e321c4c6b885f10b7218e2389c72b1aed19de0ae86458182301a193cba704d22eaa13fc033038a063210ccccf19d209bc64641fd811e13b41ad84fb083211ac5df819b172505060a0827e83e70b4468f408d846202320a0c141107105be4328c5082832f941ad808f09f611ac27681f304c607fc20c816f028235046a78c391992347c1f88477037228e20a0c4ad095e05bc157808f09da0d6c27d8419028211dc61d8c35189e0fc461681b9050228320b7c59f030612b425785c51912128c11982ac828300d409d816f028232a4627416f88d612b425783f11a6635bc0b782af19c606e41408a1082df167c0c1846f08da17142c086450945050685186a8827711ac09d8c9102de19dc0a08be524ce07f40ff826f04c6340c5e98d0f1a2e30c45b28cf4828305bc10c8cf1186205046818d0b02763244235826f04d2345c67b847703a61b6452741418276324433b821919e2060c23586af0772341c19384d902810c9e235813b19221abc33b83b91a0e08641938cf08cef05bc09d8c910e3a09a467b442b8fe22154424926f0bb10afe53a85d884ff1284257811c82df33ec13f82e104fe1bec0b7813b1922155467d846f08d6151468786fd010a345c0cb86be84ff05bc2aa8cfb043233c409d8c91030613f427682bf1a1e10ac67b832d010a065c33b87150e26099c43f87d11a16074c3a287d3173e09fc50d47459a1604ec6488043030611b423584710956128402b802500e2026c1ca9235078e1d1443447d18cc617142514677843233c409d8c910306289c0e981b903a2342c6618b9f09b219dc5ff442b98620afc09d8c9104be33d427e826d1a2e13b438a831b0aaa04ec2158c9086770f9c74c42bf8aaa04ec2a28c9082df04ec64885550a8a30c409d8c910676099c68b8325110e33dc44f82bf1a0611dc2aa818309fa13ec237846d08d612ac25784ed09421c5418d811d1aba05bc0cb84d913ca2ffc0568b6b0c9610f215fc13b1922099c68b8555043233c4237846b08e23a641bf83e71a1e163430888510fa2096c13e82bf03a6074442c8d0a913f345c2aa813b192233ec37e85451a1d0cee67d8cf505960cea443c5550276324427e84ed04be09b467a8d170a8a1c5467d8555027632442a28d0f0dfa0c6c215c46b0856340c0518e988677318419d8cfe90ff33dc67a821919e212b42578cc3055e06e41408a088fa711ac25584a1079a0f3c2028e98843304ec648887f0276324427f84ed043209bc258814a8433345c09d8c9109fe13b43e98cf70432342c2c18bdc843330c409d8c9120d2340c23b8219173e11ac25584a10b9e0e741e68a7c8fa7086438ec4af09420ad408e4219827632440c184fb08d613b44438cf7043213645e98c310e3a2f845f290690b4a16a46858d030832343c68b86d908ee0fc45aa471d843204ec648818309b213fc276871c843304ec64884ff09da1f4c6188bff110e33dc09d8c9109fe13ec23584ab095e2f845f290690b52342c6818d1708ee1b6452781c11986087421e821916d2059c05689e2910f04ec648826d1a2e30c44438be120d21694134825f1a06343c67d8cf50dfa10aa443c13b192221fe27f84ed0fa707d438ec1f30295)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7546574181811a001c09d8187011e13ec23584ed04a6099413a818100ae0a0411281af03ba245c83485a9083207f46c58d93033635fa0fec4ad095e098c604418184ea001c09d825304ca09bc0c08bab178a07a483481fd1761060613a826f000e04ec1298265011a12bc25081d103aa0604134811c830300c40478d8b1b26356c6c3825f044e09dc6a28c0b1afe0604070807500960d3c23b87530fd2212a137c26f04da2eac0e88d5a850311b4238803f131109fe37e8dcc84ef13ec23584ed1d321abc1db841684cb061c237846d0bf216942c04253811e13fc27685c504a607440ea8bdd1ad5094e2e2808f09fe13b41298bbb03a63f5419342538ace001c09d818708da11c401f805717520662046c0070276089c04642098bf24432024c049011a001c117813a8093001c09d822f009107fe0d88676809309d40244141837a263a024c14104ca0124003813b0412191438981b1031a1e4c3b080c1181609741358c051846038448d828503fd0826003813b045203045fd41ff845a303a0a0c14104d220e20a0c0070276061c2ff8141009230ec6b581ff1abe09d46ad826304de08bc1148d411ae6301c66580e1050a06f44c79085123507fe003822d02750506237846d0b7e167c2c040498092001c09d883903d208a4116814119da334c1958085067a31720a0c0070276012441c81e903720482046c0c117e5012641c82f1056a001c09d85ff030e012413b8229011a0ad41218252811b11bc23691d2809311bc23884ad095e096c114822d0561001e27f808f09da052c0a082b5011a01240038243011e098c0ff82090cca094e18781208413098c0ec82430cbe08220ffc1ff06560304129827f038a4282129c23517ed07fe06082350676303a0a0c049011e13fc27681410296098c12e8c9a828302340248007028220e412e865f1add050601980770b220504207408d8092001c41c826304ba07fc046828104a6198c6bb42818cc632fa129c27f0f2621945e580cf1b7902360468dc5195e35ac6dd85ef07de071493c408d83b2090c047820904a60232132c033006230aa046c08d1ade326c2f781c924f1094e0e9812083ff012441c825d04ca098c0c48007011e13ec237846d08d613b42f9833f03fe00c40678dbb1956359c6e08253039241cc36c879d104a032c5da82811b62168c0b780410b02183c2d683950bb50a0623b82f1153505be23584ab094205ba129c58b0b0e32ea0ffc0cf188d05be5c592bd00820f3a046cd6f07de359a024c0070092033c0468d48828305bc3c9408d8cd2355a003c04900ee02340a0883904c609a41378d51187233246a08d550a5606e43d787b30f461e043b98829000e00c4235809501d60f9c23b8e991a8d05060468049011e13fc27681ff0282052a0ffc0771aa2332464c852b03620f420a0c07708de11c412e81ff196e326c646852b037216e43d787a3028107fe01981ff0f2609fc0c681b1199507fe03b846f08e2426c432852b1ae233940e2926d0aba05066568784811b012403b8275011a30fc61c8c5304a6098c29582811855023613a804900ee00c40ff808d04be098412e8d8f193e364c2958595197102360248275006207fc03b808d028215641328dd91ae60b9465d455980ee363c6ad8c9f05cb14ac140d0ab04fd050613382631b2502360248275006207fc0c281d908de11b42358281011a098c6c385c50b3e050425185811afe3a6430e9068811b012413a82810d3600c40ff807704f60b9429587af20ca15640468c9a8ab30cec0ec8243011e09fc62c8caf19460cac2ac847b04111566042833d197d11ee3378cbe867711bc238924c85cb061403b846f08da35c465b8dc904fe17143c9886503b6179c2f785810b323742140c03103fe01dc140826305ca35c465b81d30db209fc3c9879d10ca209419d855d03b50cee2c385d685cb161c29587af20ca2114207833b19350a062c38d8f1ab614ac23d833a83ff01dc0ec8d511a8a14ac3d79065108a0a046a0827f193209bc6aa81ff1a9616bc2c382e483ff09bc6aa81850b8a167c0a084a31a8e07fc834433b8b5e0b960e986d90bad0a06134826b193202346aa4275811e13fc2768fd484a7012403b8c3918a630ec295825f04c21ebc6158c5520ca3002046c595081d012604784ff09da3f5403b82d7011a00cc0248c3f1882094c1358c550b2a103c3c988650a56314c1198c2d03621eb411b8bf284a70124046818b04a201dc61d827704fe1e4c84d88650a56314c3e88c2d030a171c1728c51189d0126046803300ee05fc070828104ea14ac3d787b320ca1f0c0c6840f039206c42ac855b0b2a094c3b1827d0092157c19d8ccb1b0235aa19dc26b0675157e6678d811b0d0cee6e68d8119d109d614080e1011a00cc03b817f067609d46b88ce503624a0c3c9886524da158c6428753009a043c5e0427585ae030413a92830f2621945e5855f1b4619746d6455f846e307432e8c2484eb06c413a8cd286770b5c2af80c10675157e1198231066f030460f4281811a062c16b825100ee11bc23582b504fe09c413b879321362194295828118a20cdc1198dd10b421c2c35f4337830a369c6d185c705cb11bc2369178850301dc29581db0aba0b946728cd3018209d611b8bfa811b0cdc0468c2b01c209d464682810f4a1f1412985610abe) (ReplayFast.packedGroup 6 0x212c17d86c5057227ac4388fd3065e278408987df101241da425c529212d20e610e8f9490432d7400e8b86901f27441ae89e4901b032c72248099c6e1a6c959478b87aa1e2a3fbc22b1fc91aae355852a8faf43ec532909f13351e2e29987f70f1620346e7467783763dc2223c6d5088d0c360ee8677047d0b7618682dc85e70bcc3848d1921d51f4e12a8130892b0bf424a4137888604da3e8c04515551f162dc863a8f8717e464e47ab85e223e23d2c58517d11c8625787208b6f070c2db448786ae121a140c02d05010c9e1f883268cab00bc32a475f8b161d7a3c2c0451b490fd628883f48edf11cc537476583861d923b1c4b515d11d862fc88a6892f0c2c24b4441888220223a9c187169d1d1e2d791aa8e8b484c58680c5154509ae866826b22391cd636a87348e7b392c1e74735896e1b3c8d6472f818237ca366c245057a0cd22bdc6cd219d15b656982d8890f15b42bd848682d70d5c1ac816a8e270ebc0384239830a061c11c442789861104213462f89e6141468445fd84563f8a2a3c3051c49147e0ca8270890f176c1ac920101ad101e228844b15890ff687d899a86db02b41b64351842a3e7a190cb952039057e7f2832b1fa5040e190815f01fe035c081415f8642057c05d84bb02c90c667558f3308ee3cf2189c3fd080e141a177c10f1e7d0bb617d89b4858f0c0407a893c8587478c862888283ff1b3c15641ad85da49fa0bcc1ff05b105ae21e80d6820b160431792b0815f1014107409181222bec28f89d502d2024457d810501222bec28f907913a90246048908b13a902460488b5902f22d4c05791ef16ad02be0578ac7058e0bbc24340af81222f245ac409196aa06b45ab817916a602bc4ea809115f624ec415905123c62b1c18982c3150a02a45dc416382e63cfa057c0af15f6223408240af82d602bc6d08a84815f253c4a68319025605ac0b180af21cd05e60bc8bbd0e8e0d420bcc17913aa151c19c8afa8a8f17f45ab871316b10d4657d85fd020b2d5c170810482f32ef4397835115f62ac42a3894f129a05e4164926901f61f3a397c35115f61c5e173875d206200f4052812f218117f665a8afb0a3e17f44ea4105820a2d6428f8ab313a9184e0b48f3e820b1bb40828b490c262b1c4fe8b5308960dd45aa41058dda147c4ea8613020a2b1a309cb4b16a9147e28f8ac706a22d4c0488b5916aa02a487c84d70cae20ac407451f86a22d4c0488b5923fa2d52048c35116a62d54048843316ad02460488735158d0d461a88b59012227f4563409186a62d4c5aa830101ea253c4a682b90d8a1324048843310fa0b7c5ab851f0e7a450432790970486184c34186870a12173c21f871686a327f41a8471385fe1c4c5a98ac316a91c4e1708713158227545aa871d82ea049a389c2b51be22d520b8c4d502e203e408c436991ce0da2385ce451f06073c7fc46e18d1e1b5a33bcba50471192e00e8aa08c8b129425385cc8c3b17143e4460f8bb608ea2ffc5ff1efe3dec0e88e1a8bff17fc71d81c51c6117fe0e5899c8bf30d5c1ac843501ad17ce28887aa8bcf061c2edc65101ae192a2c3cb7d1e1d040e1b781028ac748942f245618486034406283a08abf159c8d2455b823603dc67c455984e233e40a380191a3909be4318a0504de0b34776447b81f6230a236c5010e5e10f220cc419039607447bc44199f5a071c7be43d181f205a408c433f86621f743f1833da11a435c545433b85fa0bec4d9433782520bf443a832e864f163c01a836485cb0b9406480d11bd50b966fe80c71d010a567838e07019639aa140c58b039e404a13bc63106c109d614a84bc84df281478942659fca09947e54269830a061c11d426585ae3e7a131c4c909822e0212ec01100e1094e10b8f9e843316142f491d50bad082611a8f9483ff1f543ee41fd8dda0bfc19789f50dc21f8a0f4c591130e18320f0c59124ee20d2003c83905e2001a0c5c27b0e12322a046c3b9111d01266278dd308ee36da003c121000e04ec04784ff09da02340dc81bb009207840f68fd503150786024808d036211ec0ff4049811a06ec0d881b90092023c27f846b09da078461581ff193632dc5cb8cb324ce329c2c783f10302214483786a903fa32ea0f0c4ff011e13b47ea808d037a06ec0dc817d0092001c09d808f064e078461f8d5b1b16363c6c3825f04da17a42dc82771a8a364c6bf868d0b1a11dc1a788210fe2212a0f0c1e904d22f946b5418ba4c60c9a046c209011a023c27d846b09da07840c58e990d5e09dc20b8cdf077207545cd418b811a07846718209031630b40248ce5011e13fc2768cd70b1e0fc40c0885120de1aa47ea821883c30824003813b001f17e40f685a50332003c0f04209811a30b4018804919ca11ac64681c50392071c6658cdf1736499c66b8597081e1e743b4818119c608241f6867119b508266468c2d0062165c207879b0fe2023c27f84ed0d5233a40fec26b029506062f483f10c1902360248007027611ac0468031030220e40fe82270b8a082412981c5038e098c644926704fa0974132833684bb35bc6db825d04d6165c6a78c451ba5099623592670b2220d42f4879d0ed218341f882c51ac5098e0608b8e8413061c237846d041107f60c08007027607f4129c2270e2507f60e480c1044e30620cdc19b0392071c5dd419b972e)) (q (ReplayFast.packedGroup 6 0x7de2da85d9104a1ea20c0cfbb1c8a4954927406b9f7639147ff86131f763914927853d1c8a06041ca87851fde00bc021807f0cca40040358f9503ee0d6468680d680d7013446c87a70eda01aa0fbc18300ba18740f6d0dd004906062cf84670cca107480085e903023e542e285e48303236453b87c480f739147ff814902c63e0c2c881811f76071c5b9879d104a07b41ca80c51d3e01ec7fc8c4906be082203dc613038e2dcc1ca879310ca36546cc843f0f0a3fbc1c392870a1a0fa4688882b0cca400441e81f71f3e14ac03d91e683ef071c5b980c51d3e1e4c84d88d9044e3e520f6ce4502c605240c0853d03da440c0b181491f063eec0e38fff16e607b421f87931046219484d853d1b2a36646c88fef06a20e1c943850d07d2344441584670cca107480088d9107a3e540fb8f9f0a5601ec3e0863c86a305246c88fef1f0600b47dd81c71ffe2dcc0f6879d0ed21e643c1879310ca16441a88f9f0bde199475c860d20020d74854852a86a33eec0e38b730f26426c332900111b23e540fbc0c5087907b63098fba83033ffc7c185911c8a06047fa81f716e607b43c9879d0f0a011441188251ff248ec7cf8351072a312440443519fea14f4233866d083a408480041f78cfe1c2a0f6cfef1fea39142c8817b0f3a209433f866d1ff240041ce8c4883033e0c7228d971b3610fc0c08fef008a07b438581b5039636441dd83ad1f2a3f4c69685c50e42325c14d86a504961eea0f6c0450b2239145b9879d0ed2114491d881d0c1906067c185911c8a0e6c1f58655070e1fc40da88551f2a2fa410e9000829339e40c081ed1fde0d442d183ed07723fd40a481f7113d05267c181ed1fde0fb42928ff91cf206041dc8ff506a20d84291804106aa058c44f858b1cf200cc43483f10ee2419480981cd036e3f4c7ca818500ae40ec087814887e3114404a43ed9cf239141a8888f0c1239e21a8c1ed1fde06041ca8e791ffe0d441dc8525106a3fd47fc858507da227c1f7c5ab1bae3e7c03b85ef1d721834018907c87db3fe47ff8ff51cf23e0c1f68f950d16030c1f743ed836e0d7c9238ace86a33ffc73c8e45111e07b47f78e7903020d442d580470846060c7228355072a0fb47fa83b71ff216141f88e9f0cda40043b28f9500ba41ea1f8c0bf1cf10fb64438e7886a339144478f83072a221c7fa83b71ff21c2c3369275200107b60c08351072a0fb43ba8e791f760c9c7ff83f107863fe42c4843f006a0d3c0b181ed1f3e05fc03b86370a1a197c80085f10b5e14ac39587af108a41bc41d8c490baa0d9c36381d30d3e205a0f6c5a5007e06660f6819887e33eec73c80cf1fe90c9e1ca88350b1e0c9c3f880cf0c6e030442a8ff500ee3a7c1f88f9e8eeb0fb41a887751ffe22962d281f783ee2f823bac35103020e5473c88350ee9202633690008eeb0c9c3f888550b1e18dc5f4807700ea1d7e80088091f3d0fb61a88e7903020e547c185970eea3ffc1f68fbb019e3fd41e18ff90ebe0724439c79d104a312424dc65f20010fb673c818106a21dd47ff88691f06165c1ca863707da126a406ccbd1d3d18de01a86368eeb00d41ca8835064e1fc43f988550eea025403b80751f3e3a7c1f88ff5019e08547dd43f1878608bc7fc87a520010d4673c8351101a3eea1a8ce790c12391473c803503020e547ff83f1064e1fcc3ba80bf012a3a7c03b8350893719e47fa4431817e0fbe10d8e9e8303126c439849b07de3eec73c843103011ee6060912f1d3d06060c08e7907de3eec0b1853d1f06165c26387930f3a1e5441188250f72033c7fa86710cbe119c7fc9001083a07242d785d70c7a0dd412344c79f06165c01a840e830339e424d83ef03023eec218caa7070b00fc8974181914a39e41f7849b00ce058c1078fff07e23eec53d84c71fea163c29e846701821f2c20e8e9f105e10c492987fb2002173c2f48181074e21341c28d64914b39e41f7889f819e3eea447c0cb1f7520762f78f9e89370fbc7dd880d1cf110f61138e9e87df126c21e89591fde126c73c843d0cf23fd41f786731ff221a401a83990b1218de5858364887b126c73c81630a7a3ffc31b8ff50cfe19b42338ff9200217a421e8f83103a21ce7f7804118e910f601f807100b2015421e84ef1fc1207673c881d039a3f4c424c10f02851a761118e9e8c6f058c1f780c308a63a7c79f8a2b00aa086c0878071007e2b5224dce7909363ffc304ce450cf221fa24dce4502c614f40668ff50cfe19b4800849b083a119a24dc5e91ff216bc722816309363fbc3ac8f830e162dcc6b28792893717a42d7858500520fc41ce849b12661fa43f888731046215442486370c1217642ea86c30a1e075c34e881690d301dc03a8868910f0334722487f819a3fd243ec5a323a10fbe1f783ed1ffe25647f7486986a23a7a41ac3ef07e23fd4419c3b91fdd20261178e9e8413082480047df906a3ae2399ce45014a031403f8e9e8b7b40047ca85e91065014e2de80530341184e0688ff485d316d417441638c26058a236c64d08da1cca163c86b1ff1058e0b18bbd058e1f7c40488590a8e0914431c9f914a921665af801d17111f7e16389c113da27a46f882bd13250b1e3ef812923e6202417e884b058e4a7c1228a5490972b2400e8ade90132bf400e8b168fbf3cfc4f489d723e622d445b89c11362) (ReplayFast.packedGroup 6 0x18e41238e9f1f3e0c0c3fb4181807e3f320b1c02b1f760c9c419415f9ffe3fe42c28fbb07ce057c7ca81bd0b6a037c7cf81eb0241057e01f805708c201c200fc02b0016007c0af85bf0cca240420a415f8d0e3eec00f8e790056000401f83c30f71007e0158001003e2f920a4ce9f045e3e7c06fc5ef24161ea2029c39500e100067dd80531fea0004049c0cf1cf100067ff8fbb00a63fd40058f830b220f9c0498f950362000480080c91d3e08bc7cf85ef0c1a2134428886520ca31440018b70800306c42c88be9109a214484d9065105200045b840939ffe3e0c2c8800b07ce024c04dc23504523a7c7cf85ef20be01f2049c02b1f76014c005808900fe34a41188455124d022603d8ff480a73ffc7dd8f8300160f9c0298e79041e02247ca80931ff2072493c85e90bde40041148f9e811300cc7dd859100160f9c0d88b710f261e74432876917960222049c02b1f0600cc7dd859100160f9c6448121038a3f4c149828f1fca3f2c207879d0ed20b5c044c0c117d21d7a029cfff1f763e0c2c8802b00160f9c6ca8d99080a3fbc01d80531ff207245b883690f321e743c18769104a49bc308860d0bae144c2f585ed224e2204444881f0fce247c06f80e680a73e0c01d8fff1f7616442e784e51f2a06c45b8838706d21e4c3ce84c321361da45f4900100a6081c0904053887e019c6ca8d99045e3a7c02781f900a606742dd83a70ff2446c143822d1fc900ae0158e451f76184c0058409011100ae7228fbb011239147dd86131ffe00ac7228fbb00160f9c2028fef0b1e024c7fc81d510d610ac24840939f763ffc04986652001024e2028fef0b1e010c0c183e717d22134428909b10ca41bc46c84911f2a3fe42c1809b03d611647cf80d700fa3a7c02e861d0462009412a8264805739147dd802b0113032c73c402b803e3e0c7dd8e45038e048200fc0a30015004e03880571f2a07040c0400b82c6052400580130a8a3e0a009c01f03f6004c01e80a50ce63fe403f923b1f3e00ac330858b1fea3a7c800841f204221744228089039a0602044c5af0bb20e544bb402b8cf2007e2a28013003e3fd47dd803d0056029403f807a8057004c00f8ff51f063eec01e802b1ff20724344815f072a024c7f7835506fe168c211820101123e52100c1c9034102266cb8d9b00ae022403d41a18b1616d41af88411086426c3ca81a10002404a044c1850b8e40ec74a87910d2202220afc1c912b23fbc1cc8092805707c47cf85251fde00ac32d90008057365c6cd802b072a0ecc1e28093038a06c47e98f951256043425e409388a20e1a015c03d005e06c4015402fa4421e4c43290b71a523a7a00fcf831f7600f429e802f239a007a017c53d03e2007e7cf849b0ce23fe42c581c9003e0e541dc8c491fde210c3ca9220803f19c47fc81c908ce256420e8fef2042206491040138a8a3e0c0af8ff90b161c2c0498ff51c8a00bc0fd8d971b36007c0098201079601142d18347084646c41c585f5229218ca100c39f10fa19847f790010b5e176442187eb08a212420afc673005d024e33c802f805e010c10087331f7500be7228fbb0c2639147dd8f83038e00b43388ff90b1600bc1ca90130b16071c439402f9f06162c7228fbb038e197c800887d1fde21ac624885b1085002e0a4800b007a00bc04981f509620294834900312ee3fbc1ca8eb908ee15cc01c875681273ffc6cb8d9b1f06024c0af8ff9039a06dc7e98f950413043402b811519b9057e7c1815f1fea16442928fef00760fac104839511d108262928fef07d600f491d8f9f0bde34a43338e9f0c1a305c800415f807a365c6cd867f1ff207340db815e81bb0a6c25e409384960482035c79d104a3122017c14900163ffc0b1853d1f7600bc03580931fea03747fc81d303030bbc7e940dd8a4a2f947f781eb0b1e0fac7cf85ef0c1a2134428886520de01f474f8d29072a0d9401c8eb8812700f46cb8d9b01263e7c06e8ff9037a074c0afcf951fa6015c075c10d00e20ec41e08d7c81bb17bc1e1804b08ce34a402b8665083a3a7c7ca900100fa39c43e2406b8a7a01ac3458ff51ffe14947f783eb0d0e112c3288a3680d73eec01e8fff24e23fbc2c780931f3e01ac1ca83c304123fe474f807d1ada1ebc4328f95108a1edc79f8c49048e043c800823302bd01ae7ff8467083a0e1474f87c70096199402b85bc805f3eec0058f83005e07140e481b11fa63fe47ca82c51911012e01e8bf4805f3ffc7c1800b0292058c017839500963fd40358fef0a4a1a2a03dc0c91d3d01ae1f5838680970e542c88d951b3210fc1dc83c31fde3fe401d817b250e1e643ce84c11a221e0c3b48825105617642ee855d0b6216cc305911b175e0374073402f9ffe3e0c0178ff50d1614947f783eb08a60e1a017cfff1f0600f429e8467083a1f1c29286651fde40040bd85e90f26208c3e2802b9f9a3e52005c1491c8a01ec01581f500a23fe403581c303ae12c48348f951fa6400c7f7821104be0d3c017821b1f3e3f2c75c8e9f02fe01e40708e550096002a035c1f5024100ae0a4807b1c8a058c7dd806b03aa07447fc8fd30b3e097c1368eb91f96400c5c2802b01c23fbc23b80eb00d21e1c3f9857280d73eec722853d00d6184c7dd8e4503020e5492782099ffe3fe42c2804300fe02940f58f9f0bde07dc7ca82350d05))) (q (q (ReplayFast.packedGroup 6 0x4ac1914265885e022a03dc07b1a49094e21a8731071e46ea049d0f1012507e62288a1c83e339c431d41678016059c7144181878606020f6ce7117cd079e25d881082cf059c7da402f805e3c020d1cb73248e16da0cec115021a48920ccc4f3232105fe1ff840a82fb05f47f4839f1c7905f61cc839b1c81059e0638e9282c7044408484bc82bf097c34c4149a30240fa0a0d18102cd020609e8081000903ae83785728017002c71f80c91bdd00be0178e8681bf1a5c12d409b820e0aba04ac0a30b0501d605e80750ed5024e2e691ba811302b4213407b800e2f7a03ac05b017901460688f34806b21944874031a1262362017c0c51c0500ae0d381ec8053015c01e80ea803f043c79c4013872a0dea005c0d1018a3a6a002c13d026a141a000c00b000a1984000400b800a000400583e71ffe00ac7fc8585003e39e401480311c8a004c1f784148027001400080311c8a00a401f802f00163ffc0158ff9003e39e41f38223042e3a7c7cf807518a21ecc3b9906d006a20cc009402f800200147ff802b005e3fe2018c02b1ff2002c00080051ffe007c73c8031017e3a7a018c00104460012014c02b1ff200140008f83005206dc41c4029801600040028fff00563fe400f80291cf1007e2c283e7042e3e7c0bf85ef00623e0c0fa8051096241a48018fef069e08747ca85b5003d01460188f8307ce01ec722821d1f2a16d40fa90691fde12c4801821d1f2a085c7cf8d3f1d3e41543d087eb00a101ee0188f8303ea0f9c10e8f9500f63fd42db88430fd612448348fee80f70f9c20281a31fdd00c610e8f95036e00be10e8f950b6a085c7cf85ef14e61a72015c0050cce0002014c3e7159e1e6c3b9803104a50016000800b07ce40040028029114a39140448ff900563e540e1802f1cf2068c7f7840310fd00be2d78e4507ce10347f7886b0b120afc248402b8002001401488a51c8a15142188e7880533e0c002800b07ce02247fc858b00f63e7c0148f95036e00ac73c8031246649ca015c3e7081210340158ff4805300140498e45200217c4017800100160f9c09081cd1fa600a402b8185081200f42fc810f1109024e00583e705021e6c3b987f1006212447f7840d1cf102260028673000100a673c8869005101ee00080051f06002c1f382151d3e42d473c8869006602543b8807b1fde100c0618ff480f741944bc402f800a4004000800b07ce07ec0f38e791f3e21a42f88029962a00c200fc1c11fa6097c0178eb8800b40047ff85e90002002c1f3801f1ff216bc3d2884d10a22194411906f000a00a4722807b1f3e42dc295863b1d3e01cc20e8ce680f7375c2d485ab20063fbc028c6a91d7100a6002900100160f9c3d288550ee62144837884d213612447f7802909023e52014c00100160f9c10890691f3e07d473c807700520252002d00100160f9c3d2884d10ca426c0008f83000a3e7c85b8e9f04363e540db890e806300cc836400580160f9c3d2885120ca3e0c0028f95036e2dc401b8eb8803f3ffc800800100160f9c00f80510b3e39e403d8e451bae3e7c03b852b0f661dcc04a80311d7101ee00080511cf2400400583e7005202242f4821103c63e54090906902fa16e40df8fef1d723f4c1a7858f04da097c801802f9f961aa43468564803f3ffc800800100160f9c7c1801f1c8a00bc73c803300f6022658e8f9e80f73e0c005800120023ffc00f8e45005e39e401983e7042a3a7c03a80950ee241943ef402f9f0616442f483e7005e3e7c03d8e9f20be42da03dc5911a520e541df8fef17d200ec3df8364805f3e0c2c885e907ce08541088e9f1f2a16e433f8ff517d2107c6b2884c803f3e0c2c89001000200bc7cf801f005a164410d880c805f1644002801f9f2a06d44fb4005842200067dd80051fea007c03d8000803f3e0c7dd801f1ff207240028ff50002002c1f3802e803f000432d80051fea3eec000801f00f71514049401f800a3fd40008fbb00160f9c7c1801f1ff20724017c0cf1cf21034015c74d1fdd007e7c180051fea3eec03d80051fea3eec80080010056002c1f3801f1f2a06c40678e79081a02247f78f9f070e0e54017408983e2048200fc0050bf24004000802b00160f9c6cb8d9b044e3e7c0448e790066007a044cc89030a00f403f8d29020e0ecc1e284bd0c2a1b3c24e40058002126c00080050b4a00ac01f800b081239e42018fef006a0f9c00f81991f3d007e03b86ab01290016000800b081239e42018fef000a1dc483284c6800b001480080010016102473c84031fde00d47dd83e70182025474f807701350016000800b08123e0c73c84031fde00d47dd83e7098e1e4c3cd909b0ee6030404a8e9f000a01dc7cf82271f2a06c441440019f76037c7fa809301be3fd47ff801f1ff216147dd800b07ce00040448f95037a16d40648148813708bc7cf408981363ffa000cfff200217a406f85f9003e3fd47dd8ff90056000401f818300160f9c04487a500fe01544268025104605047ca81bd0f8a11243a3414180aa00fc6cb8d9b00e2115426b80f7017a1f4c35240df9ffe007c7fc85851f760004015800b07ce057c73c8163028240040c08f95037a16d406f8f9f045e2a9a0a0cfff001600ac000801f02be39e40b18fbb1ff20f9c2f485af0f4a21343b4909b10ca208c3de81811f2a06f40a0890f0836) (ReplayFast.packedGroup 6 0x1b0c2649242804f009c16481ac85530aa404e809704c600ac15842b38a4602742414263813a4aaa0b8c09702e1009e0b9802684bb3ad416782d6804f009c1758582804f009c1648700849314bc85f41378ca60ffc06280cb1cbd03d605188950c520662013c1730ab61d742bb80a3004e148c61b82f0804f092418b817305920bac1a584c305f21d7404b80a3206215dc2ad8481080e009c46a807104ba12fc21881eb1ad218d4328813709e615b438f88911126209c1318adf16f62e1c4f48b3d01ea2dba131c54704c62b5c4d8929b1591098e15d82b318362cd209bc481004e01c412e843103d635a4328863505f2159419e82630dce04dc2ae8548826f27c44ec813713bd101e5bf80f900aa11e219ec4c90aca120417c8027067a01c412e843103d635a431a86690cc61944203853f1056131c846871e898f131c50c448180ae353407b8478867b13242b282f9004e01c412e843103d635a431a86690cc6194419e84e9090214fa19ec6c509921594296833d08a214fc914882d098e1b9c4cc8a5302523ad219ec6c50aca024419e82bb0dd2263219ec6a31836205c2258b50804f35646ae802709ae0cf408d8075046e03dc22e8760867b135c53c833d023607ac07b823d004a194406b431782e60c5a131c56504c62e345728b610d9641622d2cd2904810c5e16483171771160e164927c8aff070476b456d90b227b22b2c50d0a1602422aec129060e2f248f48b828ab70bac04e926a8a934614573452fa41e14ba2a3c9eb003a2d72297c6f32075139e2e2851e87db0fb42738df703aa3b3228fc52f0a3e21b433b45319f7a39240658e7a8a5f147c70d81b11c45147e718886d1ef502be20180ae8a2720844f544f390c6264a274c4511b3d139e1f681c9038e3822270ce031c1a1bf470544c79eb23b840de8f06898709ac6214193841e082c0cb819284bb006412e410584d60412243ceb30e750bd674a826b032e06542ed858105ea077c307820b034e449223cc479022d06b63a581ac82ab447408b8479003210c45f0856b04b60552240c82b105e423441390fb171a29741598b4688f3046c26b8071002200fc21841ff84ae07fa018c1bb006106860db81a088cf010464142198b5e0862218c26b19f10236946808c881709ac28f43ef896a1c821f0c26b0c3d0f6e135892e87070224860427984d609e213dc26b04f509ce135827284e309ac138436f881a21f21a7c57f090d0cfe1358618867b43e42ad42f582d614ba178c26b1f35062e135818a85bf0f9c3b7415582aa0f6a16dc26b0dbd0b6605d80d706dd09ae17a815483fb135c2054179860a11e20acd18721f505561a7815502f202240fe838282ab07f404482f102b20fbc17f8aa122fe225c5f189a5003a04a44be8a870ba205520acc08905e207f416f80f922c605a413582f902b21cfc54c415983fa120207ac30b0dca144c07a86cb08d214c40ac872283fb05e40fe83ef08ce03e416c816904d50b660fe817905be0bc45548a9f09921a8c21840f185fa04a4373850f098240748f4832f105620b435090510faa38dc71983a305b60b6438180f1192601f20fec50f07de07f417882e7a30a2a5c4d341fd87de0bfc173850f02f2022416f80f90ea20bc40b48b7f22c609ac115823704623ba456181fd067e0cf43cf8efb1ece06e42dc88f515360f8435386a10bde20fc3d4449f938e02a458f449b8d460cba210c44b15f10cf6440833d11110e0e1788aa482b303d4234812909860e0c24f84e90f1a10840ac44798fba11e4828908d09be137461344918d462aa2233c2f1135610cc554417988ce05e4240c08905e22a82233c3ef02f20bc418d8ab3134e11566e58494887b09142b64431865e0c6a1b1c69b065f143c1b18de6863f0c7c8b14179956605e41a7425185f60ae4197417985be0fbc0bc825105e21b9c40a842f8d361a8c70889a284a30fbc219817981120b7c21782f10dce04a417e929f14c61b4c07e82c5063a0ab4090825102f20352217c08905e22692215c4c10d3638444f1426b8a4609aa213c1d303723b8a20dc6590e71102e16280fd00de0472204c24522610ffe3978de887e306dc711435f9d5e31dc7b4408981122ef21a8c4cb015a1382184c9b706110c362898350811302241f7409b9a6e262404d408986a602240ba82f1028a2a0455481271355022617a808882e3077469d4089861a05149328ab108c6117c1af817100ce022417883f0811327bc5a18b6116ea02245c043f1934e2a241ec8a9286bf2ac426a851d02e23844601904f0772118c8ba430d82ea13540a2871905be0bc44fe9265136e477c6918a81024e0d7a0a2c16d0a3a472426a8144847308e4186802487df0b9c81b43ed9bfa3c240e78ec086130c246758aba877f2c8418589c486130c2c18489ac874f0c0494f4385814e32921b4ccb113650d3e178831a84eb0a5c13a417185e2385c3a1834f02e20bc45544171869e05c41b482f1134d0da616f82f11b96151a1a7c171069e47243a1874905be0bc455884d521f2118c4db8d230636049c4d1873f13550d7e39f89a286a31454048434f8a922ac2193c0c9019e377a181c0cd1cb50bbe28e816d09ce12a42a642d78a26449a157c3950bc905f60be82ae829b025c81d814c81bb0a6406e42bf888a114458342af9fe238fc1ce8fe6850f)) (q (ReplayFast.packedGroup 6 0x19ec7a9870f1ea10c360b4814e859306b416484c90bf210fc29f882d1c6e4aca185c6a311650b26051850b0a1e25c20d6c121069e0b22079c0d708be03ca051c30b035a14f417380d70146261400e833112b5028e18581ad17920214051830d13fa242a186cbc90a7a00744fe88fc861706b4013834f05ce22ac46082ff0616035c1ac83570e92117c911900686170c2c06b41ad81ae06b4185c43f01e506b6185834f0592159401382e7035a0ffc4c2893105fa04a443a80d511c906b6013834f05ce22ac46082ff03590c2e0518084835b0d3c17388bb1166230445b850b03590b9e27180848593104c4ba40a38c62028c29383f884fb09ac1054027804e0212105c20b01090836051808482ab15942a1412786460c24781412181ae1164079c6510bf10296106808584d60294090812b02aa021413e831b0a1e0b240b482e7217e20b40938e37218e03cc24842c99566048213ec5290e6e04820aac621024302941858155134e266c2648311105e209c13e831b085e4544090427d82aa228c45083e304f90556185827d014a0c340548311106e1f94190831b0592021417e8154859314a40a1916f0e8240c4164910b114a00f42ac4321814a0c2c1868433010a0b24054834904f90c46052901d1276101c093430d814a299409491e3060e41448f4882b024e220c3e58a890c0229fa185c27d014a3874042830b06220c3417e831b0eb61bbc4038a9286230c2c13e82c501fa1b4c05280a921f2050c08b84d7007a0c747e7430b84fa387404289a7256a1b4c18588370fca228c07e82c51a6e387404283bd06210c2e052901d11061f2c18581268623372c19a430d88aa0292185c9a10c02267a13ec27d05cd0bde42f814285cf03cc052901d11061f2c0938a8d0c022a0a13ec0f3155203cc4d5882b20a2478c53482c5106e1dec41680a50152453c0a190f9022e049c04784d700ce2a0c22980d3014e29ac13e912b151909f6052850b0152177c402929b0be60d74670831a82e742e443d416d9d3248d413d40f381e6049c052816d02e6021470891350d360c6c1708e5082e703cc093852309a2300c164875d02e615dc099835502361d9c126416d81e6049c0b680a5134e132413e808505ce0c6c43d882b211a1e243eb42e781e644d4093427d81e6049c20380a502da143c173424d8a4605de135814682db03cc72e812682b309ac39b40f381e605b40958177014a13042858159238a2992079c0f3010a30f4052417782d205b6052850b01e60b9c0424123889a456a079c17301e605b418881232066267a0b6c16d064202920b6c0a5203a02942859185133604ac126911906362994361882b105a20bc8468e37104e05b415a845a824703cc091416d8dca45fc1a082d682470294260850b08a614fc415908d21160ff484580a50a161304229853f105642344d391a105f22b72079d195014b0294079808502ee022428e81470a0a050c091809f0aee1354164851924d2035c3b14123814a03cc38b808481e7106c13e82f7060a029454086e502da14745588175061610fc231845f024e2a241868a9308d20f54056878b01e6048c1fa441b814a05d46fa433981fe0b6432442f7814a05b428e80890e6e269a13ec16d04fa2aa20b6c0a5150205b4351827d02ea37d426a91df06720bdc386915325650ce654082ff05c20ce213ec3530149053e1358142814b053c135816916fe029403f8142829f09f40a7808511e223cc4d2841b077b0b841de441b8862298c0a7808505fa04a413e831d1b96329405380ad1522106c32c862b0a0209ac21c86811f6110c6094814f010a407c82887dd08620c6c6178aa0886309f447888f307c502961359245028610c4052427d954a053c042827d134a115c550427d829e021455282ff0cae1f74550815581aa04820a7c1730902053c23c831a829f1bec164875d02aa053c5314155886209ac47888f304fa2a8400e8a87110a03ec0aa4479954211e4543801d090318844d2447984d64464282923c88af4ad44468acd063510c604f803d008a2a1c8188c03010a049c21882b5058a298c550801d0d8a2694438812b02d211e2218c11702d2192c4d24407a26a0c6a1ffc56523090cde28782e1066d0ce6540873f02db05b4093430b811205d46fa814307fe0e5428d416d8a2e02241858c3702da22840ba8249080e050a0b6c51702d90c2e185808502ee37d41ca8338880f146c1ffc797011223145e143398f2e02245e18143080a146a185c71d1501049e1858a9902ea0ffc4d1833906162a64540812715350ffe1858145153105b6044816d22410ce61858a99010a0ffc19c89a287ff0c2c54c8a9b02ee00742a880908663115c558430b8616268c5bf9163014e0be41ff8085080e2a3c22584310902372c198448187fe021418589a302d204ac1708479a2320c6a218c7dd0fc6202c86b889c880f0c2c5eb89a287ff0c2c84589a286172a6c18583ff080e0c6c49d882b20a2478c70e8a60880f0c2c47788ed07c50ffe18588ef11da021421983bd87c60c6a185ca9f0d860c2c8d0889721ae0c2c8c2875b0aca21843e58a8f014e40b453e434b875e0ef425e433d9cae06d47cb4317937602a457f42f189a24b02175ceff03aa380216ed1490c35093e04e904d032a093a15dd2190266083a013c173004d0ac626e82dc835b) (q (ReplayFast.packedGroup 6 0x90c5ec82d100f50b9613584ff09da0d240a5427f809209b48f0404984fe01242aa834904d612bc172836504be40f21b2c13b1b260b446aa42e584fe01246dc8555069204ec69c826b1b2615146e9858f18aa00e41ca818309b2308c03e87af10ca41bc3db836706ca0fac6e083c31b9a0b946b9810f0ab10b960e98bb684ff07d42aa40498aaa0d2409d8395009234ac61a85730fe221542c9826b1a4a151469986fd204501262aa8349027609ac0c184ab094201246bf8545032e36dc2c686fd20462134432807d182613641e484ab0942136417283cc809315541358395009230fc2b987e910ca09ac0c184ab094209fc1e48d8309b20324605427f869204ec1358183095612842a281971b1601f41728c0b09b20f32024c5930aaa0d2409d81830a8a065c13f804908ee1bf42f7857d09b22fcc03e87b50ed2182a1a4c57708f909fe2aa804304d615dc1ca818309f611c42a281eb032e15f426c919f06920f0c13f84a380ae0e8604b802484ff04ec25584ad04fe1734251427f8cd2375413f8c24869313f427d846f08d612ac27684a1078e0d2430286630a960e846e1457d895612841e682e5079101ee135807a8aab09ac2aa42e58cca1784251427f8bde13fc276807d0f6a1da430582e504fe06f46b6457789fe158613584568abb114452b455b851e31f20d5c1ab0b9904fe0eb813e8ab331e46148477190d07067e881c11f2514be021814280cb12bc255847100c9035e06b820488bf00f408b44438cfe19c410743f98886455a0a2c711028a0b521c1c08b0bee008a176c2fd05d90ace10682b286af009c5c840b3830a14ba042c0b301090d460c4869305910c96185850684a711143c541f7837a07da0a6c09d029905ae12983f88057061401541458de20d5a03acbbd02d61d242668ab124ca19a422f86750d0205140ba80891626377426a8719064a27f41848323070613fc09780751e963cc47a08f4706a23ab203ac5350abe2a54030807504810d4637e847715b62dac59c880f06a22e02203c3590496064a0b5c4cd0ab21c641928089156205d493286690cea1a046ee814513fa101c19188671e8e3d247a08ead0bd200e40b581e11e9609b4763428789fe0a1c07e8119023600f403882971609156693284cd1625154612289948a370d3c0a444e38afa1afc13c406580ca009220ac20d08721052216ca3305c2286a172cce319d21bf4667427f89fa13ec216827f1b0d0b4e27182d31cb2033c74042d381922582063c2e51e0e3a240628e06817f02fc169851b018d006e00d917e818f031c6f643279e0e3c2c1f58f0486072ecc60d4139817e04e406383271bd902fe05f83028a9337e46fe81b11bed151e22f8ab08a7f009c513452f80fe0174012451b864e1584169442d9b8e371428343278ac20c9a1f2c42d07c9146618d873a8a2f071471743a1812211442228b66818f03240618de2817f031c05f43038742034418144e9883213a40e78f7489bb137411f44e983aa1062271cf071cd6030474444dd852608f2263c2070121130e0728024817f15841d080bf1cdd12fe2e682c8893b097c098449184d6052a241c26b1b0512061358f3882e309ac79f400184d60002042c1710109093e127808484c7098c04242bb85760212159c2b301090aa6154808481eb03d404240a181420212082c105010902be057808485eb0bd40424239847202120a6c14d01090bce179808488f318bc042440b88160212231c7ab010909de13b808486b30d64042445b9b42021219ac33501091166375808488af22540424455a45e02120cac195010907ae0f5808483eb07d404241fb83f6021204ec09d0109078e0f1808483cb079404241df83be02120eec1dd0109025e04b8084889b185c042424b8496021221cc6290109083e10780848863188c0424197832e0212102c205010910be318808485bb0b7404241938326021220dc5a10591104e15e877687f7027c1fd4407828a0c221ffc4f3132a15948c28a5a849314a438a4035a13600d200ac0150491098e00a826285bb005416e42a9802a0aa20c9c01503250ff600a8e96814300540504105802a0412058c01501610bd600a82f48137005404d4239802a08e20a6c0150299024e00a809284a7005412943fb802a2212015c01500550fe600a9258829300540a44141802a0502179c01505e50fd600a873487c7005436843bd802a1d3a1acc0151d290d5e00a9142823f005408f4355802a43aa1a7c0150ea50d3600a87628693005424e4341802a0f8a19ac0150f9d041e00a8106866300548a44321802a43c218dc0150ded0c4600a907a8617005481d42c9802a1602012c0150049081e4f0801d16f506b600a9181203505ae67786a881db00dc07641218c4e0212079d22d0109035e33c80a481470fec0424023840e0212010c2e1065d005675d80f30029006e70f870c802b028c06b8359004e06b40908015125a24a448e89150d4615e46868910802b04840d680d7002a0d3c32885f9087e0554415801b004210cc1854021a0a2035c328816b014e0d3c1d188ba803706b40908015069e008406b865106b2343400d402192a610cc457401b859225bc2bc8944802b028c0908957113625c44c181ad01ae0d541a6801506b2008c010801b069e34343288cf3129217e45bc857906ba1a7c7ab8f550cea) (ReplayFast.packedGroup 6 0x3ee400f8f9d0be2082c016803f225e012c1ca83b91fee3fac2c481f6808709ac016818309be007c105803b0296015401f8d8b1b1a3f3426b80f707621a9425e8231054a367201dc26b09be007c7ce802d007e00cc74e807919aa3e4c7e68181072a0ee47fb8feb0b12312460a8840803f09ac0218f93003e00ea021c26b005a07ac73b84df1f7203041138e9c807709ac01681eb1cee137c7dc803b01823a7201dc26b09be00ec84d87b71f723f44019822b1fc60cac123403b84d63ee42dc8fd100661f845e78fe304563a72019c24b04d600cc74e8fb903ca00b401d81eb04d6010c7e88115021a3ee401986351b1636347ce804d1fee06f47c9805709ba1a92026c26b00863f4475b8115005a04341368ffd00663a746c58d8d0b3e067485b89010ac61ebc7f5839501d5010e135802d0076010c7dc80330c6a362c6c681d303a206e47fb8e431f2607ac6448fcd047e135c07e83b3054e12f201dc26b00663a747dc80c11ced00ce135802d0066390c01d804d1f7212bc105404d84d600b40198e430076086c7c981bf1fa209ac0168e4304363e4c026818d1cee085410f8f9d1fc617c403b81db0f5e1e8c0d2828509a900ee135803b03ea3ee201dc26b008607540dd8ff71f2601746c090dd016500ce135802d006607d47dc807f0306052c01d8ff703d600d201dc26b007e03dc02a807109ae362c6c681d3037a3f447c98231021e1a9407f80dd07124a1201ac26b005a07d401f8183029603dc02a807109ae362c6c683b3097a09ac01681830c6a0c2c86e8d611ffe187485d823a806700cc125826b1fe639dc0678fb8806709ac73b802d007e015403883c31fee00cc7dc820b037a128a019c26b005a078c7ce8077043609ac01681e31f3a015401f807107723fac1e18ff7072a0704295826d0f5e3ff40758eb6805b09ac7c08033005a00d40278e4300aa00ec1b2820e807709ac6c58d8d00963fdc0db81cd00763e4a027c26b038e06d4274403584d600cc01680350046083c240804f1c8608ac7f1818f1f2616e47dc8f81041a119c7f5817b0f26426c3f0810f1fa1013e135818f009e3e4a0c7c26b006600d41138022809f09ac01a820f1f7200b47c0804f11b1063613585b909c500d61358f81006a390c0168033043608547c980a509ea013e02787a0806b09ac0198055005a00d47fb804b06c900d61358f810b1600cc0c7879304d6086c10a8f93006a3e72016c26b005a390c0c6801f84d6007a0c6c26b00663e047e8818d038a06cc274cfb909c7086c7c9418d84d63f447c08eb7006e138c0c6826b0066089c7c98f810f26426c27444e384d63e0475b803709c61e4c0c644e9a15e17f2271c26b10ca426c0198f9d0046086c4878f92831b09ac0c68f80805b09ac2718fb900663e0410d8f93005a08547ce402d836a00b401a87930319138e135828181a23fca0f2c0c51c85013e3ca804e806709ac74e81e50066390c13580c51f71013e135828102f63fdc3c28fea807700a47e8403384d607947dc8e9d006603247f9403384d600cc0f28fb91d3a3e0401d8f93009e06c441487a10f2a05ec7f583b90fa100ee1358033007a07947dc8f8109ca3f347fb83950772162c0e48c491fd6210c01d896a83cb09ac0f28ff309bf09ac3408ffe83cb09ac01981e51f3a3a7485b87b50fb62f9c7fb867d1ffd00ce1358e9d09c609ac107867f04d602941078f811fee00cc0db84de806709ac052820f042209ac7c08ff70b1639dc019897b1f25138e1358e9d1cee030c7f944df84223e4a26ac25f1f9112fe12f8fd08963166c1a843138eb23a641898c96895f09ac0dd84a3844e3e4a208c4ad082112861358f36893f03ec582811c849309ac12442b189d20ac20a5c03d00fe052a0f6c1ed216d11f62b8856b0662280a189c4a7237d04960418135000a0c4c092446f8d621adc164441f87d60242208c4ab08de12fa15fc2bf15f90a36048845105190ac671c881b1c290a3620884df05610a1e190873a82eb03e452c4147851a0c8a044c5950b2e403a024cbbd1562022420f8675066a0a1c0ba84d50a3a022429a8143028e35746ac811708be012219ac183030e008a143c33524ca05d426a83530a3a022429a8147050e053a19ac175011249945588bbd0cd2107c26a851d0a6a051c0a784ff066a046401485a4880309e41ed825a866b05d428e80fb06690bde1fe9189004900567088c03002a0bda1fdc3fb0285027e0a1814702660c2a04cc09f013200aa040c13d212a100404044778e0a1be220fcab10d022ef218bc31715f907c620f81f0879b2e3405489f2879306242714365842a02921a4c45101b21de4418888283873e1c7b881c31c3507e60fc8a228677127c58d43078676270c1838ab685cb085c052427f85c205c20f9c2c500fe117c08b814b80aa009203dc4ff00932c14185400784d6001c2358e9909fe115a003c00704d613fc27680491a4a07d40a540498092001c1338555069212c40f9813a800f0124133826b072a060c13f82e50276001c26c854500f60f0c1b28c3f1afe302c6c58d830072163c03e83eb14be1eba1b2c13b04ce0b4460280c91a9101ee2a2818309b201ec1b282d11a8e352c6a78cc90b1217bc0fb4365830600fc23884a280f730fc6bf8d451816362c01c807d0f5e1e0443740078092099c172813b000e))))) (q (q (q (ReplayFast.packedGroup 6 0x14f404d89ce838322340d54035868a00d20d5c02702ea1c64055807501361d4413f8b4282f3032c0e0417582d202ac0ba857d0132026c09491950dba2cdc89a8b4282eb009c05589cf0092026a055c02702ea2bd429480aa82eb009c0bc8af70afa026429686e50156148c2938aef15d640744168e3715e6097456140ab82ea02ac095817682f32acc055417582d202ae01389b90afa02640558af7230a143c285850d15ea2bbc575862507022fc2055c02701562bd44dc857d01322bcc3c7893b105641448f18aad10a604be278850502ed02ae0138cc48137026c15c817881370e8404c809b05fe17ec28582aa81370e8404c8305015647f405486c309921c640a79119025e123c22f921f09be1a6c36d85cf004e446426f86b9025e04b419f814f08be00946ac8117049610b425181750646026c4d482670bb606ac179448f856a0b142bd824506e910b609084dc82f3009c1d0871901321d444e88179060a02a406a842d02e10e8604c812b22c605a417c81770a1217ea15cc2b901310aae89a89ca81330e845a08603004e0aac4e6812915e20e845a082e1167a007459383a7157e1b4c162831d10a6423c04c84ae8557009c578888d167e0e845a082ab16790e8659e802715e20bfc65888990fca035451741f3a1ba05a45bf81f306190c7e04e83a085730bfc56140218d460082155c57d1cba458c18f86ff05f20aac17082b909362af215cc2b902e50aae55f82ab16690d06013834100922cb21a0c48f068222344e4448f9662009c576834113920b8459784c9065e1a8c72e8b2a8683009c5768341166210cc5974341804e2bb41a08b33230a123c286843f01ea2c8a1a0c9370681153e2a78374809f19bc338804e8b0700f401f820e87271a5c348827880e3025c03841ab872606aa2c0c439041a083a261c15d047501c60ee8204809f0ec4027839b00e10506095814088430c2c26142bf804e0afc228842081e30b84078457b860a05e41994375804e15ec50b82e7143228542be8a1314122a5c1ba850b08a628448ce8a0a8afb009c024457b804e15ec0248a128af7009c50482e10dce285440a869b0d46384450845778b5608345c24573815206022b1c0f70239152e10692ba8a6b140c248447d849609f2135c26b08f905f6135817c81af09ac06b452f84d621e219ac26b066913fe1358846802b09ac00a409f84d6027a221c26b088513d61358848870709ac1c1416784d6059a276c26b0a5d101e1358406828b09ac0a242c784d60b1a22ac26b08a903ce13580f289d309ac92040a384d6028a127c26b049d0aee13582ba85bb09ac16e44e384d6280a0c9c26b032503d613580f4815f09ac05744e184d61382017c26b005d01461358050801709ac005431984d60c6226fc26b228d11e6135847889bb09ac31f426f84d609ba26ac26b153912fe13587f4841f09ac10744af84d644ea251c26b10cd12261358488890309ac949446784d636a2102c26b04090c46135831088af09ac65043fb84d633421e1c26b1b110ec61358fee86cb09ac7d9433184d63cca195c26b1fd10c6e1358fe685ab09ac16a42e984d63fb2172c26b1e75029613580a4858309ac762402384d6008a153c26b1d550a961358f12850b09ac67e428384d63ac2140c26b1a49091e1358d26844709ac6c2422184d631c210fc26b175508761358d96843709ac639421584d62eb2105c26b1f6d07be1358f8a83cb09ac7bb41db84d63ed20e0c26b1ce906961358de4833b09ac734418f84d638fa0c6c26b1db906061358f00828709ac701411384d63c82085c26b1cd903fe1358e2881d709ac60640c384d63bc203cc26b1d0d01de1358fa880e309ac7fa404f84d63912026c26b1f762a9c73c404b8d92200a021c0f7004900ee1358f34806b09ac1fd403385260a74138402d84d6050c7298456803f1bd42bd400986620c6c3a8400384d6000c7fd80090cd23ffa004c26b00063fec0048fb91fe6032474e80d11c863ce411b810f04d63f440048fb91fe63ffc0648e9d00063fec7f1832b0cc63fdc0e982351f260a0c174400984d6000c7fd802d04d6007c73b80091f26000c7fd80c31fe600cc0f186651fee088401a81c104be367201ac26b1fc6000c7fd86651fee3e7442787cd1b3a099c7fe84bf05061b64160403384d6000c1728ffa805b088c74e401f84d6007c72180031ff6085c7ce80091f2607d47c081b504461eb474e401f84d612040048f9304d607d40018ffb042e3e741118e9d021e09ac7c08fd103661eb2004c26b000608747fd400384d6000c7f98033005a002473b801f019e03347dc8e431e72078c0c6810f043e3e747e88fe30be201dc0ed821b0f5e3e4c3d181ee803f09ac0048e7700063fcc0618e9c801309ac0018ff3005a07d47dc800901923a72004c26b005a07d40f580030c6a002472180350d090026135802d03ea3ee4140800384d6007c72184df1f72032c73b802d0c6a00ec00181eb0475000e135801f1c86137c7dc80c51d3a08ac7ce803b1f2623643d0877f00661df4001800901ce3ada01dc26b0902007c72184df1f72032c73b803b027a009c019820d143a1cdc4c58b79144900ee135801f1c86137c7dc80c51d3a12041188fe3005a032c73b805d0306362c6c6832b1fa2042c08986a5051e053200fc26b00863e4c01d805509be) (ReplayFast.packedGroup 6 0x821b0c3b700410d2e1dc8020867b0dac01043258776008217ac3af00410b6e1d6802085830eac01042b18bc2008214ac37100410a462f18020850b0ecc0104283878a0082140c3b50041091e1e0802080db01b4010406f80de008211fc4cf0041088e1c68020843f0e2c010421d84960bd20c9c335032508561b48344823f0cfc08f420b9aee34f4196821c8387070c19e81cf07e107ee2b1802483ef119401041ef84960b144d480fd047e111c0ef840706aa07ac13d41e5863e09f20edc4f9092105b6294816d09ea043c0bb8505226a0b6a0b6c04118ea01b4294833f062244d40b641d9831e114427940cd9bfa0a540668e64839b089c09b41458ae21acc0a240ff879600840e681d901fe38b20ecc399073e38aa0e6c3cb00423f14717839b1f8106962018b8a8343101423a419783be04fa0c7c4f3131a02a451e418b9d8237dc0628e7c82d738d47d380cb1ce5007e1f1801f0c9e0b24190838f219e11b4280823102d619c4049402d841a00b20bec4d7004105e61c8928e82df137c17088e082cf065c2188022827f1134011413d856204fc20c85171c3104460ca802a82170b844cb40ff9f7e0e747e240ed8302050c0ea84a081d7050c068818081cb14a4192409988c20082040c28706f5018e2c281f680bb017403181db019a042a031c0d102f1017607f818f019e0692027c37b0a5d00d6113874480670a4413d400b8cde002c01990b5050900ce01a857d006500d632e8675009e07ec01a85a502ce10341a3816f094a12e41c4838d216a2fac02e84c28067013c2a2803d00c600cc087836f12ee09c413d8c03243e1a4c8c94063821e0cfa019c13d026a19d40888063212a1514087810904e209ec38485a1006616c43f64063895611ac1bf83c680671684384813d026a425404083510a020e2c817837a8017013c0058111001607ec01981d900c634a494c40638cea0e5401981fb0a8a018c22b8247078608041fd40638016013c09e81350a8a018c3aa83c7178e12ac1c58081212a1c1c1c9810f0156106c13d40638cba002c0fd803303b2013c09a840d02de0d841d784890e1208ec2be816300a31ca41bd400b8066076402781fb006a0144031867500160f3c723838d17d605748dc405183f61514019820b03ca07bc01a8395034100ce0fd8033048e0a041058051006a018c02e84b90cea0f3a031c4d70069017601a818500ba003400b80190cea1cf202ed1c30d4901462a281fb03ca013c1418037021e01dc0e691590f321e0c0768473031500ce33a805100ae013c0848111030a04d4019822309060c7c8bb86a48067013c0ec8051021205a4088810f027a032404c820d00ae00f47e681fb0a8a01741e3838900c62fac32e8033047d01760b7805c8133155c075405d80ae0614352834b0d9e0262028c185009e04f409a803500ba10fc068800b02fa087c10a805080bb013c01a813d026a19d40c2800b02fa088c241805180fe017404e820d068e0dfc2d19095004a12e41c580e5091100d6010836f0069013e0fd8181009e050c33a8050809f19bc16085b3004219d402742c18b660cc42a282c10942162c0fd81810b2a0e540bd879d104a312432e82e48b6712842a282c103f60604206836f06c20e54100818d030a0052254c4a9020e27ea2d8c32106f516a616290f904aa4a2a148c29104f1169601a81ac8b2b0b040e484a0809f00ec1988399094100d6027803482fb0f2c0be80208b2703ec18f458d841a09f2269c3890041127e42982a9095d0ace26980208137148c268846b010e03f416286d3208e0acc24f82f10621026604d80988af7437418f4573808a083a013c24b255100260138008828f009c0a34307804e0c1a0fcc02703f10c5e01383168677009c19d4127804e049a184c02706110efe01383be8097009c02542b7804e0ada2b7c0271025152e0138ba08a17009c5114509804e22a226fc0271195128e01389208937009c50e448f804e26ea23dc02715f911e60138a1e88bf009c4de442d804e2c1a205c027161d0f5e0138b188793009c4c543a1804e28821c1c02714490e060138a2886f7009c3a84363804e270a1a9c02713810d1601389ac8683009c4df4323804e2712182c027138d0bce0138322858f009c55b42b9804e2c5a155c027163509fe0138ab484bb1ad416440e586a203920fec10703fd070601387050ea1001e23580070d5d021e0138086813f148c04f41ad87960082055c56f03060f2204dc33f08f60c2c0fe92950815026686e8491063e0b1423d40498a46467435d911108f2118c1bd4035858e19d40be4021806a01240558353013206b44e784c901362744170802113960d8c708402180920d4c04c8035035a273c2648021015506b65598048806b012405582fd0afa026404d81ad08661d6c1a0864d128e02a401a809b0afa026405581ad086604a417e8b290a1a21d406a8a32835b026c055857d01322d0c24a82451461026e1738049804e01240e0809b049606b40558b450ae6091451a41c1813606b409480ab05fa0b845a38b45015244d42a5856507ae28d20d6c09b13a6026c72e8b3b0a1613042a0882d1c6e2d1404d80ab1cba2cec4bf888d168d06ae22d81ac82eb01c41c140498092026204dc09b0afa026204dc0ab0a7a026c0d581750382250c8ca854b002a2cda0e0c1c10156)) (q (ReplayFast.packedGroup 6 0x1cc0158586806f01cc01585870056003c01b867b1dc100de007866f001e01cc060802b1db63af477286631dce17a462f8c5d021a3a949128037120207a41f58ede818300ac0608ed7038a3af2060c1b903663b0201fc02b098900be07b811a8057003c0158c89058a003c014802b007e0304017823101b210a416940d9875e3222017c02f04dd03062e2803f191206140f58967044a07740fe8192805f1714644818504ae095414e821c805700ac014802f044e08c414d825f08ce07440a18dfb059a3812017c00f018e19ec748402b805e00ac063800f007319ec787402b801e1714113802b0f9100be0c08029001e1714644802b03d6259c11281931e06095c060402b83023bac27482cd053a3c0a014c00f030a00a46338c651d8200bc77f81cb1bfa322402b802b0046081409f8599007a0ef407e805305060362015c029001e3b040178eff039637f401c8c89044e00ac169403989ca110a017c0290302003c2e283ef005e089c1128f0302ca03041478229035e006442b812701be1cea017c00f0b8a008c017855b051e1f2433880c6805f13a4014c00f005200bc01c80c719120374147829304dd037600785c50052008c2cc8185005e00e4063813f0592322406e82570225037677781c51d7d00e60078029004616642e2818504621f24137813f051e0a8c0ff82c8805f003c0148671004500ae0c281df044a020c01e8107001e17140c2802f0b3612c41de82af00560ab2017c27b051e09e2015c283050a0372014c029029e020c0078227013a00bc0158c88805f062c0e381c51c0100a60a7800f044e17141128649005200bc1478229035e006413080df216a09240c5824510ae071c39d8e0509c20efa017c029044a089c0c5802f038e03047024029829e020c0078c89007a00aa007c039033a003c1f68595027636cc0c280570052008c1078583044a020c10d802508e203b4147854b041103b6060802280530674007813b1b660fb401c80ed0052072462d8c59041100a6007820507da067409d8db30b2a00e46408c7f1dee00a47ac81b7059a086a0dbc293046631f47b182310b5a17c474581f1216d04ee0de81b11d9903b685a814e81830b2c14c400f8072074c0db80ed001e09bc14980c081db06dc0e9803901da053c0f5826f04660a4c1ab8113027503b60db81d3033a03b40ea821104f907560f584d503aa075a0dbc19d03a606dc0f281bd1db20b440398ed483cb3c640a781eb1999075e77b82d11e31074e12f8038836f06340de84a0833b00e4784819d1dae06dc760825f033a3c2476b81b71d8201cc274419d8072067412f818100723bf40e982cb05263c0a0cec18100720fb40ce8c6518ce31f42b881d304b6038c08a819e83a73bf40c080c105960894781419d851e0a4c77e82cb043500e60e980391e123bfc0eb819d1bf900e601c862c83a7074c2138f29037a3b6a0e9cf090afe3bfa0cec62d033a00e60f28038833b18b40ce81811dd6074c1668f0283a700fc02b80531dd63c2411882331d023c340f690b71e0e1ed41a587690fb63c142c481d303cb15140a741d39e1a17c478485af1e16408c31c8f0f0df607dc38c837a833b18b4039c1eb029d00e631681e503a60bac01f81bd1db6015c6368c6f033a161419a805302fa08842b385710b5a171c0cf86851e5a03f407b834b0bd2353422c8ea91e4a01cc13e8eef007214ac395814b0f5e1ed411c884520de1da417c85d506ce306c305422183ca074c31682eb037a3b6c02b803f044107963168f2903a206e47048ee300ae00fc0f28221835e014c07e817d0235079601f85c70d0a15c42b3805718fe320419a8053048e067c07e80f708b207920cecf2b03a63d82089c26f046213a4060829303520ecc168811300f208840e884d5033a1394064803a853708c413742218226074c25040c184de08c414d80c100f203161688e7e81830a6c137835709d2030406284d4818332240608ccd094103060e981c901823bbc16881128183322411980c1076a0b4411082e5005207b401d43b59d7e04ee09d854500521a12060c3b50182398a1dac2d1033b03040ce429b84de13a477682311d060a6c6358c69018a37fc02b8c89174a3c6478e81ed03a63c5c0148f1087673a0c77e80c5029e0ebc63e8dfe875f06140d3857a853703047334299844e061414c8057029e00f4041838900490a667418efd018a37fa10dcf451d8e072478140dd85360a3c1498299141e086c06e8221059631a210dc21b059631aa0edc4eb03b5002e0058170875b13bc29a43ab81320e7e21c86848417134c1b491ea81b30a1425e40598a7a01b43e588370ef6114c006807b00b2015400c8067010e2c1427d8555011e0364121820b0ac210dc099439d960a1c4c25e433f858a0cfa1cdc0f70b250e6626891c2872b134c8af4267844612f2099c067011e0c7c0368b050f96114c5ed88370906359c3bd8fdc8213134470882670266027c084814c8267148c2688133180601b41c8c20d00250e3e39482f2871b1b4c162849e86df0da4269836e8717148c248407b89f201ea085c10b07910e260968d608347073c0d1403380661002108c21100690df6348847686f314341fc41a1808a0682044c58b01110dde1ca837686e70e541be4371872a0de2010c3cf00410dbe1e3802086d70dcc010436988ba) (ReplayFast.packedGroup 6 0x15f400380670a4e16ac023803b03060d6c1b9820d07160c4403d805500ae0084106830d029e433435a913507ce10e4249824b04fa179c01f810b02a2295c1708038807f44d4028804c80431b04106830d219a1a6c010803f0b9e10e435a9135049609f42f3868300a30144120403f841a10e407a8493087e00fc1d2848b075100fe40087fb0ef620bc3e582b916de0db44f440218996174c36d88770ffa0ea421f80f4800f15f429385ab008e00ec0438007030610e403c802106e601cc037856301420094825847c804301d421c8099004219ac01f4021813201e403a80470872149c2d5803b00a607d40f1867d082e1ab41ef802080a7026403c8075008e10e429380870b56001c0c183ab056201f40cc81eb069a014c109407d810e16ac003818302fe141c13e80bf07ba08ac040835509c501d603a80798a0a158203ac4390a4e092c03a8687007f16340f5803e80eb011c21c85ab0076021c0038183080a026413e8373209601cc03781fa8043060c010802f096e088c16480250ac609b40af407384da438a037c0470b5600ec07d90cd04da0472035ce7b1f0a402c93a900880c714c4165816a807f08bc05f403b82fa13441b9403780de01b4012403181f6099a017c21f0041002e039809d041a003c0178027006e002c51d844b146e00c400c803b07fa031a01dc0731476112c01f8a36806301cc04e80308017009c007820d00e600dc04e802f08a21114522800b00630c2c0bb84ef0a52082c1bd400b80e6003c0138451088a2914106803700160274017803b006200fe02a83948077006433184f3016e1f0a01bc8d708a2233a018c22300323c246338027018e06b46fe80b300b60d1c76b83131e16068c760402f8496002c787402b80461034102402784963c1c005c00f029e0834005808f005600bc0138a3b0aa601d43a18a40804f003c0a7808f00160834015802f089e009a017c50b09361e5c16f83a08057003c0a7820d0016023c01584df00c500ae0058453004f00ec1968f27001e053c106800b005e023c01b82e1216a04840158a3f04c20b7c2408a50801700bc007814f00e6083404b809d00160cd40118031006e034428d802709e6112c2288a37070e26341ca82fd04563b1a013c0730a3613cc2258451146e2634013839505fa0ac41158e0512023d0201bc023001e00ec7658f5b06520b842c88f4315c61e743b4860b0bd208b47ae4031801e01cc285802f029e083424d8883106e1dec0fc800b00460cd404e8097011e00dc74480d3045e3d7411380311dc100de0538149079202b41ca84788017003c0a7800b216a083401780f3006e0dfc0b78014806f01cc01b81f905c2157451f40379d963d7c7a7866f0cba05ec2cb8f5900d63d72017c00f029e151401b802f00063d6c795832d007e01cc285854503f2112c04a802708f100fe2a28f5b041a113c24d402f806e060c007814f005e023c01f803b1e4e0cb4106806389360b7c00a83a0807f113c2298449041a28ec2a38a368073126c266850a805f00dc007814f007208340318073005e3ca47ac832d03f100be00780730072053c0318037007e025c10684ed030601e463d8f27065a126c285850d110620ac01780c702923a2429283c900fa3d3c3d883e90fb23404171402f829e00dc0c1809709da00bc0be811e80f3034406481f9065a38040178e8480e71474159854c805f0a0c0174063806e060c0a784a1007603ac064828300f200be017814a807300e4007814f006e00fe10681eb01863bbc0398ef48073003c0a785450b9e1a1401b8039041a00fc0318edb1dc201ce196857d03f1018e0a78097046a171c063811118f900fe01d818d019208d403c403784be00da01cc5ef00c500de0a78545006e07ac78d800305a23be201bc14f006e07ac01581eb0306034406484d5007203147414037806e053c25082a50076161413682a701c215dc153833106320fac074403784da053c2a2859f012a389c5c2803700060cc418c841f007500de0a781eb04da15140c1802b01a2032426a80391d1e00dc74640398712052a01bc00f029e167c276826d012a2e14713854522da021c0f581830dfa29442ac835f0cc6082401f402b9dea0b4478b400f805600dc01c800f00e6097c274402b801e06ec015800f00e600e401b8ed5031a097c1688ed88073003c01580390376074476d4039801e00ac76b81bf1dfd003e01b802b001e37ec04181431bfa37e40dc8e0104be0b446ff400f801e00e2029c33500121ab408283210d1e09ac1bd400f801e00dc33780230b0609f419a8663005600fe043823b047a35a40a584d900a603dc2d48283050a046c25e849d071d00e60158587006e05c477d803f04be1fba01bc02b001e00dc04181eb0072030433d8e0e818337846fe80cf1c0d00e601b802b010607ac01c8ed70196398201cc1bb006e003c015808303d600e406640838a9201ce03981b503763b02039c02b1b563b5a01bc02b00e6030401b8083022a3b6a041c03700e6045406e403780e6036401b800f1d8219ec33786631e163c342f4808307ce1494193408383c23a9a01bc00f01b201cc01b867b03623b2c3378663041e160c7678ed10bd245c404185251d92163c1f58be9109a208c3e2841d048a0afa041c083019239f402a8053050a34c41a780bc81bb03048838ec281b3))) (q (q (ReplayFast.packedGroup 6 0xdcc8b98a70800b0064005823b03ba09041348001003e001c0cb853b016a04ac17785610356056c008802b064a013400283768057000400f86850c8a42d401984910a520dec34440118ac2000400f801108ea0ddc022804109221554294802b005e1a24019837a8057000402e8007041e489416d866f06b212f434a8062802311ac2919077092242d418f814d00561a12005c00b1cba0042005c00b0023000400f80110072011410684748023000400f804124ce0e7c23a400b80220104291800700e2000400f800b014600fc01b80f50025002e2be8001003e0d6c047820d009a149434286070096002a008c52308d60064000801f000e00e40478045041a013411f800b026a015c342833500460b6c1cd8011045610ec6a1808b029a1cb40a340578afa0d6c303804b831e13cc0ec83f717f2220a01cc001000e083c10290b5045604e2015c0e3244a0d4200cc001003e001c0248039044a012c6b48007032e089401580010092004c028823f08d608140c2842306160c7c04f8019021e09c41a880e3010e067a025c0070002012401c822500a2007c0158013047e08140cb8071170a012c2e2802e809711ac0c282c900961a3c0d3835700c1012e0c2831f035e040414e8420809301140208205044e04e201cc1850002007c003842300720814113831100ae04e201cc001003e0134005820d0002007c5c2847508d6013411f8185000e065c12e85cb0b9217140178685216a2fb40b140338642146200fc5a30b3a1a1200ccb85092100062be80008023148c631839b00710016095838a8003007c1608281000e00040ee8049049602bc00282650032168c85a81a50aaa053c006801103b612bc046812b02b6141c25e852900661a3c35f40198496001c00f836100020014057822b045e01240ee8281041e1a0c0229235009609241b4808700d602f400c806f0066017a037c4ad010501ae115818706720b64238812480970124003824b041e06842b58567015e011400f8361000200141178265045607740c3806f05820a0402581690671012e28286e309ee13f42788683041e10fc0358263097a40bc360804b06d20ffc27984c90aca0554903882b1332054c525406b8a0a13dc27e84f10d060da405e805b00be40bc36b406585c20bb2002c007049602bc024800103ba061c037801f069601ac0d28475041e01cc0458079045208b4334864f00ca050427f8e91009615a46d7800480f30004003824b015e012400f806b08ea169c2b381a5041e07740c3836105820d2c140868300f201ec112806500fa021c13a829f04e501f61798169029101ee003801f04960124057806b034a083c23a85a7048209e413d828f0c82021c03e4079830e14e403c824100f61cec24384fd04c6018203cc53903ba061c112872900ca01d61cd84bc80e7007c1b4406b869601141078675026d012600f833d06d60a54000806f06c20b041a58281000e092c1b481df03ba01cc0c385230092083c01f8675004a01e40498137016a08ac025806a8093092c0ef8187216a1a0c03a8095044e08ac0248080812b01d412590b50d06022c23581df030e01dc16480950b9a12cc0f380e50b61025629181dd03be33040438d7881030204237824881071cec1bd40778d6a41da03ac24b216a1a0c0ef807500ee1c9c1be907680eb077c0c3822700ea0b24024c5cd009216c203bc4f7049611ac0ef8187048201dc164839b033d01de0c380758ae20022039c187042e08b411783e50282197c334864f0bb6083c748804b026a36bc1c987fe80030004003808280a3008c1bf82048003092c03a823d000e0814011837f003e0a0483b80070046181c1028197000201cc037801f069610fc1ad86751d2201dc29d85390a6e014203bc37f08d6007c140807680eb001c102802306fe11ac000806f003e0d84160828100ea02540c484df11ae021c138848520ee09d4470869b0a9e237204ac007004619d40038073003e0a040cb8023040a168c1bf8361000201d41188095017201bc05a860705820d6c04980971dd23d9476982011e1d025e21f8050812b01fc04f815d011b0da405e4075804619d47de9009201631347c24001800e01d412580230cea000203ac00700ea020e125865f004501d6166824b000e007c1b080230cea3e647b98fa5189a3e8a037c01f06c20d2c003806f0c8e1a040e1406f8496007c1b0834b000e01bc003801f06960d8403a8079040601f60038197003e02bc0c282c105020e6c03b84bd00f7215c13c4079839a035a03bc5a7030a0e6c91a819f04b901d6003801f05020d2c160836106d2080c05781850cea083c0ba839b097a046442b800504f21c940e04073841a100c052406f833634bc64a81cf174500d601a820480a313cc0c7850d0a8620b4402837907e6291c26d8a4a803f0144125801f000e011c1bb8431041d007e00f8e1080a7140c09682f6803f148c125857d00a22f6c00385a708fe013400984910576023422180d7014604ac2268675026e007c11582270a62191c0254051800e092c057404d808a0e42023c045041a0dc201fc019062100e6144831080430af412282e100ed001e0038e990b56011c0098021000e3a642d58047002608fc0c184231c4e01bc188839b023900860c1806d061604241c54007808e060c2938007004201b410683108043) (ReplayFast.packedGroup 6 0x1c00780130a1e10cc17e802f110620ac41690510faa38dc0948028805f000428791850add00a619b84951c66008e17086e7087a431a009c001000e004c441882f104e20ac8288451001e00142be8023024214a401480a922da04bc88c80271c660e8c34d90450a0603bc05384a502fa10dc5ed4029a26a00bc1258028805f2b648ca8ae68053048419a82fd0eb6143407e90dd230a296c5bb8245010a19440148455075a065417b4029a1ba023c1d7831f0692019c0bc4023800e001417e80130a1a003c01191850799008e2be814f011e008c1218245009e0b141ba4023910620dc3f2833320c60d22009c001002644d44aa801f0029004e0008005002646540484013800215ba007c001000a003c0098023005215ba011c001226a15bc8fe8b6080270b0c002400f800e0014161800108660c043ad800f0023300c0158b4c801f00041a18090800b000400284c9001e008c601852309a21af489a802f067e03f416290dd07320bc4009806d063e0042017ce110d36001c032832f05d9008e00080050992001c2b28541105a38dc00782f905fe0bec011802f05da00b44f9402f8002001c007800505f20bfc125812105ce0cd418489dd13320b140198451048a0af47d786691f55008e003897f13ce0e344d7400f800a1324003800f05c205cc19782bd0d361a8c7088990801f000400284c9000e003c70891350d3622f44ed80150a1a220c2fd882f079a209c951809b1369003e00084c9000e15942a085fb106e1f9406a899905ce265a002c001000a27c44ec800705ce27bc0078883105a38dc28690c70856008a007c2f9071a0c1a002c00705fe00044ec888310564234002800f13de45f42468023800e1544463400f8002001c4ec888310564234228850d117204842949135028a137416a83e105ba278c0c8821508c61a6c23a86d50af2003a002c0010e3215f41bd913513c6130400389d9110620bc3fd882b211a114428688b90496064410a92430e3e0b1436084990c6a093c00289950046003e00090dd058a03f429480870afa05f400791c300b204cc1884029800247fc146400b800215f442540078afa001c005400f8a6e0dbc1b484d305220ac432183f50051001e0008007091e11440078c0306823444415882f211a209c1b1802f068a43ec18282e706460a2c1e4402f8002001c0078c030682123c2288d111056423401783630a1200c419182e7060a1bb4361871b0c6a00ce07e82c503de26a486e8447080e0aa40a584a7238500c60008007001e300c1a0848f08a23444415908d105a38dc01783630bbe14b42be86e70e1a0b5c75a817d059e43e41c691a1067500be00082f9000e123c228800f18060d04688882f104e20ac84684c106c6468418282e7063a0adc1a291510791003e000848f08a21434015800908be18d432783d502ae10948c58304800f0004125857d000e0c5c007849a800f14348c2824b0afa001c19d800f0701001e173864f0012300c0558007110620ac82891e301520b1c016c31d071900ae328800880532ae4164402380d2048a005c00b06a5007e0008b610152276a005c00108f6007415c40078002092c0a78129001e126c1c1853f110613244168e4f253611e41d08085013a014c12640018496000410680068003000421c802c800f105421c8007041d002612580058002001c0028009001601040248646801700040048685000a007c0038197001615c401185cb0b9206a40158087005204f41a38ad1006900a604380010012007c002800b0ae2001c0cb8023035200ac2e485cb02c600a2015c00708e211ac22c8050804715d4000801f000e2f44323830f0822008c342802f0aea007c2be802a805f10bc0b6402b8b621a22011c10d0c8a0e72005c00100121a14002801f000e065c0058bd10c8e0c3c011803b021a0e74235841104ee02aa011c01f00460a5c36782690591008e00f83db05921b5c58082690e522aba00cc01305e9002e00080090d0a10e400f8475002608fc0038197030a01dc1644009800a000400f8007032e002c00c802b0a4a11d4009846b005e00240c282c907b600c425a83ef095217fc0ee866f004500c623580870425002616d8325000e065c5ce851f0cde0cd401182c90012077401884bd0b621a3c290919a80632e7425d8031008500be00c8001003e00ac00982b08057001c2c04019800a0004003804500820124107866f0a3d002e266800b000a000400f800700320ac433785730025006629284e68017001c0008005003e2404266800b203211d4024851e8017000400f8007001613340cb82c90cde083c15086b5198d002e0c3833500a219bc80c40058032002c11d8001000a1a1485a8269000e065c00f802f0d0a04840158688805f12bc143402b8afa0dea002c005041a000400f8b85000e065c0058269054211ac02682db064a1ad416485c1010e01d2008c423062100160028019001608ec0ee824104d2000400f8007032e004401780330a460dac01f8025006e12cc0159076806f11ac02f84f9071500ce16d8001003e001c10783ad086a02f4006843908e900be003820f0002007c017843906ed00be000801f0032002c120823b03ba0014008800704d2065c29181db20ee1244281802b017a10d42e1825c805711ac02d805f244a0c841de86e08023129419284d106ee)) (q (ReplayFast.packedGroup 4 0x14a40be83d700360e5c15586c502c209fa002ce5d0afa102c251916305f203e40b483d102b2053c294803d07ae0c0c08182aa80070014000800d000e15f400189d716b604a417083a70016092c162802109e5000e000800f003a001c37d857d02520bf417083d916de092c328802b1806131c001836909a613cc21d82450709000e2be835d089e0d9417483b1063609141bd86750cf61c6400182190655003e0008515000e15f44f4800f040e11ac6018e110a46134435e869b05c2431c440888b211a1f94658825113da26c407e82c507322c241788018801f00042be89e90d46001c170890711161f9436684f2801b15f4007800d13da27a4000857d000e0bfc65888990fca0354279400d8002003c2be85130002001c09485330afa44d42b684c71792125c376846900160cfc16290dd09e609142098b5b0a22345412983d316de004400680170ca20bda008c52902420c7c25f83110496093a007c0010afa0b9c2894005801e00441738005000e004c441882b20a20bf486f802d000e220c41b87e515ca03541ba401380020b9c002800712aa007c097801501220004173834310a62b2a008c001000a001c219801305fa03c43ad80110121004e0038005110620b471b882b0faa4144219850f02520bf419b84951c66437c011400f800a) (q (ReplayFast.packedGroup 3 0x116c0ac8529022e0ad405581f3000a2dfc2be800b0abe098409880b117b603fc2cd82ae800b00040028e5d0afa091452a8a57149a28ec559921b072d002e72e81590a5200142be800b15660dea005c57d08120c54526400996fe05a4844814e800f000c1e88169029e00f45bf807f1cba056429480ab00aa009406d80f90842323c8b1857d04b21274130824b156608dc115819702ce0dec00482c91da63a8449f8089081e1e643c180e71d5d00162be82b9000a001c0be8c8e800f00042be82b91cba102c23d8b7f02d205640a78529011e0f5c22080bb085900160008e5d0afa102c23d916305f205a415a8159000a) (ReplayFast.packedGroup 1 0x8005000e05f4229800316fe05a42be802701762f6a002c003000e00240be824b000239740b4814f008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32362 : (runProg 6 (evenMask 217) (s32362,get4 s32362 0) p32362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h64 h76 h78 h84 h87 h90 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s32362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3660,(R Z7795 u64 64),(R u1 Z3 1)⟩,⟨Z1140,(R (R Z5322 u22 22) u84 84),Z1140,Z1140⟩,⟨Z1979,Z6120,Z1979,Z1979⟩,⟨(R u113 Z2725 113),(R Z6769 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1362,(R Z5479 u22 22),Z1362,Z1362⟩,⟨Z2202,(R Z6276 u16 16),Z2202,Z2202⟩,⟨(R u120 Z2886 120),(R Z7056 u16 16),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4487,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1578,Z5766,Z1578,Z1578⟩,⟨(R u109 Z2325 109),Z6420,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),(R Z7334 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4708,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,(R Z5860 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z6576,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3415,Z7457,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1183 87),(R Z5376 u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2012,Z6160,Z2012,Z2012⟩,⟨(R u120 Z2772 120),Z6801,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z292,(R Z4194 u22 22),Z292,Z292⟩,⟨Z1399,(R (R Z5500 u22 22) u124 124),Z1399,Z1399⟩,⟨(R u107 Z2226 107),Z6316,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2952,Z7158,Z2952,Z2952⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4570,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨(R u87 Z1618 87),Z5788,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2361 109),Z6452,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3236 u64 64),(R Z7353 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(R Z5214 u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1858,Z5980,Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z6612,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,Z7608,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1199 87),(R Z5396 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2050,(R Z6202 u74 74),Z2050,Z2050⟩,⟨(R u120 Z2815 120),Z6851,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u8 Z356 8),Z4252,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1437 u12 12) u26 26),Z5678,(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u43 Z2243 43),(R Z6348 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,(R Z7295 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z717 78),Z4604,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1672,Z5810,Z1672,Z1672⟩,⟨(R (R Z2458 u16 16) u64 64),Z6494,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3294,(R Z7370 u16 16),Z3294,Z3294⟩⟩,⟨⟨Z998,Z5272,Z998,Z998⟩,⟨Z1881,Z6018,Z1881,Z1881⟩,⟨(R u113 Z2603 113),Z6666,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3555,Z7668,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1337 90),(R Z5448 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u120 Z2087 120),(R Z6242 u16 16),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2870 120),(R Z6918 u16 16),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4306 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1523 29),Z5700,(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u45 Z2306 45),Z6384,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3078 u64 64),(R Z7314 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z773,(R Z4662 u124 124),Z773,Z773⟩,⟨Z1746,(R Z5835 u124 124),Z1746,Z1746⟩,⟨(R u49 Z2499 49),Z6540,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3324,(R Z7388 u16 16),Z3324,Z3324⟩⟩,⟨⟨(R Z1093 u93 93),Z5298,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1930 109),Z6068,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2660 120),(R Z6715 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3616,(R Z7768 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R Z7811 u64 64),(R u1 Z12 1)⟩,⟨Z1144,(R Z5353 u84 84),Z1144,Z1144⟩,⟨Z1985,Z6132,Z1985,Z1985⟩,⟨(R Z2755 u56 56),(R Z6774 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,(R (R Z5485 u22 22) u124 124),Z1383,Z1383⟩,⟨(R Z2206 u74 74),(R Z6288 u16 16),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u120 Z2891 120),(R Z7062 u16 16),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u76 Z596 76),Z4496,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u29 Z1585 29),(R Z5771 u124 124),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2329,Z6428,Z2329,Z2329⟩,⟨Z3195,(R Z7338 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5196 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),(R Z5867 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z6584,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,Z7502,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1187 87),(R Z5381 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2020,(R (R Z6170 u16 16) u74 74),Z2020,Z2020⟩,⟨(R u120 Z2776 120),Z6820,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u8 Z302 8),Z4214,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1407,(R (R Z5507 u22 22) u124 124),Z1407,Z1407⟩,⟨(R u107 Z2230 107),Z6324,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2968 u26 26),(R (R Z7178 u16 16) u74 74),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4580 u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1627,Z5794,Z1627,Z1627⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6464,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3244,(R Z7357 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R u87 Z980 87),(R Z5220 u22 22),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1863,Z5992,Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6620,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,Z7643,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u87 Z1229 87),(R Z5401 u84 84),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u8 Z2056 8),(R Z6212 u74 74),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u120 Z2819 120),(R Z6862 u64 64),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4268 u84 84),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 (R u76 Z1451 76) 90),Z5682,(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u43 Z2248 43),Z6358,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3016 43),(R Z7300 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 Z721 78),Z4616,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1676,Z5817,Z1676,Z1676⟩,⟨Z2481,Z6510,Z2481,Z2481⟩,⟨(R u120 Z3304 120),(R Z7374 u16 16),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z1002,Z5278,Z1002,Z1002⟩,⟨Z1885,Z6032,Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z6678,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3575,Z7701,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3847,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1344 90),(R Z5453 u22 22),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6250 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 Z2874 120),(R Z6923 u16 16),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4332 u22 22),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1558 90),Z5707,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2312 45),Z6394,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3117 45),(R (R Z7319 u16 16) u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z4672,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1756,(R Z5840 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z6548,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,(R (R Z7397 u16 16) u64 64),Z3328,Z3328⟩⟩,⟨⟨Z1126,(R Z5304 u124 124),Z1126,Z1126⟩,⟨Z1949,Z6084,Z1949,Z1949⟩,⟨(R u49 Z2682 49),(R Z6730 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3632,Z7777,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z7826 u64 64),(R u65 Z21 65)⟩,⟨(R u87 Z1175 87),(R Z5357 u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1990,Z6140,Z1990,Z1990⟩,⟨(R (R Z2760 u22 22) u56 56),Z6779,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R u8 Z251 8),Z3882,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1390,(R Z5489 u22 22),Z1390,Z1390⟩,⟨(R u43 Z2216 43),Z6298,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2924 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 Z609 76),Z4556,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1604,(R Z5776 u124 124),Z1604,Z1604⟩,⟨(R u45 Z2334 45),Z6436,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,(R Z7343 u16 16),Z3207,Z3207⟩⟩,⟨⟨(R Z906 u22 22),(R Z5202 u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1828 107),Z5960,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),Z6592,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,Z7526,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1191 87),(R (R Z5387 u84 84) u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2032,(R Z6182 u74 74),Z2032,Z2032⟩,⟨Z2780,(R Z6828 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z341,Z4228,Z341,Z341⟩,⟨Z1411,Z5665,Z1411,Z1411⟩,⟨(R u107 Z2235 107),Z6332,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2978,(R Z7229 u74 74),Z2978,Z2978⟩⟩,⟨⟨(R u109 Z657 109),Z4588,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5800,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6476,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3255,(R Z7362 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z990,Z5253,Z990,Z990⟩,⟨Z1870,Z6002,Z1870,Z1870⟩,⟨(R u49 Z2577 49),Z6630,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3522,Z7652,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,(R Z5406 u84 84),Z1254,Z1254⟩,⟨(R u8 Z2064 8),(R Z6220 u74 74),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u120 (R u87 Z2823 87) 120),Z6871,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4288 u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u29 Z1471 29),(R Z5690 u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6368,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u107 Z3042 107),(R Z7304 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4632,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5822,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2485,Z6522,Z2485,Z2485⟩,⟨(R Z3313 u124 124),(R Z7378 u16 16),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z1006,Z5283,Z1006,Z1006⟩,⟨Z1889,Z6048,Z1889,Z1889⟩,⟨Z2637,Z6690,Z2637,Z2637⟩,⟨Z3583,Z7737,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3859,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 (R Z1354 u74 74) 90),(R Z5467 u22 22),(R u90 (R Z1354 u74 74) 90),(R u90 (R Z1354 u74 74) 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6258 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u120 Z2878 120),(R Z6981 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4350 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5756,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2316 109),Z6402,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3137 109),(R Z7323 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u76 Z810 76),Z4688,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1771,Z5845,Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z6558,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,(R Z7410 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z1131,(R Z5311 u124 124),Z1131,Z1131⟩,⟨Z1962,(R Z6100 u64 64),Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z6742,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3639,Z7782,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1179 87),(R Z5362 u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1994,Z6150,Z1994,Z1994⟩,⟨Z2768,Z6788,Z2768,Z2768⟩⟩,⟨⟨(R u78 Z282 78),Z3886,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1394,(R Z5494 u22 22),Z1394,Z1394⟩,⟨(R u43 Z2222 43),Z6306,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,Z7131,Z2942,Z2942⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4564,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1608,Z5781,Z1608,Z1608⟩,⟨(R u109 Z2357 109),Z6444,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,(R Z7348 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z932 u84 84),(R Z5207 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1849,Z5972,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z6599 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,(R Z7577 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1195 87),(R Z5391 u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2046,(R Z6190 u74 74),Z2046,Z2046⟩,⟨(R (R Z2809 u23 23) u56 56),Z6843,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4242 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1420,Z5670,Z1420,Z1420⟩,⟨(R u107 Z2239 107),Z6340,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2990 90),(R (R Z7264 u64 64) u74 74),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 Z705 78),Z4600,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1655,Z5805,Z1655,Z1655⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6486,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3262,(R Z7366 u16 16),Z3262,Z3262⟩⟩,⟨⟨Z994,Z5268,Z994,Z994⟩,⟨Z1876,Z6008,Z1876,Z1876⟩,⟨(R u49 Z2588 49),Z6646,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3546,Z7656,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1290 90),(R Z5411 u84 84),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u120 Z2078 120),(R Z6234 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u87 Z2833 87),(R Z6885 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4295 u84 84),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1489 29),(R Z5695 u124 124),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u45 Z2298 45),Z6376,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3067,(R Z7309 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z750,Z4646,Z750,Z750⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5827,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6532 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3320,(R Z7383 u16 16),Z3320,Z3320⟩⟩,⟨⟨Z1042,(R Z5289 u124 124),Z1042,Z1042⟩,⟨(R u45 Z1899 45),Z6058,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2651 u56 56),Z6702,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3602,Z7749,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3863,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 (R Z1358 u74 74) 90),(R Z5472 u22 22),(R u90 (R Z1358 u74 74) 90),(R u90 (R Z1358 u74 74) 90)⟩,⟨Z2176,(R Z6266 u16 16),Z2176,Z2176⟩,⟨(R u120 Z2882 120),(R Z7008 u64 64),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4474,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1572,Z5761,Z1572,Z1572⟩,⟨(R u109 Z2321 109),Z6412,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3153 u93 93),(R Z7328 u16 16),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u76 Z822 76),Z4703,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1779,Z5852,Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R Z6568 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3395,Z7429,Z3395,Z3395⟩⟩,⟨⟨Z1135,(R (R Z5318 u22 22) u84 84),Z1135,Z1135⟩,⟨Z1967,Z6112,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z6765 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3652,(R Z7790 u64 64),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R Z7796 u64 64),(R u1 Z4 1)⟩,⟨Z1141,(R (R (R Z5324 u22 22) u84 84) u124 124),Z1141,Z1141⟩,⟨Z1981,Z6124,Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R Z6770 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1365,(R Z5480 u22 22),Z1365,Z1365⟩,⟨(R Z2203 u74 74),(R Z6280 u16 16),(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R u120 Z2888 120),(R Z7057 u16 16),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4488,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1579,Z5767,Z1579,Z1579⟩,⟨(R u109 Z2326 109),Z6422,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3182 u64 64),(R Z7335 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4724 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),(R Z5861 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,Z6578,Z2522,Z2522⟩,⟨Z3417,(R Z7460 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1184 87),(R Z5377 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2015,Z6162,Z2015,Z2015⟩,⟨(R u120 Z2773 120),(R Z6805 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4196 u22 22),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1400,(R Z5501 u22 22),Z1400,Z1400⟩,⟨(R u107 Z2227 107),Z6318,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2958,(R Z7162 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z618,Z4571,Z618,Z618⟩,⟨(R Z1621 u93 93),Z5789,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6456,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3237,(R Z7354 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z960,(R Z5216 u22 22),Z960,Z960⟩,⟨Z1859,Z5982,Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z6614,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,(R Z7626 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,(R Z5397 u84 84),Z1201,Z1201⟩,⟨Z2051,(R Z6204 u74 74),Z2051,Z2051⟩,⟨(R u120 Z2816 120),Z6852,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4265 u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1440 90),Z5679,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2244 43),Z6350,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3005 43),(R Z7297 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 (R Z718 u74 74) 78),(R Z4610 u124 124),(R u78 (R Z718 u74 74) 78),(R u78 (R Z718 u74 74) 78)⟩,⟨Z1673,(R Z5814 u124 124),Z1673,Z1673⟩,⟨(R (R Z2459 u16 16) u64 64),Z6496,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u120 Z3298 120),(R Z7371 u16 16),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z999,(R Z5274 u124 124),Z999,Z999⟩,⟨Z1882,Z6020,Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R Z6670 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3557,(R Z7672 u64 64),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1338 90),(R Z5449 u22 22),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u120 Z2089 120),(R Z6244 u16 16),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2871 120),(R Z6919 u16 16),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4308 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5701,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2309 45),Z6386,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,(R Z7315 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z774,(R Z4664 u124 124),Z774,Z774⟩,⟨Z1749,(R Z5836 u124 124),Z1749,Z1749⟩,⟨(R u49 Z2500 49),Z6542,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3325,(R Z7389 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z1122,(R Z5300 u124 124),Z1122,Z1122⟩,⟨(R u109 Z1931 109),Z6070,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2666 120),Z6719,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3618,Z7772,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R Z7816 u64 64),(R u1 Z18 1)⟩,⟨Z1145,(R Z5354 u84 84),Z1145,Z1145⟩,⟨Z1987,Z6134,Z1987,Z1987⟩,⟨(R (R Z2756 u22 22) u56 56),(R Z6775 u16 16),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1385,(R Z5486 u22 22),Z1385,Z1385⟩,⟨(R u43 Z2212 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u120 Z2892 120),(R Z7063 u16 16),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4504 u124 124),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u29 Z1588 29),Z5772,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2330 45),Z6430,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3202,(R Z7339 u16 16),Z3202,Z3202⟩⟩,⟨⟨Z883,(R Z5198 u84 84),Z883,Z883⟩,⟨(R u107 Z1818 107),Z5868,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),Z6586,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,Z7503,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1188 87),(R Z5382 u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2021,(R Z6174 u74 74),Z2021,Z2021⟩,⟨Z2777,Z6822,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z305 8),Z4216,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1408,(R Z5508 u22 22),Z1408,Z1408⟩,⟨(R u107 Z2232 107),Z6326,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2970 u26 26),(R (R Z7179 u16 16) u74 74),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4582,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1630,Z5796,Z1630,Z1630⟩,⟨Z2382,Z6466,Z2382,Z2382⟩,⟨Z3246,(R Z7358 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z981 87),(R Z5221 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1864,Z5994,Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z6624,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3517,Z7646,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u120 (R u87 Z1231 87) 120),(R Z5402 u84 84),(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨(R u8 Z2058 8),(R Z6214 u74 74),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u120 (R u87 Z2820 87) 120),Z6863,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4274 u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1467 29),Z5685,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u43 Z2250 43),Z6362,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3018 43),(R Z7301 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 (R Z722 u74 74) 78),Z4620,(R u78 (R Z722 u74 74) 78),(R u78 (R Z722 u74 74) 78)⟩,⟨Z1677,Z5818,Z1677,Z1677⟩,⟨Z2482,Z6514,Z2482,Z2482⟩,⟨(R u120 Z3305 120),(R Z7375 u16 16),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z1003,Z5279,Z1003,Z1003⟩,⟨Z1886,(R Z6036 u74 74),Z1886,Z1886⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3578,(R Z7704 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3848,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u90 Z1346 90),(R Z5464 u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6252 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u120 Z2875 120),(R Z6926 u16 16),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4336 u22 22),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u78 Z1559 78),Z5753,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2313 109),Z6396,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3119 45),(R Z7320 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u78 Z806 78),Z4674,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1768,Z5841,Z1768,Z1768⟩,⟨(R u113 Z2508 113),Z6550,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,Z7399,Z3341,Z3341⟩⟩,⟨⟨Z1127,Z5305,Z1127,Z1127⟩,⟨Z1955,Z6088,Z1955,Z1955⟩,⟨(R u49 Z2686 49),(R Z6732 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3633,Z7778,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1176 87),(R Z5358 u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1991,Z6142,Z1991,Z1991⟩,⟨(R u120 Z2762 120),Z6781,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u8 Z260 8),Z3883,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1391,(R (R Z5491 u22 22) u124 124),Z1391,Z1391⟩,⟨(R u43 Z2217 43),Z6300,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2928 113),Z7109,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z610 76),Z4558,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1605,Z5777,Z1605,Z1605⟩,⟨(R u45 Z2335 45),Z6438,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,(R Z7344 u16 16),Z3208,Z3208⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5203 u84 84),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u107 Z1830 107),(R Z5962 u74 74),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),Z6594,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,Z7535,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1192 87),(R Z5388 u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2038,(R Z6184 u74 74),Z2038,Z2038⟩,⟨Z2785,Z6833,Z2785,Z2785⟩⟩,⟨⟨(R u87 Z342 87),Z4232,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1412,Z5666,Z1412,Z1412⟩,⟨(R u107 Z2236 107),Z6334,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2979 90),(R (R Z7237 u64 64) u74 74),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u109 Z659 109),Z4589,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5801,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6478,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3258,(R Z7363 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z991,(R Z5255 u124 124),Z991,Z991⟩,⟨Z1873,Z6005,Z1873,Z1873⟩,⟨(R u49 Z2578 49),Z6632,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3524,Z7653,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1278 u26 26),(R Z5407 u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2067 8),(R Z6222 u74 74),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2827,Z6872,Z2827,Z2827⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4292 u84 84),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1474 29),Z5691,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u107 Z2273 107),Z6370,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3044 107),(R (R Z7306 u16 16) u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4640 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5823,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2486,Z6524,Z2486,Z2486⟩,⟨Z3317,(R Z7379 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z1007,Z5284,Z1007,Z1007⟩,⟨Z1890,Z6050,Z1890,Z1890⟩,⟨Z2648,Z6694,Z2648,Z2648⟩,⟨Z3585,(R Z7740 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z194,Z3860,Z194,Z194⟩,⟨(R u90 Z1355 90),(R Z5468 u22 22),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2155,(R Z6260 u16 16),Z2155,Z2155⟩,⟨(R u120 Z2879 120),(R Z6991 u64 64),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4352 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1563 90),(R Z5758 u124 124),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2317 109),Z6404,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3139 109),(R Z7324 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z4692,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1772,Z5846,Z1772,Z1772⟩,⟨(R u113 Z2513 113),Z6562,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3378,(R Z7422 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z1132,Z5312,Z1132,Z1132⟩,⟨Z1964,(R Z6102 u74 74),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R Z6747 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3641,Z7783,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1180 87),(R Z5373 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1995,Z6152,Z1995,Z1995⟩,⟨Z2769,(R Z6792 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z283,Z3966,Z283,Z283⟩,⟨Z1395,(R (R Z5496 u22 22) u124 124),Z1395,Z1395⟩,⟨(R u43 Z2223 43),Z6310,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,Z7139,Z2946,Z2946⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4566,(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u87 Z1615 87),Z5782,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2358 109),(R Z6446 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3232 u64 64),(R Z7349 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z936,(R Z5210 u22 22),Z936,Z936⟩,⟨Z1850,Z5974,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z6600 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,Z7584,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1196 87),(R Z5392 u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2047,(R Z6194 u74 74),Z2047,Z2047⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6847 u64 64),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4244 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1422,Z5671,Z1422,Z1422⟩,⟨(R u107 Z2240 107),Z6342,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2991 90),(R (R Z7277 u64 64) u74 74),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 Z711 78),Z4601,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1661,Z5806,Z1661,Z1661⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6488,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3263,(R Z7367 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z995,Z5269,Z995,Z995⟩,⟨Z1877,Z6010,Z1877,Z1877⟩,⟨(R u49 Z2590 49),Z6654,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3547,(R Z7659 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1306 u93 93),(R (R Z5416 u84 84) u124 124),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2080,(R Z6236 u16 16),Z2080,Z2080⟩,⟨(R u120 Z2867 120),Z6889,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z406,(R Z4296 u84 84),Z406,Z406⟩,⟨(R u29 Z1490 29),Z5696,(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u45 Z2299 45),Z6378,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3073 u64 64),(R Z7310 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z755,Z4648,Z755,Z755⟩,⟨Z1731,(R Z5829 u124 124),Z1731,Z1731⟩,⟨(R u49 Z2493 49),Z6534,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3321,(R Z7384 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5290,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1918 109),Z6060,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2652,(R Z6708 u64 64),Z2652,Z2652⟩,⟨Z3613,Z7750,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3864,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 (R Z1359 u74 74) 90),(R Z5473 u22 22),(R u90 (R Z1359 u74 74) 90),(R u90 (R Z1359 u74 74) 90)⟩,⟨Z2177,(R Z6269 u16 16),Z2177,Z2177⟩,⟨(R u120 Z2883 120),(R Z7015 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4476,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u29 Z1573 29),Z5762,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2322 109),Z6414,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R (R Z7331 u16 16) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4705,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,(R Z5854 u124 124),Z1780,Z1780⟩,⟨(R u113 Z2518 113),Z6570,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3399,(R Z7433 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z1137,(R (R Z5319 u22 22) u84 84),Z1137,Z1137⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R Z6766 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3654,Z7791,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,Z7797,(R u1 Z8 1)⟩,⟨Z1142,(R (R Z5325 u22 22) u84 84),Z1142,Z1142⟩,⟨Z1982,Z6126,Z1982,Z1982⟩,⟨Z2731,(R Z6771 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1371,(R Z5482 u22 22),Z1371,Z1371⟩,⟨(R Z2204 u74 74),(R Z6282 u16 16),(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R u120 Z2889 120),(R Z7058 u16 16),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4492,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1582,Z5768,Z1582,Z1582⟩,⟨(R u109 Z2327 109),Z6424,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3185,(R Z7336 u16 16),Z3185,Z3185⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4728 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1792 43),Z5862,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2523 49),Z6580,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3418,(R Z7467 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1185 87),(R (R Z5379 u84 84) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2017,(R Z6166 u64 64),Z2017,Z2017⟩,⟨(R u120 Z2774 120),Z6812,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4206,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1401,(R Z5502 u22 22),Z1401,Z1401⟩,⟨(R u107 Z2228 107),Z6320,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2960,(R (R Z7174 u16 16) u74 74),Z2960,Z2960⟩⟩,⟨⟨(R u45 Z631 45),Z4572,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1625,Z5790,Z1625,Z1625⟩,⟨(R u109 Z2363 109),Z6458,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3238,(R Z7355 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R Z962 u23 23),(R Z5217 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1860,Z5984,Z1860,Z1860⟩,⟨(R u113 Z2555 113),Z6616,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3503,(R Z7631 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1218 8),(R Z5398 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2053 8),(R Z6208 u74 74),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z6855 u64 64),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4266 u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 (R u76 Z1442 76) 90),Z5680,(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u43 Z2245 43),Z6352,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3009 43),(R Z7298 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 (R Z719 u74 74) 78),(R Z4612 u124 124),(R u78 (R Z719 u74 74) 78),(R u78 (R Z719 u74 74) 78)⟩,⟨Z1674,(R Z5815 u124 124),Z1674,Z1674⟩,⟨(R (R Z2460 u16 16) u64 64),Z6498,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u120 Z3299 120),(R Z7372 u16 16),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z1000,Z5275,Z1000,Z1000⟩,⟨Z1883,Z6022,Z1883,Z1883⟩,⟨(R u113 Z2605 113),Z6674,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3559,Z7673,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z139,Z3842,Z139,Z139⟩,⟨(R u90 Z1340 90),(R (R Z5451 u22 22) u124 124),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u120 Z2092 120),(R Z6246 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2872 120),(R Z6920 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4312 u84 84),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u90 Z1556 90),(R Z5705 u124 124),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2310 45),Z6390,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3108 45),(R Z7316 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z775,Z4668,Z775,Z775⟩,⟨Z1754,Z5837,Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z6544,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3326,(R (R Z7391 u16 16) u64 64),Z3326,Z3326⟩⟩,⟨⟨Z1124,Z5301,Z1124,Z1124⟩,⟨Z1939,Z6072,Z1939,Z1939⟩,⟨(R (R Z2678 u84 84) u124 124),Z6722,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3619,(R Z7775 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,Z7818,(R u65 Z19 65)⟩,⟨Z1146,(R Z5355 u84 84),Z1146,Z1146⟩,⟨Z1988,Z6136,Z1988,Z1988⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z6777 u16 16),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨Z1387,(R Z5487 u22 22),Z1387,Z1387⟩,⟨(R u43 Z2213 43),Z6294,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R Z7064 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u76 Z599 76),Z4512,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1591,Z5773,Z1591,Z1591⟩,⟨(R u45 Z2331 45),Z6432,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3205,(R Z7340 u16 16),Z3205,Z3205⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z5200 u84 84),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u107 Z1819 107),(R Z5872 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),Z6588,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,Z7507,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1189 87),(R Z5383 u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2025,(R Z6178 u74 74),Z2025,Z2025⟩,⟨Z2778,Z6823,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z309 8),Z4220,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1409,Z5663,Z1409,Z1409⟩,⟨(R u107 Z2233 107),Z6328,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2971 u26 26),(R (R Z7180 u16 16) u74 74),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4584,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1636,Z5797,Z1636,Z1636⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6468,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3250,(R Z7359 u16 16),Z3250,Z3250⟩⟩,⟨⟨Z982,Z5248,Z982,Z982⟩,⟨Z1866,Z5996,Z1866,Z1866⟩,⟨Z2575,(R Z6626 u64 64),Z2575,Z2575⟩,⟨Z3519,Z7647,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u120 (R u87 Z1236 87) 120),(R Z5403 u84 84),(R u120 (R u87 Z1236 87) 120),(R u120 (R u87 Z1236 87) 120)⟩,⟨Z2060,(R Z6216 u74 74),Z2060,Z2060⟩,⟨(R u120 Z2821 120),Z6869,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4276 u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1468 29),Z5686,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u107 Z2269 107),Z6364,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3037 107),(R Z7302 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 (R Z723 u74 74) 78),Z4626,(R u78 (R Z723 u74 74) 78),(R u78 (R Z723 u74 74) 78)⟩,⟨Z1678,(R Z5820 u124 124),Z1678,Z1678⟩,⟨Z2483,Z6516,Z2483,Z2483⟩,⟨Z3306,(R (R Z7376 u16 16) u64 64),Z3306,Z3306⟩⟩,⟨⟨Z1004,Z5280,Z1004,Z1004⟩,⟨Z1887,(R Z6040 u16 16),Z1887,Z1887⟩,⟨Z2626,Z6682,Z2626,Z2626⟩,⟨Z3581,Z7708,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3854,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u90 Z1348 90),(R Z5465 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6254 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u120 Z2876 120),Z6973,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(R Z4346 u22 22),(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1560,Z5754,Z1560,Z1560⟩,⟨(R u109 Z2314 109),(R Z6398 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7321 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u78 Z807 78),Z4676,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1769,Z5842,Z1769,Z1769⟩,⟨(R u113 Z2509 113),Z6552,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,Z7401,Z3357,Z3357⟩⟩,⟨⟨Z1128,Z5306,Z1128,Z1128⟩,⟨Z1956,Z6092,Z1956,Z1956⟩,⟨(R u49 Z2687 49),Z6736,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3635,Z7779,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1177 87),(R (R Z5360 u84 84) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1992,Z6144,Z1992,Z1992⟩,⟨(R u120 Z2763 120),Z6783,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3884,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1392,(R Z5492 u22 22),Z1392,Z1392⟩,⟨(R u43 Z2218 43),Z6302,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2934 113),Z7112,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z611 76),Z4560,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u87 Z1606 87),Z5778,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2337 45),Z6440,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,(R Z7345 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z5205 u84 84) u124 124),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1837,(R Z5964 u74 74),Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R Z6597 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,(R Z7538 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1193 87),(R Z5389 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2043,(R Z6186 u74 74),Z2043,Z2043⟩,⟨Z2787,(R Z6838 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z343 87),Z4234,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1413,Z5667,Z1413,Z1413⟩,⟨(R u107 Z2237 107),Z6336,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2982 90),(R (R Z7256 u64 64) u74 74),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z699 78),Z4592,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5802,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6480,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3260,(R Z7364 u16 16),Z3260,Z3260⟩⟩,⟨⟨Z992,Z5256,Z992,Z992⟩,⟨Z1874,Z6006,Z1874,Z1874⟩,⟨(R u49 Z2579 49),Z6634,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3525,Z7654,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1283 90),(R (R Z5409 u84 84) u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2076,(R Z6226 u74 74),Z2076,Z2076⟩,⟨Z2830,(R Z6873 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4293 u84 84),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u29 Z1475 29),Z5692,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6372,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u107 Z3045 107),(R Z7307 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4642,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5825 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),Z6526,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,(R Z7380 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z1008,Z5286,Z1008,Z1008⟩,⟨(R u45 Z1892 45),Z6052,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2649 u56 56),(R Z6698 u64 64),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3589,(R Z7747 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 (R Z1356 u74 74) 90),(R (R Z5470 u22 22) u124 124),(R u90 (R Z1356 u74 74) 90),(R u90 (R Z1356 u74 74) 90)⟩,⟨Z2174,(R Z6262 u16 16),Z2174,Z2174⟩,⟨(R u120 Z2880 120),Z7003,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4359 u22 22) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5759,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2319 109),Z6406,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3143 109),(R Z7326 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(R Z4700 u124 124),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1775,(R Z5850 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2514 113),Z6564,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3380,Z7424,Z3380,Z3380⟩⟩,⟨⟨Z1133,(R (R Z5315 u22 22) u84 84),Z1133,Z1133⟩,⟨Z1965,(R Z6108 u16 16),Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R Z6758 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3644,(R Z7786 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1181 87),(R Z5374 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1996,Z6154,Z1996,Z1996⟩,⟨Z2770,Z6794,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z290 78),(R Z4191 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1397,(R Z5497 u22 22),Z1397,Z1397⟩,⟨(R u43 Z2224 43),Z6312,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2947,Z7141,Z2947,Z2947⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4568,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u87 Z1616 87),(R Z5786 u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6448 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3234 u64 64),(R Z7350 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),(R Z5212 u22 22),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1853,Z5976,Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z6604,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,Z7601,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1197 87),(R (R Z5394 u84 84) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2048,(R Z6196 u74 74),Z2048,Z2048⟩,⟨(R (R Z2811 u23 23) u56 56),Z6849,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z348 u72 72),Z4246,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1431,Z5674,Z1431,Z1431⟩,⟨(R u107 Z2241 107),Z6344,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2992 90),(R Z7293 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z712 78),Z4602,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1667,(R Z5808 u124 124),Z1667,Z1667⟩,⟨Z2435,(R Z6490 u64 64),Z2435,Z2435⟩,⟨(R u120 Z3292 120),(R Z7368 u16 16),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z996,Z5270,Z996,Z996⟩,⟨Z1878,Z6012,Z1878,Z1878⟩,⟨(R u49 Z2591 49),Z6658,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3551,(R Z7666 u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1334 90),(R Z5417 u84 84),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u120 Z2081 120),(R Z6238 u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2868 120),Z6895,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4302 u84 84) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1492 29),Z5697,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u45 Z2300 45),Z6380,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3075 u64 64),(R Z7311 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z758,Z4652,Z758,Z758⟩,⟨Z1742,Z5830,Z1742,Z1742⟩,⟨(R u49 Z2495 49),Z6536,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3322,(R Z7385 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u87 Z1071 87),Z5291,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1924 109),Z6064,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2653 u56 56),(R Z6712 u64 64),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3614,Z7751,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1360,(R Z5475 u22 22),Z1360,Z1360⟩,⟨Z2178,(R Z6272 u16 16),Z2178,Z2178⟩,⟨(R u120 Z2884 120),(R Z7053 u16 16),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4484,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u29 Z1575 29),Z5763,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2323 109),Z6416,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3176,(R Z7332 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4706,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,Z5855,Z1781,Z1781⟩,⟨(R u113 Z2519 113),Z6572,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3412,Z7448,Z3412,Z3412⟩⟩,⟨⟨Z1138,(R (R Z5320 u22 22) u84 84),Z1138,Z1138⟩,⟨Z1973,Z6116,Z1973,Z1973⟩,⟨(R u113 Z2719 113),(R Z6767 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3656,Z7792,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R Z7807 u64 64),(R u1 Z9 1)⟩,⟨Z1143,(R (R Z5326 u22 22) u84 84),Z1143,Z1143⟩,⟨Z1984,Z6130,Z1984,Z1984⟩,⟨Z2734,(R Z6773 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1377,(R Z5483 u22 22),Z1377,Z1377⟩,⟨(R Z2205 u74 74),(R Z6286 u16 16),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R u120 Z2890 120),(R Z7059 u16 16),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4494,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1584 29),Z5769,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2328 109),Z6426,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3186,(R Z7337 u16 16),Z3186,Z3186⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5193 u22 22) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1807,(R Z5866 u124 124),Z1807,Z1807⟩,⟨(R u49 Z2524 49),Z6582,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z7482 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨(R u87 Z1186 87),(R Z5380 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2018,(R Z6168 u64 64),Z2018,Z2018⟩,⟨(R u120 Z2775 120),Z6819,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z300,Z4208,Z300,Z300⟩,⟨Z1404,(R (R Z5506 u22 22) u124 124),Z1404,Z1404⟩,⟨(R u107 Z2229 107),Z6322,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2963,(R (R Z7176 u16 16) u74 74),Z2963,Z2963⟩⟩,⟨⟨(R u45 Z633 45),(R Z4578 u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1626,Z5791,Z1626,Z1626⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6460,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3241,(R Z7356 u16 16),Z3241,Z3241⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z5219 u22 22) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1862,Z5990,Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z6618,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R Z7642 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R Z5400 u84 84) u124 124),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z2054,(R Z6210 u74 74),Z2054,Z2054⟩,⟨(R u120 Z2818 120),Z6857,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4267 u84 84),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u76 Z1445 76),Z5681,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u43 Z2247 43),Z6356,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3011 43),(R Z7299 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 (R Z720 u74 74) 78),Z4614,(R u78 (R Z720 u74 74) 78),(R u78 (R Z720 u74 74) 78)⟩,⟨Z1675,Z5816,Z1675,Z1675⟩,⟨Z2475,Z6506,Z2475,Z2475⟩,⟨Z3300,(R Z7373 u16 16),Z3300,Z3300⟩⟩,⟨⟨Z1001,Z5276,Z1001,Z1001⟩,⟨Z1884,(R Z6028 u64 64),Z1884,Z1884⟩,⟨(R u113 Z2614 113),Z6676,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,(R Z7687 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3843,Z141,Z141⟩,⟨(R u90 Z1342 90),(R Z5452 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2097 u72 72),(R Z6248 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u120 Z2873 120),(R Z6921 u16 16),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R Z4330 u22 22),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5706 u124 124),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 Z2311 45),Z6392,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7317 u16 16),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z776,Z4669,Z776,Z776⟩,⟨Z1755,Z5838,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6546,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,(R (R Z7396 u16 16) u64 64),Z3327,Z3327⟩⟩,⟨⟨Z1125,Z5302,Z1125,Z1125⟩,⟨Z1943,Z6080,Z1943,Z1943⟩,⟨Z2681,Z6725,Z2681,Z2681⟩,⟨Z3620,Z7776,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,Z7825,(R u65 Z20 65)⟩,⟨Z1147,(R Z5356 u84 84),Z1147,Z1147⟩,⟨Z1989,Z6138,Z1989,Z1989⟩,⟨(R Z2759 u22 22),(R (R Z6778 u16 16) u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1388,(R Z5488 u22 22),Z1388,Z1388⟩,⟨(R u43 Z2214 43),Z6296,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),(R Z7066 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z608 76),Z4554,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u87 Z1603 87),Z5774,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2332 45),Z6434,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3206,(R (R Z7342 u16 16) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z5201 u84 84),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u107 Z1827 107),Z5958,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),Z6590,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,(R Z7511 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1190 87),(R Z5385 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2026,(R Z6180 u74 74),Z2026,Z2026⟩,⟨Z2779,Z6824,Z2779,Z2779⟩⟩,⟨⟨(R u87 Z340 87),Z4224,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1410,Z5664,Z1410,Z1410⟩,⟨(R u107 Z2234 107),Z6330,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2972 u26 26),(R (R (R Z7187 u16 16) u64 64) u74 74),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4586,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5799 u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6474,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3252,(R (R Z7361 u16 16) u64 64),Z3252,Z3252⟩⟩,⟨⟨(R Z986 u84 84),Z5252,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1867,Z6000,Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R Z6628 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3521,(R Z7651 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u120 Z1242 120),(R (R Z5405 u84 84) u124 124),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u8 Z2062 8),(R Z6218 u74 74),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6870,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4282 u84 84),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u29 Z1469 29),Z5687,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u107 Z2270 107),Z6366,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3041 107),(R Z7303 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z724,Z4628,Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5821,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2484,Z6518,Z2484,Z2484⟩,⟨(R u120 Z3310 120),(R Z7377 u16 16),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z1005,(R Z5282 u124 124),Z1005,Z1005⟩,⟨Z1888,Z6044,Z1888,Z1888⟩,⟨Z2628,(R Z6688 u64 64),Z2628,Z2628⟩,⟨Z3582,Z7733,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3858,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u90 Z1351 90),(R Z5466 u22 22),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6256 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u120 Z2877 120),Z6976,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z512,(R Z4348 u22 22),Z512,Z512⟩,⟨(R u78 Z1561 78),Z5755,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2315 109),(R Z6400 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3134 109),(R Z7322 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u76 Z809 76),(R Z4684 u124 124),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1770,(R Z5844 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z6554,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3372,Z7406,Z3372,Z3372⟩⟩,⟨⟨Z1129,(R Z5310 u124 124),Z1129,Z1129⟩,⟨Z1959,Z6096,Z1959,Z1959⟩,⟨(R u49 Z2688 49),Z6739,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3637,(R Z7781 u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1178 87),(R Z5361 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1993,Z6148,Z1993,Z1993⟩,⟨(R u120 Z2764 120),Z6787,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u78 Z281 78),Z3885,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1393,(R Z5493 u22 22),Z1393,Z1393⟩,⟨(R u43 Z2221 43),Z6304,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2937 113),(R Z7117 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4562,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u87 Z1607 87),(R Z5780 u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2356 109),Z6442,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3210,(R Z7347 u16 16),Z3210,Z3210⟩⟩,⟨⟨(R u90 Z927 90),(R Z5206 u84 84),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1843,Z5970,Z1843,Z1843⟩,⟨(R u49 Z2532 49),(R Z6598 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,(R Z7560 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1194 87),(R Z5390 u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2044,(R Z6188 u74 74),Z2044,Z2044⟩,⟨(R Z2808 u56 56),Z6842,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z344,Z4236,Z344,Z344⟩,⟨Z1418,(R Z5669 u124 124),Z1418,Z1418⟩,⟨(R u107 Z2238 107),Z6338,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2989,(R Z7261 u74 74),Z2989,Z2989⟩⟩,⟨⟨(R u78 Z700 78),Z4594,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1654,(R Z5804 u124 124),Z1654,Z1654⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6484,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3261,(R Z7365 u16 16),Z3261,Z3261⟩⟩,⟨⟨Z993,Z5257,Z993,Z993⟩,⟨Z1875,Z6007,Z1875,Z1875⟩,⟨(R u49 Z2587 49),Z6638,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3545,Z7655,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1284 90),(R Z5410 u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2077,(R (R Z6232 u64 64) u74 74),Z2077,Z2077⟩,⟨(R u87 Z2831 87),(R Z6877 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4294 u84 84),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1477 29),Z5693,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6374,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3047 u124 124),(R Z7308 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4644,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5826,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6530 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3319,(R (R Z7382 u16 16) u64 64),Z3319,Z3319⟩⟩,⟨⟨Z1009,Z5287,Z1009,Z1009⟩,⟨(R u45 Z1898 45),Z6056,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2650 u56 56),(R Z6700 u64 64),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3601,Z7748,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3862,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 (R Z1357 u74 74) 90),(R Z5471 u22 22),(R u90 (R Z1357 u74 74) 90),(R u90 (R Z1357 u74 74) 90)⟩,⟨Z2175,(R Z6264 u16 16),Z2175,Z2175⟩,⟨(R u120 Z2881 120),Z7005,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4360 u22 22) u124 124),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u78 Z1565 78),Z5760,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2320 109),Z6410,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3145 109),(R Z7327 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 Z819 78),Z4701,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1778,(R Z5851 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R Z6566 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3392,Z7425,Z3392,Z3392⟩⟩,⟨⟨Z1134,(R (R Z5317 u22 22) u84 84),Z1134,Z1134⟩,⟨Z1966,Z6110,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z6764 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3649,Z7787,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1182 87),(R Z5375 u84 84),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2006,Z6158,Z2006,Z2006⟩,⟨(R u120 Z2771 120),Z6800,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4192 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1398,(R Z5498 u22 22),Z1398,Z1398⟩,⟨(R u43 Z2225 43),Z6314,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2949,(R Z7144 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u76 Z616 76),Z4569,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1617,(R Z5787 u124 124),Z1617,Z1617⟩,⟨(R u109 Z2360 109),Z6450,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3235 u64 64),(R (R Z7352 u16 16) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),(R Z5213 u22 22),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1856,Z5978,Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6608,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R Z7604 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1198 87),(R Z5395 u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2049,(R Z6198 u74 74),Z2049,Z2049⟩,⟨(R (R Z2812 u23 23) u56 56),Z6850,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u8 Z354 8),Z4248,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1434 u12 12) u26 26),Z5675,(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨Z2242,(R Z6346 u64 64),Z2242,Z2242⟩,⟨(R Z2993 u124 124),(R Z7294 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u78 Z713 78),Z4603,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1671,Z5809,Z1671,Z1671⟩,⟨(R Z2457 u16 16),(R Z6492 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3293,(R (R Z7369 u16 16) u64 64),Z3293,Z3293⟩⟩,⟨⟨Z997,Z5271,Z997,Z997⟩,⟨Z1879,Z6014,Z1879,Z1879⟩,⟨(R u113 Z2602 113),Z6664,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3553,Z7667,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1335 90),(R Z5444 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u120 Z2083 120),(R Z6240 u16 16),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2869 120),(R Z6900 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4304 u84 84) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1519,(R Z5699 u124 124),Z1519,Z1519⟩,⟨(R u45 Z2301 45),Z6382,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3077 u64 64),(R Z7313 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z772,Z4656,Z772,Z772⟩,⟨Z1744,Z5831,Z1744,Z1744⟩,⟨(R u49 Z2496 49),Z6538,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3323,(R (R Z7387 u16 16) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u87 Z1072 87),(R Z5295 u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1925 109),Z6066,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2654 u56 56),Z6713,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3615,(R Z7753 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1361,(R (R Z5478 u22 22) u124 124),Z1361,Z1361⟩,⟨Z2195,(R Z6274 u16 16),Z2195,Z2195⟩,⟨(R u120 Z2885 120),(R Z7055 u16 16),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4485,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1576 29),(R Z5765 u124 124),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2324 109),Z6418,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),(R Z7333 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4707,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,Z5856,Z1782,Z1782⟩,⟨(R u113 Z2520 113),Z6574,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3413,(R Z7452 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z1139,(R (R Z5321 u22 22) u84 84),Z1139,Z1139⟩,⟨Z1976,Z6118,Z1976,Z1976⟩,⟨(R u113 Z2720 113),(R Z6768 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3658,(R Z7793 u64 64),Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32362 ok32362)
