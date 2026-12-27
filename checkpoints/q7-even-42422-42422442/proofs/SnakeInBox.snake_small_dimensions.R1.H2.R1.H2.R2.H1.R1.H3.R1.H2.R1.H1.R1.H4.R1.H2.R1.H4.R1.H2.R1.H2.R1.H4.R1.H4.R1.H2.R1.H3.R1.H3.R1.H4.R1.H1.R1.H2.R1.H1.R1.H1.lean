import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s33327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 9445579739234849751088) (lf 57349)) (node (lf 6509764625) (lf 711652306692849688) (lf 6509764625) (lf 6509764625)) (node (lf 68723570860061) (lf 950350790370050062) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 9445471633052583362572) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869319544422404) (lf 3277117) (lf 1153055653616320620) (lf 79791760605869319544422404)) (node (lf 33538393350187) (lf 1135019264605519900) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893181639) (lf 950357389050527782) (lf 13893181639) (lf 13893181639)) (node (lf 16846282987) (lf 9445588727742406836238) (lf 16846282987) (lf 16846282987))) (node (node (lf 81604190059559036492267526) (lf 3342703) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189333009) (lf 116559775957036) (lf 26941189333009) (lf 26941189333009)) (node (lf 13893165199) (lf 1071979319478042684) (lf 13893165199) (lf 13893165199)) (node (lf 139104664576181) (lf 8781397866791225835556) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810731505810817156) (lf 1597486) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16443154581) (lf 138551887888456) (lf 16443154581) (lf 16443154581)) (node (lf 5973286937) (lf 9445471630853560107016) (lf 5973286937) (lf 5973286937)) (node (lf 141304224719037) (lf 8560090982201348735014) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597579) (lf 3162407) (lf 8781496953679609561138) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 139648178307096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 138551150149804) (lf 1153037512614084622) (lf 138551150149804) (lf 138551150149804)) (node (lf 7852597349) (lf 765688909715030028) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3293515) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723173) (lf 10603577374) (lf 59927477723173) (lf 59927477723173)) (node (lf 15638012103) (lf 950356289807319082) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 6936723450620822208532) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450128) (lf 13825065006) (lf 1450128) (lf 1450128)) (node (lf 1745107) (lf 116011630952516) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 792723701618835492) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159239) (lf 14228414548) (lf 12282159239) (lf 12282159239)) (node (lf 12282388647) (lf 17046683744) (lf 12282388647) (lf 12282388647)) (node (lf 1810643) (lf 6936768480020026228744) (lf 1810643) (lf 1810643)) (node (lf 141304358985919) (lf 9002893904764476096550) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10000343173) (lf 3506477) (lf 9445588753031174275132) (lf 10000343173)) (node (lf 1035927981061849222) (lf 138546786926620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105015844192414) (lf 1071979316793688084) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892455) (lf 7231970430594467725324) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (node (lf 846773498580123812) (lf 11543085096) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893214411) (lf 950362887279837232) (lf 13893214411) (lf 13893214411)) (node (lf 62129856946281) (lf 9002803822876323872788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11879456911) (lf 10939924496) (lf 11879456911) (lf 11879456911)) (node (lf 8929043885775664726162) (lf 109963242962996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 1099009165123027054) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153056760913527000) (lf 855774096402137124) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10671579283) (lf 684626310076760080) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399019) (lf 950356287525617672) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321749) (lf 9002857859474782650376) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 8781442906086034505770) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3375413) (lf 9445777905315035807806) (lf 10134560903)) (node (lf 32438747488267) (lf 12214255644) (lf 32438747488267) (lf 32438747488267)) (node (lf 117111747322053) (lf 950367284521107492) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243881) (lf 6936714440123032567822) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112709673787531) (lf 3162467) (lf 112709673787531) (lf 112709673787531)) (node (lf 25841409253391) (lf 786472) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980237) (lf 950367285460631602) (lf 13758980237) (lf 13758980237)) (node (lf 8255348851) (lf 9445615752638705991700) (lf 8255348851) (lf 8255348851))) (node (node (lf 46732801122323) (lf 116561319460892) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025196665124454420) (lf 12214599734) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728711) (lf 6936615357632695353352) (lf 1728711) (lf 1728711)) (node (lf 9372081034555501134010) (lf 8560054953404329705510) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 87421577519247) (lf 94567664025616) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911211163) (lf 1004392886252634124) (lf 105015911211163) (lf 105015911211163)) (node (lf 1040479) (lf 6493920523659648335884) (lf 1040479) (lf 1040479)) (node (lf 3244301) (lf 1098971775352274986) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 9445588746434104508464) (lf 77978150488493595035746308)) (node (lf 352291) (lf 94568200896536) (lf 352291) (lf 352291)) (node (lf 68723570745373) (lf 1004399483456716814) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876131) (lf 6936723446222775697420) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499207) (lf 3547567) (lf 110510650499207) (lf 110510650499207)) (node (lf 24741897609229) (lf 7516979228) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165191) (lf 950363986120392742) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 6272631656766815633428) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431691) (lf 3457393) (lf 113809185431691) (lf 113809185431691)) (node (lf 62125695672361) (lf 139649520484396) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405532684431) (lf 1153037515701092412) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443547861) (lf 6567806592340562624548) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087049461892) (lf 13087703092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322458773) (lf 138552156323916) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777865) (lf 6936723444023752441864) (lf 1777865) (lf 1777865)) (node (lf 1153060609606975676) (lf 7010609516003201613862) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1089541) (lf 3326247) (lf 855781792983531570) (lf 1089541)) (node (lf 1026919682631049378) (lf 86864103194652) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 69823216705591) (lf 950350790772703252) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315693637) (lf 6936768482219049484300) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3490125) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238059478307602444) (lf 6863008537417445982238) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012101) (lf 1004406082405629994) (lf 15638012101) (lf 15638012101)) (node (lf 62129856700463) (lf 9002758786880050085908) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175854089) (lf 3359103) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439150206995) (lf 16912449582) (lf 32439150206995) (lf 32439150206995)) (node (lf 1744981) (lf 1153044113307729988) (lf 1744981) (lf 1744981)) (node (lf 16577896681) (lf 7010564478907416199204) (lf 16577896681) (lf 16577896681))) (node (node (lf 84122774184073) (lf 786499) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292311) (lf 954876378217087054) (lf 12819292311) (lf 12819292311)) (node (lf 1827027) (lf 8781442887394336833544) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106334) (lf 9003056034351061729318) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074117765) (lf 3506479) (lf 9445615774628938547260) (lf 11074117765)) (node (lf 26940786663433) (lf 918828887084204060) (lf 26940786663433) (lf 26940786663433)) (node (lf 139650796011678) (lf 950350791846445092) (lf 139650796011678) (lf 139650796011678)) (node (lf 7986798631) (lf 9445579719443640451084) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957921293) (lf 3359067) (lf 24740957921293) (lf 24740957921293)) (node (lf 846773498580074636) (lf 139646432821288) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634004080183119200394) (lf 1044951123838697520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856913457) (lf 801722104780570644) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456905) (lf 878301993096364056) (lf 11879456905) (lf 11879456905)) (node (lf 33538661834789) (lf 12080382004) (lf 33538661834789) (lf 33538661834789)) (node (lf 974937) (lf 1153055659991761012) (lf 974937) (lf 974937)) (node (lf 8389615675) (lf 1044925280752042020) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 810727101253779472) (lf 12550627467) (lf 12550627467)) (node (lf 94902964506261946789871642) (lf 950363984107126792) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241820749) (lf 9445588724443871952904) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 801734199408476202) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 1044942872938086468) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 954865381221548060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377247941) (lf 122606553235492) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960349040680) (lf 9445480641351349747726) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 112711552868493) (lf 3178857) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049810447) (lf 954873077803057192) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738445) (lf 1098994319501459506) (lf 14832738445) (lf 14832738445)) (node (lf 16577880243) (lf 9445777882225291624468) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509573) (lf 138551552344092) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170901) (lf 109963645616186) (lf 12148170901) (lf 12148170901)) (node (lf 2023647) (lf 6936642379230459625480) (lf 2023647) (lf 2023647)) (node (lf 70926889558077) (lf 6567833615037838524454) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 999903581552459926) (lf 100065222246416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7010609527555859234970) (lf 950362884863918092) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826975) (lf 666609717912698892) (lf 1826975) (lf 1826975)) (node (lf 3162383) (lf 7010564485504485965872) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 9003056039848619868208) (lf 1335429)) (node (lf 1400995) (lf 102264782405656) (lf 1400995) (lf 1400995)) (node (lf 11658900734476825231388) (lf 950363984509779982) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1990891) (lf 9002758782482003574796) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3260741) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964941) (lf 139646433361948) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 1044957720237375526) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 7010501419716539875348) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124955783) (lf 3277173) (lf 113810124955783) (lf 113810124955783)) (node (lf 11216124826914795126824) (lf 837769590141796398) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 13893181585) (lf 1044951124778221630) (lf 13893181585) (lf 13893181585)) (node (lf 139104664330421) (lf 765702103854563364) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10268893331) (lf 12483584058) (lf 10268893331) (lf 10268893331)) (node (lf 30239992635415) (lf 13825343566) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007709) (lf 8781397851398063046664) (lf 1007709) (lf 1007709)) (node (lf 1153060609204125884) (lf 8781496947082539794470) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4630585349) (lf 3522857) (lf 9445615769131380408370) (lf 4630585349)) (node (lf 30239724216359) (lf 3087335452) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638307647519) (lf 950357387842568212) (lf 34638307647519) (lf 34638307647519)) (node (lf 6778560549) (lf 8781442889593360089100) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 3457359) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059301) (lf 109961766567966) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638143177) (lf 1044951123436044330) (lf 15638143177) (lf 15638143177)) (node (lf 140203773485263) (lf 765693307761541140) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 92484965266054652776169490) (lf 116554675683374) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632852) (lf 1099005866588143720) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248985321) (lf 9445534696641506197540) (lf 17248985321) (lf 17248985321))) (node (node (lf 119307280490633) (lf 16912769148) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 1004379691844468744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 8560090965708674318344) (lf 1728715) (lf 1728715)) (node (lf 2105473) (lf 9445804913718660546598) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3244337) (lf 9445777904215524180028) (lf 13221798021)) (node (lf 57727649128485) (lf 112155286683676) (lf 57727649128485) (lf 57727649128485)) (node (lf 1614019) (lf 950356289404665892) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 9445615748240659480588) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060971) (lf 12214255656) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551661581) (lf 1071979318672736304) (lf 59928551661581) (lf 59928551661581)) (node (lf 70926084186161) (lf 8560136008302017871892) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10134659219) (lf 13087473688) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 7822338320538517733428) (lf 64324987412517) (lf 64324987412517)) (node (lf 581655) (lf 6493884492663606050824) (lf 581655) (lf 581655)) (node (lf 16980599027) (lf 1098968476817391652) (lf 16980599027) (lf 16980599027))) (node (node (lf 4093878293) (lf 918813493921284112) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559987) (lf 1044957718224109576) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241755165) (lf 1098953083654602760) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 846770195682263082) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 1098986069003436100) (lf 7305658333200028598407)) (node (lf 129204227498123) (lf 13825064988) (lf 129204227498123) (lf 129204227498123)) (node (lf 8412670172896167502018) (lf 1099000915631702052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108541542600) (lf 792711606990929934) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046280383705464964) (lf 3342697) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61027123585039) (lf 1144027563506122792) (lf 61027123585039) (lf 61027123585039)) (node (lf 12322920488879339946054) (lf 1004407183125233724) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727329415253) (lf 9445804903823055896596) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 83418980840614172431630340) (lf 98966985670696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 12483035194) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023575) (lf 6493992579054663139336) (lf 2023575) (lf 2023575)) (node (lf 114852675792889672658419772) (lf 8560081975002093977638) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2080612377) (lf 113259361976336) (lf 2080612377) (lf 2080612377)) (node (lf 9224218816401005428890) (lf 1044951121422778380) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 942181) (lf 6493992581253686394892) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 9002812845468741419056) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 9445804919216218685488) (lf 1335431)) (node (lf 29139809902597) (lf 116558433779736) (lf 29139809902597) (lf 29139809902597)) (node (lf 139100905971885) (lf 116008007073806) (lf 139100905971885) (lf 139100905971885)) (node (lf 1597603) (lf 6936741460621285212172) (lf 1597603) (lf 1597603))) (node (node (lf 900803497552822404) (lf 3408201) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538393350157) (lf 86867861372958) (lf 33538393350157) (lf 33538393350157)) (node (lf 12101532535098123534344) (lf 1071979318001647654) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 110016824881924623630630956) (lf 9002749779680795328532) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 927828394321764490) (lf 3187075) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879678096) (lf 1135009369000722478) (lf 11879678096) (lf 11879678096)) (node (lf 13826097296) (lf 1098994320306765886) (lf 13826097296) (lf 13826097296)) (node (lf 2023667) (lf 6936768495413189017636) (lf 2023667) (lf 2023667))) (node (node (lf 10671546515) (lf 13691543628) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503578646) (lf 138552693194836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 614427) (lf 6936741458422261956616) (lf 614427) (lf 614427)) (node (lf 115457138711704186097745982) (lf 8560145025396877279270) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 9445831941913494585394) (lf 2483200005)) (node (lf 100066766635142) (lf 112155286634524) (lf 100066766635142) (lf 100066766635142)) (node (lf 105015911309471) (lf 950367283447365652) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443547845) (lf 8560090967907697573900) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3391829) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 10603986974) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262138234951729288) (lf 1071979318270083114) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407344877774) (lf 7231916391796985692180) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 97316511015053) (lf 79169333723152) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816619602099) (lf 138546787516462) (lf 102816619602099) (lf 102816619602099)) (node (lf 134704470204565) (lf 134154579509356) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007257) (lf 8781496945983028166692) (lf 2007257) (lf 2007257))) (node (node (lf 1269787) (lf 954873085252239432) (lf 1269787) (lf 1269787)) (node (lf 1482905) (lf 1004392885984198664) (lf 1482905) (lf 1482905)) (node (lf 1663131) (lf 7231970428395444469768) (lf 1663131) (lf 1663131)) (node (lf 70926889525345) (lf 7010555475006696325162) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 9445804925813288452156) (lf 2617319431)) (node (lf 10920940892388331929608) (lf 138546786975772) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 46734412161093) (lf 950362886474530852) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 1152998479011610636) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017453136398098442) (lf 3473761) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 34637904994319) (lf 13422362664) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124504285601153036) (lf 846774592051052594) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13577380161132323242032) (lf 8560145015501272629268) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 12013756563) (lf 1335324) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299797) (lf 109963377180726) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827033) (lf 9445363544462503018504) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 6494019617145101828134) (lf 17114816747) (lf 17114816747))) (node (node (lf 85837127663780156267462668) (lf 711647908646338576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399648939) (lf 1153037512211431432) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353229) (lf 6493893502061884063756) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 9445588743135569625130) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134926082057) (lf 3440955) (lf 1153049056546488424) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 16912449564) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670172895966150788) (lf 1153044111160246308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742763) (lf 8560136005003482988558) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 100067101294636) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 1044957721713770556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 112434676543674628493180980) (lf 6936723459416915230756) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117108257235091) (lf 13087637548) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685058197) (lf 9298113878533520130106) (lf 12685058197) (lf 12685058197)) (node (lf 5973385289) (lf 8560027915313891016712) (lf 5973385289) (lf 5973385289)) (node (lf 141304224768245) (lf 9445525690541763067942) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 6509813777) (lf 138548129792016) (lf 6509813777) (lf 6509813777)) (node (lf 33539064504349) (lf 1153037512479866892) (lf 33539064504349) (lf 33539064504349)) (node (lf 843843) (lf 7231862344203410636812) (lf 843843) (lf 843843)) (node (lf 3375385) (lf 8560136023695180660784) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90119) (lf 3375389) (lf 8560145030894435418160) (lf 90119)) (node (lf 1297053187236364304) (lf 86871619387416) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 33538661785629) (lf 1004393985898496014) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925349) (lf 6272640659568023879692) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869320014209030) (lf 3309885) (lf 9445831974898843418734) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 113257214492700) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503794375) (lf 1004400584578973734) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 1044913186124136462) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370651179753903570950) (lf 3375473) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695688745) (lf 11543511084) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714383) (lf 1098994320172548156) (lf 16040714383) (lf 16040714383)) (node (lf 16980549861) (lf 9002758795676143108132) (lf 16980549861) (lf 16980549861))) (node (node (lf 954846693886673028) (lf 13087146030) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 116561923440716) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368585) (lf 6272640657369000624136) (lf 14564368585) (lf 14564368585)) (node (lf 141304224522429) (lf 801732000385220646) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335443) (lf 3211559) (lf 9002857882564526833714) (lf 1335443)) (node (lf 99517413499013) (lf 7822320290746845429784) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 1153044109683851278) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 9002776796880513089548) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3375437) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 954849988058660894) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 1004399485335765034) (lf 13490512009) (lf 13490512009)) (node (lf 62129856897071) (lf 7010510426915794632724) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1140973581) (lf 3441021) (lf 1140973581) (lf 1140973581)) (node (lf 11879678096) (lf 14227767342) (lf 11879678096) (lf 11879678096)) (node (lf 1728707) (lf 1071972722945146948) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 9002803831672416895012) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 14228676692) (lf 1253401) (lf 1253401)) (node (lf 12282388631) (lf 16912449648) (lf 12282388631) (lf 12282388631)) (node (lf 1810635) (lf 7010555456314998652936) (lf 1810635) (lf 1810635)) (node (lf 141304358887615) (lf 9445615762534310641702) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 8560172059089269456956) (lf 11074084997)) (node (lf 26940786663461) (lf 94561087356956) (lf 26940786663461) (lf 26940786663461)) (node (lf 139650796044470) (lf 1098994317488193556) (lf 139650796044470) (lf 139650796044470)) (node (lf 7449944167) (lf 8560136003903971360780) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888523) (lf 3359063) (lf 24740957888523) (lf 24740957888523)) (node (lf 792728653582860428) (lf 376872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772262603) (lf 1004406082808283184) (lf 15772262603) (lf 15772262603)) (node (lf 70926084202605) (lf 9445525680646158417940) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 97316510998665) (lf 9664225296) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929061900174174208146) (lf 112162266251316) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002017000365523092) (lf 1153052360651571310) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 9002866882067200196644) (lf 2056315) (lf 2056315))) (node (node (lf 10671579275) (lf 83572547584016) (lf 10671579275) (lf 10671579275)) (node (lf 33539064487979) (lf 1004399483054063624) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321741) (lf 9445579717244617195528) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 9002803834970951778346) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 1098982770468552766) (lf 11208302727)) (node (lf 58827831894059) (lf 100062001020956) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713432342661) (lf 1044951123033391140) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454227497) (lf 8560027918612425900046) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 112711552835723) (lf 3228003) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026049810471) (lf 917544) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 1044951123972915250) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852679219) (lf 1044916484659019796) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004497941) (lf 13087014940) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716799950764670996) (lf 12214730806) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2023635) (lf 8559928836122088685576) (lf 2023635) (lf 2023635)) (node (lf 2072701) (lf 765703203366191142) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 9664053264) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528610987) (lf 950350790235832332) (lf 138001528610987) (lf 138001528610987)) (node (lf 778271) (lf 6936642381429482881036) (lf 778271) (lf 778271)) (node (lf 3260685) (lf 1153014971686027306) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 882802291236175920) (lf 1106053)) (node (lf 417827) (lf 10200924184) (lf 417827) (lf 417827)) (node (lf 11658617006051033448476) (lf 950357387439915022) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1925351) (lf 7010510422517748121612) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370119) (lf 3178821) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 138546787385372) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503777927) (lf 1004407181648838694) (lf 15503777927) (lf 15503777927)) (node (lf 1126030764498567338) (lf 6493992585651732906004) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 87420906365063) (lf 3482023) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695672337) (lf 7527172396562072010796) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092016033906830) (lf 1153024867290570812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547829) (lf 6936741473815424745508) (lf 16443547829) (lf 16443547829))) (node (node (lf 954862087250813060) (lf 12214255651) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 139651667968076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564270233) (lf 7010510420318724866056) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345000124) (lf 7231970444888118886438) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3375401) (lf 9002866889763781591090) (lf 872488965)) (node (lf 1026915284114751620) (lf 86864505847836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 34638576082975) (lf 1004393986301149204) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315693605) (lf 7231916387398939181068) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3359055) (lf 5033287691) (lf 5033287691)) (node (lf 97318390292645) (lf 100066161770526) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490495625) (lf 950363986388828202) (lf 13490495625) (lf 13490495625)) (node (lf 69826438094895) (lf 9445480644649884631060) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3288473615) (lf 3383707) (lf 3288473615) (lf 3288473615)) (node (lf 63225878454323) (lf 17046683694) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327403610181) (lf 127557509677160) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023669) (lf 8560090981101837107236) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 1597536) (lf 10268893333) (lf 10268893333)) (node (lf 12282290327) (lf 9371900865823608832078) (lf 12282290327) (lf 12282290327)) (node (lf 1827019) (lf 9002803816279254106120) (lf 1827019) (lf 1827019)) (node (lf 9445881521099733975230) (lf 9445777892120896274470) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221601413) (lf 3522863) (lf 1044938474891575356) (lf 13221601413)) (node (lf 57727649128487) (lf 954857684640038940) (lf 57727649128487) (lf 57727649128487)) (node (lf 1144019321196298398) (lf 1004393987374891044) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6912794663) (lf 855760902262603788) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 3391835) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189349415) (lf 12080021544) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 1044957720908464176) (lf 1679437) (lf 1679437)) (node (lf 70926084202545) (lf 9002812830075578630164) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 792713258540826760) (lf 10200834072) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 33538661834773) (lf 12080513076) (lf 33538661834773) (lf 33538661834773)) (node (lf 729111) (lf 5239505895649074839560) (lf 729111) (lf 729111)) (node (lf 8523833403) (lf 8781695104366632828964) (lf 8523833403) (lf 8523833403))) (node (node (lf 837756402512576650) (lf 819734300642738192) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550665770) (lf 1004407179635572744) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369941) (lf 8781695088973470040072) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 9445534699940041080874) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 8781695121958818873412) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 102261024309276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 117111747289221) (lf 1071972720797663268) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807456308923179341512744) (lf 6494019603950962294798) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835717) (lf 3211625) (lf 112711552835717) (lf 112711552835717)) (node (lf 34637770711055) (lf 954875276826345512) (lf 34637770711055) (lf 34637770711055)) (node (lf 990904631520952460) (lf 1153037515030003762) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315699) (lf 1071938082557493268) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801187861) (lf 10940039198) (lf 46732801187861) (lf 46732801187861)) (node (lf 16443154611) (lf 112162668904506) (lf 16443154611) (lf 16443154611)) (node (lf 1826967) (lf 8559955857719852957704) (lf 1826967) (lf 1826967)) (node (lf 70926889492541) (lf 6936768496512700645414) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 999903581552459918) (lf 102264245534736) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224227824150620029098) (lf 950363984375562252) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695256) (lf 9445399575458545303564) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3244303) (lf 8560090987698906873904) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 9445777897618454413360) (lf 1597573)) (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (node (lf 103916399665325) (lf 1004407180038225934) (lf 103916399665325) (lf 103916399665325)) (node (lf 1925315) (lf 9445480640251838119948) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 3293509) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350181) (lf 819741997224230942) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259970569) (lf 116009617686566) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 7231862348601457147924) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 711647915559436422) (lf 3309941) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91882494582086001678942224) (lf 12214255662) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13758963857) (lf 1044957721847988286) (lf 13758963857) (lf 13758963857)) (node (lf 9298262528114529304756) (lf 9002776810074652622884) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671562903) (lf 13087752250) (lf 10671562903) (lf 10671562903)) (node (lf 34638307581975) (lf 139651802185806) (lf 34638307581975) (lf 34638307581975)) (node (lf 761883) (lf 9002758780282980319240) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 9002857875967457067046) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1044932977333436466) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 100059182333980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216672815) (lf 950362885400789012) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443580645) (lf 9002803818478277361676) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3490127) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 112160789856286) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270217) (lf 116009886122026) (lf 14564270217) (lf 14564270217)) (node (lf 140203773452495) (lf 9445498659048394145812) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473609) (lf 3506559) (lf 3288473609) (lf 3288473609)) (node (lf 92487031319406406334308386) (lf 116555749425198) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 119311307415701) (lf 1153049062116687976) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248985305) (lf 7010609514903689986084) (lf 17248985305) (lf 17248985305))) (node (node (lf 14563877013) (lf 16913031292) (lf 14563877013) (lf 14563877013)) (node (lf 12282405017) (lf 950337595827666952) (lf 12282405017) (lf 12282405017)) (node (lf 2056403) (lf 9002812823478508863496) (lf 2056403) (lf 2056403)) (node (lf 70927023841393) (lf 9445831935316424818726) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 7231862348606289805445) (lf 3309873) (lf 1071960072790048828) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 116553870065692) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 1004399484933111844) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1044912086612508684) (lf 15638257831) (lf 15638257831))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994343) (lf 100062001020968) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124504285601153092) (lf 1098994319367241776) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 70926084153393) (lf 846758101054357524) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10403094675) (lf 4496670748) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 9298113875234985246772) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 6936606350433440595976) (lf 974871) (lf 974871)) (node (lf 16980599019) (lf 1153011673151143972) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093878285) (lf 79171279880208) (lf 4093878285) (lf 4093878285)) (node (lf 105016045559979) (lf 116007604420616) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369885) (lf 1152996279988355080) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 8781496949281563050026) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3522871) (lf 1153029265337188420) (lf 1122313)) (node (lf 837764100167843978) (lf 14227767324) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7822338331541218279556) (lf 1153011673150939172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 9445525677347623534606) (lf 1925227) (lf 1925227))) (node (node (lf 918828891648401546) (lf 3178861) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 91277957943850287122169894) (lf 139646433361960) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322848423038629232654) (lf 950367286131720252) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727329169461) (lf 9445831925420820168724) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 1335336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573477) (lf 12483166266) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002143725928598) (lf 6567779555349635563528) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 114852675792889672658288700) (lf 792724801130463270) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2080612369) (lf 116557896908816) (lf 2080612369) (lf 2080612369)) (node (lf 9224227823600260169882) (lf 116007872856076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827459) (lf 6567779557548658819084) (lf 827459) (lf 827459)) (node (lf 3227925) (lf 9445534703238575964208) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 9445831940813982957616) (lf 1597575)) (node (lf 55528894308389) (lf 10201333784) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916332548268) (lf 1071972719321268238) (lf 103916332548268) (lf 103916332548268)) (node (lf 8929278100447367282850) (lf 7010528436916257636364) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803498022609030) (lf 3424585) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59927477755949) (lf 94568603549726) (lf 59927477755949) (lf 59927477755949)) (node (lf 12101532535098123517960) (lf 1098994318696153126) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 110016382146554406048989228) (lf 9445471637450629873684) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 927828394321764486) (lf 3219847) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1450156) (lf 1144016568389681198) (lf 1450156) (lf 1450156)) (node (lf 13826064528) (lf 1099000917376532542) (lf 13826064528) (lf 13826064528)) (node (lf 2089207) (lf 7010555471708161441828) (lf 2089207) (lf 2089207))) (node (node (lf 12282159251) (lf 13691805772) (lf 12282159251) (lf 12282159251)) (node (lf 11437512780695877238806) (lf 139652204838996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007643) (lf 7010528434717234380808) (lf 1007643) (lf 1007643)) (node (lf 115457138711701987074490430) (lf 855775195913764902) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 7231979464182001549372) (lf 4630683653)) (node (lf 126456052375714) (lf 116553870016540) (lf 126456052375714) (lf 126456052375714)) (node (lf 140200551866551) (lf 1044951121959649300) (lf 140200551866551) (lf 140200551866551)) (node (lf 16443547813) (lf 801717706734059532) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3424597) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511117) (lf 10604118046) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 1098994318964588586) (lf 1663051) (lf 1663051)) (node (lf 139654017663182) (lf 8560081965106489327636) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 9731956877) (lf 107212047613968) (lf 9731956877) (lf 9731956877)) (node (lf 102816485367955) (lf 1144052852273938478) (lf 102816485367955) (lf 102816485367955)) (node (lf 9003002018649834406084) (lf 134155384815724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105577) (lf 9002857874867945439268) (lf 2105577) (lf 2105577))) (node (node (lf 2080612379) (lf 1135017070347386952) (lf 2080612379) (lf 2080612379)) (node (lf 12215287960) (lf 950350789967396872) (lf 12215287960) (lf 12215287960)) (node (lf 2056347) (lf 8560136001704948105224) (lf 2056347) (lf 2056347)) (node (lf 17249067261) (lf 7231916403891613597738) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2617368583) (lf 3227955) (lf 9445831947411052724284) (lf 2617368583)) (node (lf 10920940892388331913224) (lf 139646432821276) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 97926681079912863791333380) (lf 1004406082002976804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 9445804899425009385484) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136196747268) (lf 3490145) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 61027123601455) (lf 13690830888) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939107644646129676) (lf 950362887414054962) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577380161132323209264) (lf 9002866873271107174420) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 7748434236364146507923) (lf 548892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 112162400469046) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 6051171642093026263048) (lf 1777863) (lf 1777863)) (node (lf 17114816699) (lf 6567806593440074252326) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 86871082516496) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 1153044109281198088) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297895628) (lf 9445372553860781031436) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326217) (lf 882798992701292586) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79790579942186610048679940) (lf 3506491) (lf 9445831971600308535400) (lf 79790579942186610048679940)) (node (lf 1053944578863022218) (lf 17046683676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1630279) (lf 950352991003951142) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 846754802519474190) (lf 7449960523) (lf 7449960523))) (node (node (lf 43433863553039) (lf 3342701) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189365801) (lf 102266124582956) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714443) (lf 116011094081596) (lf 16040714443) (lf 16040714443)) (node (lf 16980549875) (lf 7010510435711887654948) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108257235077) (lf 107214597963822) (lf 117108257235077) (lf 117108257235077)) (node (lf 16443220149) (lf 116561655005256) (lf 16443220149) (lf 16443220149)) (node (lf 5973385241) (lf 738665112927502344) (lf 5973385241) (lf 5973385241)) (node (lf 141304224768189) (lf 6936777503711955402790) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1946361873) (lf 139647641436176) (lf 1946361873) (lf 1946361873)) (node (lf 68723570860085) (lf 1153044109549633548) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 8560027917512914272268) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 846773494217146416) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155655) (lf 3391773) (lf 855780693471903792) (lf 155655)) (node (lf 303139) (lf 10200875032) (lf 303139) (lf 303139)) (node (lf 68723570810925) (lf 950352989393338382) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990885) (lf 6494001588452941152268) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209028) (lf 3326269) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926672416811) (lf 1144027563506122780) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490512007) (lf 950362886608748582) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 9445777878926756741134) (lf 16040943787) (lf 16040943787))) (node (node (lf 81605370723237347941498886) (lf 3408241) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688721) (lf 11543642156) (lf 62125695688721) (lf 62125695688721)) (node (lf 113813078204559) (lf 1099000917242314812) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549845) (lf 9445480653445977653284) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087250813074) (lf 138546787147822) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460773) (lf 13690994764) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777877) (lf 6494001586253917896712) (lf 1777877) (lf 1777877)) (node (lf 139104664395965) (lf 9002812839971183280166) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597587) (lf 3227943) (lf 9445579740334361378866) (lf 1597587)) (node (lf 125906229502117) (lf 900803494800850968) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576148527) (lf 950349691261059092) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047258149) (lf 9445498654650347634700) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033271307) (lf 3391821) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723149) (lf 1144001175226794014) (lf 59927477723149) (lf 59927477723149)) (node (lf 128106595147913) (lf 950357389318963242) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574799) (lf 8560036929110215540756) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175854093) (lf 3473789) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 786478) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 1098994320709419076) (lf 1990867) (lf 1990867)) (node (lf 17114783927) (lf 9445525689442251440164) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677893641) (lf 786467) (lf 1677893641) (lf 1677893641)) (node (lf 16577388723) (lf 17046683760) (lf 16577388723) (lf 16577388723)) (node (lf 2056413) (lf 8560081958509419560968) (lf 2056413) (lf 2056413)) (node (lf 140204578824383) (lf 1044926380263669798) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221568645) (lf 3440943) (lf 882808888305942588) (lf 13221568645)) (node (lf 22542605918217) (lf 810742494416699420) (lf 22542605918217) (lf 22542605918217)) (node (lf 1144019321196298398) (lf 1153037513016737812) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7047274535) (lf 846753703007846412) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 3424599) (lf 42333143932939) (lf 42333143932939)) (node (lf 846773498580123788) (lf 113254932529192) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13758980235) (lf 1004407182319927344) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946225) (lf 6936777493816350752788) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731940489) (lf 13087408144) (lf 9731940489) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 113261777895476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729171) (lf 1153052361456877678) (lf 729171) (lf 729171)) (node (lf 8523849851) (lf 9445588739837034741796) (lf 8523849851) (lf 8523849851))) (node (node (lf 12550660251) (lf 684626315713904656) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 950357387037261832) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389402717) (lf 8560145008904202862600) (lf 8389402717) (lf 8389402717)) (node (lf 3252619) (lf 9445525692740786323498) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3506485) (lf 1153025966802305086) (lf 13355786375)) (node (lf 90067113590792198824411146) (lf 12482723868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125908377215173) (lf 1044957720103157796) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129453998121) (lf 6936723447322287325198) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95117487743109) (lf 3309923) (lf 95117487743109) (lf 95117487743109)) (node (lf 34637770743823) (lf 16912449576) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832738501) (lf 116010422992946) (lf 14832738501) (lf 14832738501)) (node (lf 16846332147) (lf 8781695095570539806740) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 13087146012) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058227) (lf 138550679928886) (lf 12685058227) (lf 12685058227)) (node (lf 1728663) (lf 9445372551661757775880) (lf 1728663) (lf 1728663)) (node (lf 68727732084845) (lf 9002776811174164250662) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 105014031999119) (lf 98965710602256) (lf 105014031999119) (lf 105014031999119)) (node (lf 102816351084699) (lf 950352989259120652) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 7231790286609372577804) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 9445831937515448074282) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 9445615768031868780592) (lf 1138821)) (node (lf 1351843) (lf 98966247473176) (lf 1351843) (lf 1351843)) (node (lf 11658900734477227950124) (lf 950362884998135822) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1990887) (lf 8560036924712169029644) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 3195205) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124898317) (lf 139646433230876) (lf 33538124898317) (lf 33538124898317)) (node (lf 8486430125394151096454) (lf 950367284655325222) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930667) (lf 6567779561946705330196) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 113810124972175) (lf 3506545) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695639569) (lf 7822338316140471222316) (lf 62125695639569) (lf 62125695639569)) (node (lf 13893214409) (lf 1153044112770859068) (lf 13893214409) (lf 13893214409)) (node (lf 16443416757) (lf 7010528450110397169700) (lf 16443416757) (lf 16443416757))) (node (node (lf 3691192343) (lf 12215148598) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 116562057658446) (lf 1499191) (lf 1499191)) (node (lf 1777817) (lf 8560036922513145774088) (lf 1777817) (lf 1777817)) (node (lf 1153060609606779068) (lf 8560136018197622521894) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1409359877) (lf 3457321) (lf 9445588747533616136242) (lf 1409359877)) (node (lf 1026919682161262724) (lf 10603446300) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 69823216705583) (lf 950352989795991572) (lf 69823216705583) (lf 69823216705583)) (node (lf 7852564549) (lf 8560081960708442816524) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033517067) (lf 3408207) (lf 5033517067) (lf 5033517067)) (node (lf 103915728511147) (lf 102265185058846) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107668906181) (lf 1004407181917274154) (lf 128107668906181) (lf 128107668906181)) (node (lf 110621361578709332567834670) (lf 6494019607249497178132) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1140957193) (lf 3408255) (lf 1140957193) (lf 1140957193)) (node (lf 32439284424723) (lf 954876376337989678) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135043605) (lf 127558314983528) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105591) (lf 801730900873592868) (lf 2105591) (lf 2105591))) (node (node (lf 10268893321) (lf 1335408) (lf 10268893321) (lf 10268893321)) (node (lf 16577388711) (lf 1144030862041284692) (lf 16577388711) (lf 16577388711)) (node (lf 2056415) (lf 9445525674049088651272) (lf 2056415) (lf 2056415)) (node (lf 9445881518900173848766) (lf 1098969576329019430) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 8781695117560772362300) (lf 11074183301)) (node (lf 57727112241161) (lf 102258474074140) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 950352990869733412) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 9445588726642895208460) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 3440987) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637904994347) (lf 900818886352863272) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928551710789) (lf 116010288775216) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084186217) (lf 9445534687845413175316) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1204243) (lf 10939990040) (lf 1204243) (lf 1204243)) (node (lf 64325524299827) (lf 138550545711156) (lf 64325524299827) (lf 64325524299827)) (node (lf 680007) (lf 6124949611188743929864) (lf 680007) (lf 680007)) (node (lf 8255266875) (lf 9003056033251550101540) (lf 8255266875) (lf 8255266875))) (node (node (lf 4093878299) (lf 837748699420655632) (lf 4093878299) (lf 4093878299)) (node (lf 94905178124558541550665754) (lf 950367282642059272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 9003056017858387312648) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 7010609518202224869418) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 9445777908613570691140) (lf 11208417415)) (node (lf 102815948431499) (lf 13422362652) (lf 102815948431499) (lf 102815948431499)) (node (lf 125907840311429) (lf 1071979317867429924) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257865) (lf 6936741461720796839950) (lf 15638257865) (lf 15638257865))) (node (node (lf 774698310208405636) (lf 3228009) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61027123585063) (lf 112157702848552) (lf 61027123585063) (lf 61027123585063)) (node (lf 1695823) (lf 1153044112099770418) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 1098959680724369428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83417800140907063963435012) (lf 13087522846) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 113262180548666) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023623) (lf 9445399573259522048008) (lf 2023623) (lf 2023623)) (node (lf 68727329366077) (lf 7010555472807673069606) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 999903581552427150) (lf 109960827043856) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9224227824150620029082) (lf 1004407179904008204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 6125057699778824273932) (lf 843877) (lf 843877)) (node (lf 3293455) (lf 801737497943359536) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1098975073887158320) (lf 1138823)) (node (lf 1351717) (lf 112160387203096) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 950367283044712462) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925283) (lf 6494019602851450667020) (lf 1925283) (lf 1925283))) (node (node (lf 684626317392527492) (lf 3342661) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055082509) (lf 837756396002148382) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532535098123534404) (lf 122606687453222) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129722466349) (lf 8560027921910960783380) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11216124826914795126800) (lf 1144014369366392878) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13826097352) (lf 122608298065982) (lf 13826097352) (lf 13826097352)) (node (lf 8523800679) (lf 9445498667844487168036) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893319) (lf 13423108168) (lf 10268893319) (lf 10268893319)) (node (lf 11437260579116744491030) (lf 14227865684) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 680011) (lf 9445480638052814864392) (lf 680011) (lf 680011)) (node (lf 115457138711704186634747998) (lf 9445579733737291612198) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 1098976173398786098) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 102258474024988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672799) (lf 950363984912433172) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638241477) (lf 9445525676248111906828) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3539279) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 113260301500446) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012041) (lf 122606955888682) (lf 15638012041) (lf 15638012041)) (node (lf 1144045712696983758) (lf 6567833605142233874452) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10035244958226898321416) (lf 3539327) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 92487031301390908245950482) (lf 1144030862041055278) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206597) (lf 1153049062921994344) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105589) (lf 8560136017098110894116) (lf 2105589) (lf 2105589))) (node (node (lf 14563877001) (lf 17046986878) (lf 14563877001) (lf 14563877001)) (node (lf 1499317) (lf 950340894362599432) (lf 1499317) (lf 1499317)) (node (lf 1728667) (lf 9445534681248343408648) (lf 1728667) (lf 1728667)) (node (lf 70927023841377) (lf 6567833617236861780010) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1105927) (lf 3326257) (lf 1098981670956924988) (lf 1105927)) (node (lf 57727649128457) (lf 6442827804) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663171) (lf 950357388916310052) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 9445777877827245113356) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 12482723880) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052438445024641036) (lf 1153037514895786032) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13577380161132323242088) (lf 9002857866071852417044) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013707411) (lf 107214866432028) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 102266795671606) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038938879508502) (lf 8559919828922833928200) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980598971) (lf 9445804912619148918820) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241361933) (lf 79172353622032) (lf 6241361933) (lf 6241361933)) (node (lf 105016045559963) (lf 1071972718918615048) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832804045) (lf 9445804897225986129928) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 9445579735936314867754) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541666164743) (lf 3359035) (lf 9445831951809099235396) (lf 22541666164743)) (node (lf 1053944578930204834) (lf 786460) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8412634141899923931268) (lf 1153037514090479652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 6936777490517815869454) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 3195245) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122137102) (lf 11543101484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879339945998) (lf 1044938474622967868) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936101522781798452) (lf 6494001601647080685604) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 83418980840616371656237060) (lf 1597480) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 138550948364346) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 6936714436824497684488) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 8781442903887011250214) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509813789) (lf 9664462864) (lf 6509813789) (lf 6509813789)) (node (lf 1548349) (lf 1071979316256817164) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 6936714439023520940044) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 7010609521500759752752) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 7010609522600271380530) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 10201464856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 138551150198964) (lf 1071979316391034894) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876069) (lf 7231889365801174908940) (lf 1876069) (lf 1876069))) (node (node (lf 900803498022609028) (lf 3490121) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926672416781) (lf 819741997224280094) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512069) (lf 1099000915765919782) (lf 13490512069) (lf 13490512069)) (node (lf 110016824868412175078228012) (lf 6494001592850987663380) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 927828394254614662) (lf 3375485) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879678096) (lf 13422362670) (lf 11879678096) (lf 11879678096)) (node (lf 13691846800) (lf 1153044112905076798) (lf 13691846800) (lf 13691846800)) (node (lf 2023655) (lf 7231916400593078714404) (lf 2023655) (lf 2023655))) (node (node (lf 10671546503) (lf 13825761358) (lf 10671546503) (lf 10671546503)) (node (lf 11437512784544503480342) (lf 917600) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608356753915930) (lf 8560054936911655288840) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 9445588740936546369574) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 8560145037491505184828) (lf 4630814725)) (node (lf 126455045701766) (lf 6442778652) (lf 126455045701766) (lf 126455045701766)) (node (lf 140200551866527) (lf 116008409726996) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369543845) (lf 9445534683447366664204) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3473749) (lf 13624500363) (lf 13624500363)) (node (lf 103915460010125) (lf 138549069316126) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 1153037514493132842) (lf 5302231115) (lf 5302231115)) (node (lf 139654017630414) (lf 792714905525813268) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 97316511015049) (lf 878288798419763216) (lf 97316511015049) (lf 97316511015049)) (node (lf 6863008549520194945170) (lf 100067638165556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8117540287063797563540) (lf 140751649374316) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105561) (lf 9445579732637779984420) (lf 2105561) (lf 2105561))) (node (node (lf 3959660571) (lf 116561319559252) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 1004393985495842824) (lf 1531963) (lf 1531963)) (node (lf 9224371956932425629850) (lf 846751503984590856) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249059068) (lf 8560081977201117233194) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 1044939574403203134) (lf 4765048839)) (node (lf 1400875) (lf 12080021532) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 950363985986175012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 9445831921022773657612) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136398098436) (lf 3514795) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 61026184060943) (lf 13825065000) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285601103884) (lf 846774592856358962) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13577380161132188991536) (lf 9445588731040941719572) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1220629) (lf 1597468) (lf 1220629) (lf 1220629)) (node (lf 11363464594523139899412) (lf 113261912113206) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 2023641) (lf 6124958618387998687240) (lf 2023641) (lf 2023641)) (node (lf 16846315707) (lf 6936741474914936373286) (lf 16846315707) (lf 16846315707))) (node (node (lf 4228112399) (lf 9664004112) (lf 4228112399) (lf 4228112399)) (node (lf 103916399583387) (lf 950340894631034892) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 6051198665889813790732) (lf 794719) (lf 794719)) (node (lf 3178765) (lf 1044928579286925354) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760533807327459983364) (lf 3178813) (lf 1099009158747635820) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 918844280247222300) (lf 1417261) (lf 1417261)) (node (lf 5302198343) (lf 950356289538883622) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 8781496933888400261134) (lf 7449960491) (lf 7449960491))) (node (node (lf 43433863536647) (lf 3162479) (lf 43433863536647) (lf 43433863536647)) (node (lf 26941189365777) (lf 109962706092076) (lf 26941189365777) (lf 26941189365777)) (node (lf 13893197967) (lf 122608163848252) (lf 13893197967) (lf 13893197967)) (node (lf 16443662549) (lf 8560036937906308562980) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136316053) (lf 1335342) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148056213) (lf 13422559304) (lf 12148056213) (lf 12148056213)) (node (lf 6510288969) (lf 8781388844198808289288) (lf 6510288969) (lf 6510288969)) (node (lf 139105067245757) (lf 7010564480006927826982) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6509797401) (lf 83565568294936) (lf 6509797401) (lf 6509797401)) (node (lf 33539064438813) (lf 950340894765252622) (lf 33539064438813) (lf 33539064438813)) (node (lf 876611) (lf 738667311950757900) (lf 876611) (lf 876611)) (node (lf 3473689) (lf 8781496952580097933360) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 155659) (lf 3440925) (lf 9002866888664269963312) (lf 155659)) (node (lf 319523) (lf 83569326489624) (lf 319523) (lf 319523)) (node (lf 68723570810909) (lf 1004396184921784334) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 6567788564747913576460) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124898341) (lf 1135023662652096540) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503843527) (lf 1004406082137194534) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 6125057704176870785044) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365067) (lf 3441009) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055115281) (lf 138550008840236) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405532717199) (lf 1153024867290472508) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549813) (lf 6494019616045590200356) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230218758660702340) (lf 12080930868) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 13691125836) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368537) (lf 6567788562548890320904) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606975708) (lf 9445534697741017825318) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 8560145031993947045938) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 7822338305145354944536) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 34638576148511) (lf 1004392886789505044) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852630117) (lf 6567833600744187363340) (lf 7852630117) (lf 7852630117))) (node (node (lf 1812062219) (lf 3457357) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 98966650126366) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270277) (lf 950362886877184042) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574767) (lf 747678909252026388) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1140973577) (lf 3506557) (lf 1140973577) (lf 1140973577)) (node (lf 32439284441139) (lf 917550) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728659) (lf 1153037516237963332) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 6936777502612443775012) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573011789929414664) (lf 1335392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819292327) (lf 139654889193596) (lf 12819292327) (lf 12819292327)) (node (lf 1810587) (lf 792708308456046600) (lf 1810587) (lf 1810587)) (node (lf 140204310388927) (lf 8781695105466144456742) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 9002893916859104002108) (lf 10000375941)) (node (lf 57727112241189) (lf 11543085084) (lf 57727112241189) (lf 57727112241189)) (node (lf 139650796044446) (lf 1153044110086504468) (lf 139650796044446) (lf 139650796044446)) (node (lf 7449927719) (lf 9002857861673805905932) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217674763) (lf 3490135) (lf 42334217674763) (lf 42334217674763)) (node (lf 846771849111306380) (lf 7516569640) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893197963) (lf 950367285326413872) (lf 13893197963) (lf 13893197963)) (node (lf 70926084202601) (lf 7010564470111323176980) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 11879456909) (lf 107212584632344) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 1153055659186454644) (lf 729159) (lf 729159)) (node (lf 8389615723) (lf 882795694166409252) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627475) (lf 774698303697944592) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 950362884595482632) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321693) (lf 855758703239348232) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 6936777505910978658346) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134610055) (lf 3522869) (lf 9445831948510564352062) (lf 10134610055)) (node (lf 90068884532267570048622626) (lf 918836583665713180) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 117111478853765) (lf 116009483468836) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960349040712) (lf 8560036925811680657422) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112709673787525) (lf 3342691) (lf 112709673787525) (lf 112709673787525)) (node (lf 61027123585067) (lf 17046683688) (lf 61027123585067) (lf 61027123585067)) (node (lf 13758931085) (lf 122607492759602) (lf 13758931085) (lf 13758931085)) (node (lf 16443662515) (lf 9003056024455457079316) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 138546787147804) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170917) (lf 139650191573046) (lf 12148170917) (lf 12148170917)) (node (lf 1827015) (lf 6124985639985762959368) (lf 1827015) (lf 1827015)) (node (lf 70926889558125) (lf 9445498668943998795814) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 999886538786652302) (lf 810727105280507920) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 138001260109995) (lf 950357387305697292) (lf 138001260109995) (lf 138001260109995)) (node (lf 2089183) (lf 8559955859918876213260) (lf 2089183) (lf 2089183)) (node (lf 3326221) (lf 6936777509209513541680) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1044931877821808688) (lf 1204357)) (node (lf 1368227) (lf 100065759117336) (lf 1368227) (lf 1368227)) (node (lf 95509714816837451367415836) (lf 1004406080526581774) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892547) (lf 747674511205515276) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499205) (lf 3227973) (lf 110510650499205) (lf 110510650499205)) (node (lf 59927477723179) (lf 138546787516444) (lf 59927477723179) (lf 59927477723179)) (node (lf 1646665) (lf 1044951123167608870) (lf 1646665) (lf 1646665)) (node (lf 68727060930661) (lf 6936714443421567451156) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 113810124955787) (lf 3228021) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215841098488869093392) (lf 12080021550) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 13893214353) (lf 1004410481794383934) (lf 13893214353) (lf 13893214353)) (node (lf 139104664461525) (lf 7231889378995314442276) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3691241495) (lf 13087719478) (lf 3691241495) (lf 3691241495)) (node (lf 34638307680295) (lf 13825212494) (lf 34638307680295) (lf 34638307680295)) (node (lf 761931) (lf 747672312182259720) (lf 761931) (lf 761931)) (node (lf 1139548161054572732) (lf 846767996659007526) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483101701) (lf 3506473) (lf 882803390747803698) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 86867861291036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705567) (lf 950356288330924052) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564517) (lf 792710507479302156) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3440975) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 9371783745845017919518) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 950367284923760682) (lf 128106595131529) (lf 128106595131529)) (node (lf 110620845065368920025317422) (lf 6936741465019331723284) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 26939175837705) (lf 3441023) (lf 26939175837705) (lf 26939175837705)) (node (lf 63225878470707) (lf 1135020364117164078) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762089264516544363790356) (lf 1071984268823871592) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023657) (lf 9002812838871671652388) (lf 2023657) (lf 2023657))) (node (node (lf 10268876937) (lf 1597552) (lf 10268876937) (lf 10268876937)) (node (lf 105015642841255) (lf 950336496316022792) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826971) (lf 6936777487219280986120) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 1153012772662771750) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 9003056046445689634876) (lf 13221666949)) (node (lf 26940786647049) (lf 376860) (lf 26940786647049) (lf 26940786647049)) (node (lf 614467) (lf 1004396186398179364) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 882782500026875916) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957888517) (lf 3490139) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941189349391) (lf 98962489376808) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710733) (lf 122607358541872) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722695729) (lf 7231970434992514236436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3422724115) (lf 10201096216) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 139650057355316) (lf 29140480991253) (lf 29140480991253)) (node (lf 974919) (lf 6272523563778688778248) (lf 974919) (lf 974919)) (node (lf 17114833147) (lf 9445777891021384646692) (lf 17114833147) (lf 17114833147))) (node (node (lf 1946329101) (lf 9663905808) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124558541550600218) (lf 1044951121154342920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 9445777875628221857800) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 8560136020396645777450) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3473719) (lf 1071964470836559940) (lf 13356032135)) (node (lf 129205167038635) (lf 13690830876) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377182341) (lf 1098994318561935396) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241481) (lf 6936768483318561112078) (lf 15638241481) (lf 15638241481))) (node (node (lf 918813498284261508) (lf 3309929) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026049777679) (lf 113257214492712) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 950363987596787772) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007157) (lf 1153002877058121748) (lf 2007157) (lf 2007157))) (node (node (lf 83418980732527781374738436) (lf 4496670760) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859460787) (lf 116560715481146) (lf 134702859460787) (lf 134702859460787)) (node (lf 1630359) (lf 6125057697579801018376) (lf 1630359) (lf 1630359)) (node (lf 68727329235005) (lf 7231916401692590342182) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8191210140077751713934) (lf 112159850332176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150619963546) (lf 950367282910494732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 6272631652368769122316) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 8781451916583824146480) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1153018270220910640) (lf 1204359)) (node (lf 29140078370853) (lf 113259898847256) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021037) (lf 1044951121556996110) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990851) (lf 6567806579146423091212) (lf 1990851) (lf 1990851))) (node (node (lf 900799099506311300) (lf 3375433) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416805) (lf 10603528222) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527523827993837576) (lf 1071972720931880998) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 68726792233005) (lf 738671709997269012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927820697673220230) (lf 3449251) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11216124826914660876304) (lf 12482723886) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 113263389507728) (lf 1071979319612260414) (lf 113263389507728) (lf 113263389507728)) (node (lf 8523800631) (lf 6567833613938326896676) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282175639) (lf 13423370312) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578662) (lf 14227996756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007691) (lf 6494019600652427411464) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186634616894) (lf 7231979452087373643814) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 1153019369732538418) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 327708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216607263) (lf 1004407180440879124) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638241445) (lf 7010564465713276665868) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3375445) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 116558836432926) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668906121) (lf 1071972721200316458) (lf 128107668906121) (lf 128107668906121)) (node (lf 139654017663206) (lf 6936768486617095995412) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 79724190736521) (lf 878285499884830736) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 7516979246) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330671253) (lf 130856044576876) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007273) (lf 846766897147379748) (lf 2007273) (lf 2007273))) (node (node (lf 972861642219094152) (lf 17047249022) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1499289) (lf 950349690455752712) (lf 1499289) (lf 1499289)) (node (lf 2056395) (lf 7010609499510527197192) (lf 2056395) (lf 2056395)) (node (lf 70927023743073) (lf 6936768498711723900970) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1006706695) (lf 3162419) (lf 1153024867290677308) (lf 1006706695)) (node (lf 10920940892388331929636) (lf 7516569628) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1613893) (lf 1004400584444756004) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1098955282677858316) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 102261024309288) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124496039062568972) (lf 1153044111965552688) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992432) (lf 9445579723841686962196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 286748) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299813) (lf 9371783759039157452854) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777875) (lf 630578721870413832) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 9445831934216913190948) (lf 17114816755) (lf 17114816755))) (node (node (lf 33537050976269) (lf 1134986279256293392) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001528627387) (lf 1098994316682887176) (lf 138001528627387) (lf 138001528627387)) (node (lf 16980353237) (lf 9445831918823750402056) (lf 16980353237) (lf 16980353237)) (node (lf 3227913) (lf 855777394937020458) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 1099005860212736104) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 917532) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412670170696942895236) (lf 1153011673151037476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8255283307) (lf 7010609502809062080526) (lf 8255283307) (lf 8255283307))) (node (node (lf 918828891648401540) (lf 3244397) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943849737030778894) (lf 98967589650476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920488879339913230) (lf 1044951124644003900) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724904574675183108148) (lf 6567788577942053109796) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190675) (lf 11544059948) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685058213) (lf 139650460008506) (lf 12685058213) (lf 12685058213)) (node (lf 6510288981) (lf 7010501413119470108680) (lf 6510288981) (lf 6510288981)) (node (lf 114852675792886373586534460) (lf 9002803832771928522790) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6509813785) (lf 9664593936) (lf 6509813785) (lf 6509813785)) (node (lf 33539064504365) (lf 1098994316951322636) (lf 33539064504365) (lf 33539064504365)) (node (lf 942183) (lf 7010501415318493364236) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 7231970450385677025328) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 846774593728774194) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 138548666662936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138551150198956) (lf 1098994317085540366) (lf 138551150198956) (lf 138551150198956)) (node (lf 7315726437) (lf 8560054939110678544396) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3244363) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 837756396002197534) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147973) (lf 1153037514224697382) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824881924623227781164) (lf 6567788569145960087572) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 11879678096) (lf 13690830894) (lf 11879678096) (lf 11879678096)) (node (lf 696403) (lf 1044951125180874820) (lf 696403) (lf 696403)) (node (lf 2023607) (lf 8560081973902582349860) (lf 2023607) (lf 2023607))) (node (node (lf 12282224791) (lf 13826023502) (lf 12282224791) (lf 12282224791)) (node (lf 12819292339) (lf 16912449632) (lf 12819292339) (lf 12819292339)) (node (lf 1827037) (lf 765686710691774472) (lf 1827037) (lf 1827037)) (node (lf 141304358985975) (lf 8560172046994641551398) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 855787290541670460) (lf 9463472261)) (node (lf 1035927981061849222) (lf 7516520476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140200551833759) (lf 1071972719723921428) (lf 140200551833759) (lf 140200551833759)) (node (lf 1099005867796758692) (lf 7010609501709550452748) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 7453250302387237781643) (lf 3490133) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 139648580960286) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291179273090748661770) (lf 1153044111562899498) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1144045712696983758) (lf 8781442893991406600212) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9731956873) (lf 878304191582781456) (lf 9731956873) (lf 9731956873)) (node (lf 8929061901273753084066) (lf 102266661453876) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9003002018649834406036) (lf 140752454680684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1908953) (lf 8560145024297365651492) (lf 1908953) (lf 1908953))) (node (node (lf 3959676955) (lf 138551552344160) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399027) (lf 950352988990685192) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810525) (lf 8781496930589865377800) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 792727000153718826) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3326259) (lf 9003056047545201262654) (lf 9597689991)) (node (lf 32438747504683) (lf 837769590141796380) (lf 32438747504683) (lf 32438747504683)) (node (lf 97926681115943859833552900) (lf 1004407181514620964) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 6125057700878335901710) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3539297) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637770743847) (lf 14227767336) (lf 34637770743847) (lf 34637770743847)) (node (lf 13758980293) (lf 1004407182454145074) (lf 13758980293) (lf 13758980293)) (node (lf 1990771) (lf 882786898073387028) (lf 1990771) (lf 1990771))) (node (node (lf 29139004465171) (lf 116559171977244) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363716799950764785684) (lf 116560447045686) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1777815) (lf 6493893499862860808200) (lf 1777815) (lf 1777815)) (node (lf 16846250171) (lf 7010528451209908797478) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572064459407374) (lf 79172353720336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911276715) (lf 950349690724188172) (lf 105015911276715) (lf 105015911276715)) (node (lf 778319) (lf 6272559594774731063308) (lf 778319) (lf 778319)) (node (lf 3195149) (lf 9445777894319919530026) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605864921497911300) (lf 3244349) (lf 1153052355081388140) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 112156629106716) (lf 26941055131685) (lf 26941055131685)) (node (lf 6912811079) (lf 1004399485067329574) (lf 6912811079) (lf 6912811079)) (node (lf 7181262891) (lf 9445579720543152078862) (lf 7181262891) (lf 7181262891))) (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688749) (lf 113261241024556) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714439) (lf 1071972722408276028) (lf 16040714439) (lf 16040714439)) (node (lf 16443662517) (lf 747687705345048612) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136283269) (lf 548910) (lf 117110136283269) (lf 117110136283269)) (node (lf 16443154597) (lf 13422690376) (lf 16443154597) (lf 16443154597)) (node (lf 6510288921) (lf 9002749773083725561864) (lf 6510288921) (lf 6510288921)) (node (lf 141304224719069) (lf 7231925408891845099558) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509797393) (lf 10200776728) (lf 6509797393) (lf 6509797393)) (node (lf 68723570860077) (lf 950349690858405902) (lf 68723570860077) (lf 68723570860077)) (node (lf 106994141370981130044981282) (lf 9002749775282748817420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 9002857881465015205936) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p33327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218c1ae49099216242257fcb0315fe47548e34aff838a471c5608af915ea08c42118b090e2e064c8f091e30bba17a40ff81e713c203e408691cf15fd47962ec8786a3c72c243db8b04a3c32b0457a83031609477e0ff89e0a3bb1d5421e91db8bce1eec38d87aaa3b3475c8e350f78a42175c38890f6a3af10f42f39158a3331c148cc51d58bd245628e9c5e9211d05f629085d702f922ce2ec878c90972224425486d8bc221c443688dd122e22cc49784f50b2e1e728e8c2310739473e355879b239b0bd48e5c9312393242c42351c783fa28228e2c52102f9470e2f4819f038a07ba8e0c4c10b7946fe2dc84eaa37b0e841c551678bd2459a8a7c43b229d46ee2818118a37302340438026a36f0e648dac3cd236721ac8d8c92110ed46be3a2916ea35b00fc0784869925621a2461c92b11861552390c7210e46186a207c87d081d14fe2c3853ea35724c4458c90b116146a638885d70f15469e1939096a34b17a421e908e82fb05f429f51a38afa17aa8d0c6530ce1467e8468026a32b46543cb519d8ea21e2a8cdc637045146662eb853ea32f180c3385195a2e617aa8c9c5bb0f1546461ab8f30a31f0e648c6c91710d9462e38e87190c35243e48a890ea3131d643ab861aa30f007407a47f78a421fda8c2c2e91ff9460e2f3875b087a1eba8c0c5210baa14fa8bfc5210a7d14ee230853aa2fb12ec275517b8a4214ea46dc8dd11b545e60aa833ca2ef067404ec4850ae5026e04d800b01391c2e19390248dff1bfc385861a86730ce41f651758386041c0f34873911221ca8b9c8d322e324ac494516f8bc21c5c21a8796a2db426c3b9491f9242247a491c92322d214c245dc8bb0ee6245c491449b893645ae45c8921113145a648b88baa2cf10e40cf908ea2cb247c8b1c9211259458632687a8a137426c48f515f8a421c24340861aa2bb1bec381861a902323744084805924220128adc7450ee545660c9908ea2af070c0f4421f807a087a8aac5d508c214f2858c0b32161454e03f8821904224643ea51518d0a1ada8a7c75b0cbb1c943d5423f841e197411f5131841e453c1d685730cba44c28a7c20f0476444638e9110a29b184430a81590685452e30a860b00c608f28a4c04701e91ffe46e87fea28f02cc0765145808e423407651439002205289fc13901d9437686e8816a22f194c89f40f78426445a079c0f3001a03da8a0c5890ae544fe0348240a26b084c89a513d8cfa0ba40548268a277194c86f513980ce15ca440c8ff110144de0ff89fea26b05541ba90bea26702a41708268a26301bc11e512f816e09da896c44d09a2117a895c4cb01ad138e2de908d09c603d2449c8d1112544a686c8814a24f068c1dd512582aa011c0c051238cf21a72878c6c121e144862428026a23f028c06d511d889a14b422e511b8426182c3088241002e0d1288cc1d72229445e00a801d048218341a251158142049406951138b0615ca11fc06f047d444632e8572a147013c85148ed922a23b2887c1c9038e009a3efc91b0fbd443641b87c50235442e098830e8f7f1efc004510980d209dc3058240a20f0494187510585b60c42881c8211232213418747c18f820022880c64321ff1b2433450fd8d0e16f287dc91511ed43e6226862d0a5a117a87bc5830a7d215e1bb90e09003246442b47d38fa6200287ac6f902e6244e3e58912a1e7216c48a8836a1e319d432190ef8d32438e2ff88f3123223823c8d0e310ad1e263c485a50f2143b60e9840aa1d704c4069447988a211e2874c06f0ae5439e3268670a1cb2244488c8ff1221438e48c887ca1c3083402482bd044d437e034823ca1bb246c42750db847208ec00a860b04f523ee31d820d06fe08a23e7c7cf11f5436648c8820904b0834028863d04591f163e2882491cf17fc3e788e6a1af114c03585090cae123286ac31121a7208448c884ca1a31f144768668906b246c41a50c5841a434411586010c064312868c00b001a08f430582768663053c19850cf83ae028c146840b04ca20cc43e50cd90661f72865c45100a218f423a50c988a2014431e84768fef16142a047cb8f961fda419c9191065431e411885992362162002c20b000a015419a838d047d431611e801504ed1f9646887e4a1871f84860c915111d42fe3738342a17b0834028863d045542ee02480eca17323dc40cc915103142de3158039044142d634480bd04f142ce3ee888b01b605ac22f48e38f8a238c2ff50b18d0a09da08dc20900b60b8411a41198232005408d4e95a1623a541ac8f34a1630d5c1ad8ed0a10701643228234a0fb41f436686c1210541f683e86c72101366e8588d831b2e0b4c6cd50b1a162362c1668d84a1630b7c1658da2a15f02f42de50ad8496090c6bc44ad81660abc076449f895a127c2b94bed8d0a1ae25f5cbeb17da15ca855c68704ed42a62f3844918bd429e34086b48ebb1d7c3ae861aa14b070c01350a388a214e431c84788d031a0c34085bca143235484fc9211171427645d8917100d426e49088d48f3f179c2b9879f0b791f463e888b2a1331d543c746bd8d0a09ea35dc6bd0c161aea84bc1bd07f20f3284ac6890b790fae1ee80bb04f10fa61f585bb07d1424e33c8698a12306640e081eea11f07140f4508d816202d42de508b8c2a180c026822ea11305541a05087840a087a842c04701dd) (ReplayFast.packedGroup 6 0x13ca899c711119144b68a18334a21318d423a50db8f7e1fc2867c0510c7a08ba85bc74f0f5142ce25e84f0a15b165c3ba50a9948e035a841c6a708661e6a523c7c30fc11c2e3858a469257026402080450a81248602080450a79246e0d0891980ca15ca234c46922f5066e0cd80269147134c27888ab1145245e2ef917c922b1bf48af490b889a42ca002c20f0009240610490ce91ff1c5c8ec48fd8bd242a210fc631043d23d610890da91e3084488448e5840e44ca470c6292259237612490ac8663082c19848d1849a420a444c205216d08ce1038232866b082c19a433384160cca19bc20b066d08d6103823484d30824134426584120992135c20904d5099e104826688b7113422d445d889a117222fc44d08bd0886102822089e7177c27945318a3e14c22f5c5dd0bd51e5e2f0879683bf178c0ef47998bc21e623cac5e10f291e762f0879c89f3177c27c44f78bbe13da278c5df09e113d62ef84f4843b081410e4831911220c2433c88910cd231e46e88c6913f237444f480b91ba202a44ec8dd11391f0e48a87c28fe724543f947d7922a1f5a3e0c91b0f81223648d888c902f246c40b48cf923623d2453c90b114d20fe485883e8fdf242c3f7482d921620b22aac9170aa9228649088a0914b248445248c59256231243ac92b10e9210e4958842910f221c48048cd910e23c244ac887112912fe46884be8fdb23443f647d991a21f623fac8ff0fe917fe48c85fe8f7f24643df48cb923223f23f4c9190fd117fe47085fe919323942ff459d919a1672463c8cf0b392316464859c9143232c2ce4555918a155244fc8c70aa912fe45084be8f9b227c25f40098f9a00223e3c7c700111f0e3e18008846f081c11b513b8bba468a897c36b0dce055c1d183408a77160c2ea853aa1f7064c0f4479b8bc21e6a4bcc5e712f143e62c59162a1bf17a48ab50c5842645e285fc03b21f142d6104913ca163084489750ab841e437a848c2112161423e10990bea11319645f64b09842242aa35ec2110d7908be106822e845b0834116447188a211c223bc45108ed1bb629286ec87d708441f5415b8a4e056a114c20d045108ae106822a844f08341134241841e0902139c21104e508f6107823c8477083c11d4239841e08e22a1c5210a8514f6290853c8a8314842a044c988aa1322239c45108e511d62288474891b114c246427b842209ea13ac21104e909e6108827884ef084413b450b8bca142a3d7c5e70f5d1ea62f387a88687084c1a1434584260d121a0c21306810cf6109833c867f084c19f4b07842642220f6c5e903d9079e2f481e683d317a40f447ab8bce1eaa3d6c5e70f592c1621c91c296071d3c8ed4b01841e44ea57fc21121692bf615590c495f717a48484af9832206da0f7c5e903dd2bde241857295eb459c1dd4a9b802e061a504c923004d07ae2f481ea93c300fc04a49798e4645824bbc19f0ae522e62f284810ae51c2e58188b90b0a148457f8b0712ee25e40fe81ff03ea28244f08a9b0bd2064c49183b9076e2bd42108af715f22bf4203916302f205ec013810b22ee079c396871b0e320714584833f15f61ed43854af58afa07f450481f51536177457f8b070ba60ee41db8af715f2101c58287b9234645644698afb125606f43a4832710ea0f342128af4924717a48ba44a5894a15ca483c52d19a522fe37989229173241c5808aff160e22e4581488fa1f6223a45cc5770bba162428f85d303fa07fc0fa8a0913c22a6c2f4819322c60edc0ae8af907722bdc20386f30a6222e445f892111ba24b4432835f064e2bec8eb908f1612108c3a287b523d9241e8b58b0091371b6c483889a9153237445449238a3e174c2038922a2d72c0c0fe916aa3ef18dc338516b94122c0c57e8aff160e47dc2bc851f0ba607d454d915915f610043a483b922d62bdc491c77302d6248a8cac2311f2945662f485dd23ae45648b38b0908462be43a28717232947de58387b516120ee457b816b22d6101c28f85790ba614c445f88dd10ca0d7c0fa8a9b23ae0edc57d832715f145ae37983b915ed12568b58494a3eb041c0858026a3df0de41dd519b841a466a8efc7530ea2186a8e3c5a70b761e3a8cbc91711352036444880ca2c7064c04981b6a22f0de420d492992561784494879690b7245442d4aff9606471c58191630e9e1eec57f91ef0bce1c6c3d4865d23be2b045828af506060c6c57c81930b1a2bec4bb9117012606dc1dc917908362bdc1fc83271fcd445e5608af915ea08c45828303063625dc57e8665222e15cc32b84ff047e1ae48cb8f70a22f16d46648c7d222e079a8b1cb0916062bfc57d9163160947ce3a585e1085247b638b8796a2c71edc1db83b915f22bdc38b91f123da21de8b18876a3e31d2c21491a6a2fb45f427851ef83ea2a6a0bec58702f919762f4843f0cb947b63a585e10f2e10b457a51eb81ce009a297c51f0a5d466623e8498908f242c42382f4920f245c48347c98b0a4662388c00911a21f220bec71102f914fe29085d70a7d47a60e484c50b79453e2f3914e95ff2c0c0fa8afea3cf15bc0db4d9191ba22fa6becdcb1afa091c6c848ab925622aa8f1c755082a1c1c3c551e18eaa105419c51d98866474257fcaff153546662909198a39f152c2a4839c8a77148429d51558a42455257fcb0323b2459c57f48639242)) (q (ReplayFast.packedGroup 6 0x27f451e4a018bd228045144a0783e2281a500c5e9153207f45004a0783ea281a4fec1f713f92a5654a81f514694c9e3b68a40906b02a41678835061d4c9654b81f5146d4c8e32c90aaa64300d410e43978bca17a41cb4cb98bca17a416682d9197230741cbc0b700d204721cac3970aa60e5298fc5890b1a026298ec03708b6430c06a531b805e421a85cc62b263242e434d529f8c86189494f9319806a421a98bc4ab21954c5633e82d1062620d641a8268a1a7016c32282d50626434c11a53138bda17d434d531180fe4c3e44a87daa61b028c1658268a6171aac3cc53098dce0d02961c03f026e4b0a983c5850bae1c148bd51ff8bb247fa982c4af0c6a011423b53038b8a17aa878c61f21e14c06509853b142947f63a591fca5ff01a495b52fd8d4a4be43ca85490a9e17ac97dd21b09e14be649889331162236c27885470bd54bde2c3808d02f606da97ac57d03154bce7148f1905463fea978c27504f602cc16452ef808a18d42578474a5db0acc02480f4a5d7242446c52d58bae176423c4e398c721e226c2cd8504a2092c12a8d6e9b0b38e412982471b0938e696a8d709bcf38e45838de69b6336c412982471b0d36c67c082451b614ba60d78184a5bf4ba496f8e19051637d296fc29125bd4ba67228f3705123f42143c287051a0a7c78842879c420a1c6fe52e7801a00740c152e58016005c0c152e3848e092c78c40198032006c3904de5807200f401a8de4a5c318ec11452df85463c2a96ec049044d1c3e2eb870f0f0d4b6e7898f51050a3c8a96cc3511de538067928e01053a3d4a96bc68504e94b561268ef49e133c2496a828b051238ea96acf2d052237ca784cfc91e120a8c70b52d1a5a24b547f6827f1e594b56142828b1e2d4b4e00e8188a5a33f247da82971e114b3e84692ab01d94b368bd8188a597011c0c452c98ba203440ec52c78cb248a2962c5c30bd5043e088810f004d4b0e05780eea5831bbc29d52bf809a150a95ec04d00a214f295dc60f0c261ae295cc6030d714ade12087230cb21eba95ac59709e14ac68bd92b122fd4ace8bf917b02aa4ac60278180a55f16942d383eea55b444412051558b0645528bec43322f94aae023804b0a7945f6355847d097a45f43ce51f5a52647d4852d29303da07ac0ce90a4a5531c843d652a78e921dca952c0af022d4a8e2ff845ca543181419f529f8cd64a76466881ea5371d2c0c55299838a07aa94bc55f0ade12e294ac2971e194a4e0e0819903d14a46925845aa2b307048ac528f8cd601fc3ec88eea51b47c443b91f2a517140c28c5289807e03ba8bac4bd09e92eae0ce9174966b2eac3548b34a50f1d243488774a50b0c9c21383fb20394a0e463892686bf14c4931835ea50320643f0527f8d2e1dd2554caa9250249fc7db829f1c294a0613f82950526386293fc287051238a2554caa91e3237c41468f0695532aa46f782991e1549f613f829705263f42588c28705163fea554c283050237d254dc00b15352a7e31d822e953b2a7c54e8437085a2aa254eca9d085e2c4254fcaaf085210d454f4aaf886210942198aaea4f7013c23c51738f3645cc2f55279896212842b952778ca2193c2b952758b8214c2512c5770af615e45125273a3be49963198788a32349949399191204949ce1a683511e7949967ab926520b549c638b818b831617aa937c10d03cd112e2f485e7089549b669f876d1a9149ae22c852ea4d3003413b526781520b3c1325265869240e249ac26f0c3521ce4398934a4c73644432518fa3e610a40c683270e2e463c4975261831a46ce19384290e2e47c48d98398906b20d442749298f9e1a6a0c5c92911a506160c5800f030923c605b80268f9b238c3e646a3816e23c233dc67b0d46232292fc5030a3549763a288be8bff17fc445525b8d0a09da92cc0b304ed278603189e0a4af11542de52558c9a46228fec42d23f947860e291e0a4a7012411752519192224c22d524f8eb60fb22ccc59909b14936110924b912a207a924c6b30d62186a24ac16b0929491e0e1810f03cd485e352874522e2485c3cc80f9084607b2922c48d0ae5490e38b8555125d490622b84eaa47f18e4238523d898a13aa91dc0af01d948e63ad87aea46f06540db52358b2e1362919c4bd118948c62ae8571036d48be0258472a45b18e423b522b88fa42ca8bbc5c10aee11648bb522980d20902913d20b0f1d48963aa84150f1d488e3dd874f24431c6c3d447978e2e1e5a90fc4c10a15487631e8478a43722c446c52198902146290bd17111561d1435287950a9e13da90ac43f03d1484e45889310f35126e22c85c9093614ba44fc5e1031a1c5c44f89330f29484627891ab0f29483e05780f0a41b172c0b386f30a61482e2db84eaa4131c9421f87aea40f10f49015205802e0602901c75b0f554806458880e813b019c04e51ffa3be16f28fec6a70f3147ee02380eca3f3165c3ca51ed8cea187c335869b23b7233c47551d9838a07ba8e1c01d0301141e3408507099113ce23e84f2a347130c2de41a1815e03d20cdc1a1033545f68d584f0a2f3229c45e51778a5e427c46a85ea892b172422c84950a5d1b5627886d5121b1f4448651758332009a3cbc7450f2d45ae0f6916383ce071422151618d221b628afc6a909ed437684390dd062d45660cc815aa2af1a0435c513d81f2) (ReplayFast.packedGroup 6 0x2ee65de8c4b18ca09345dc4bbd99222ef41238bd0992309141298c9093c3050c4f04bc380c602522acc56b0ab206da59ccb39178532b60a280ec98b733f4661829718b532a631b8c9d809208aa64cc3a7192b194c11d4c8b8dc60cda643c25119070a545604c7f8c6e317e021822a988320743ec807a986f14b45434b0b89a22c2a615ca2d184707e453a4b3996722f441278c649673094459c4c1d8cb20902609c0332231303e25a8096962b2c5455c4c0792da07d44ae4c03806a02845fdd28104412cc65988bf597ea29d40fb89fe97eb07c45e5c1f514352f0e6298bc304a6332a5abc65304812cee0fa8ba0966317a4597cab9145a2c560fe8a0295e72dc40fa8a6495df4d4455f4ac9885e2d52557c365076121fe997887e954b073c88a49fd8ca6018c12048fd8cf209a219cc339082627f413e834706ee0de41b2837b11fa17a4551ca4f153b2c94541c1f5154123f62f485e7088e23f41c6842b18be346c61b8cdf0c5e00e451ec6e3029e44b4110442b8bd210ac21b842d155910ae2f385e9157e10ac5bb48fd8bd2179c22388fd155e2a745b348fd98be346c61b8cdf0c5e00e4371814f0442205440083350462322c58d823911ea345c0348cad05d2304a43fc5e9173e2af42d7c1f514f10ce64fe85e70bd22c5443f88fd067208ec11c8a830ca6018c2248af286730ce41b388fd10fe2c544fe85e70bd211242d785ad07da2a8c645824b05ae0b2c6898d17147a32b2551c5e70bd20b4c5578a9d190e320c1df8b5695070b6c58d8cb891fb21fc19c8b15150627f447e83470b5e16b42f4859f0ab20d9c1bf837d22fe2b241f68aa51916346c61b8cdf0492092c371814f1796344c9828d0f007614b43168aa3166207d487a4ac98bce17a422448fd8bce17a411d82390ca6018c1b384490b5e16b41f68aa515e521fe19c8a830b5a167c1bf83b30f1e2e7c53c840d83fa287a19cc3b513fa2c5417c833926d62b24541827d0bce17a447e8243193211241a385af0b5a322c16d8aa5077a0fb4206836b06d221fc64e8c2b103218bc01c822091fb27f458a83391896179c2f4844915de23f219cc339047608e43298063165e319459cc25517712cbe128824f26c90ce61d3833917f6317c128824f1a2649b45e54b1593fa16bc2d685e70bd22cbc66183b5089233146038bfb07da0d9c5648cd1269a2c52597c5e50bce1aec9a185ad0b3e1e345fa8a830bca179c6018b3b16721a945974c038bce2e9c3538ba297eb179c2f4936f1a022a0c2d785ad0b3e345c5fd83ed07de0dac1b482af18821e3c5fa81d714f12fee2f385e918064d2c58a4b1b8cb208ea54cc41101a6220e3f28882950717942f38a830d761d8c2d785ad0f7a4cbc54c93711a8a347465f83ef05ce4d5a541ca831636303c6619371076a2fea604c06904712fee4fe85af0b5a33c46048aa507da0fbc1368367072e4d045fd4c0985a60b34643839719512bce5e582551a252bbe1698b1495332bbc54c89fd072e02dc9a08bfb15e6302439a8c9498130924125873b17a12bbe54c9371150627f45778c07072e02dc63f93411786093439d8cca980f33142d785ad19460fbc1e08c038bce17a458a8aad086e2dda577ca8315dd2fee5fd824304922ee25fdcbbd049e312a54cca8316364dc46048c1317f62c541698c1d1532300a5fdcc130b5e16b460383ef059a4d5a541cb1b1a2a17942f386bb0ec61ef4190932f18463514686813917f6074c9b486ab0d4e2a0a9b4c5e50bce2a143548a90a65f1d8c9b9932f0bce4da29b9c7630f664cba68ac7630bce1ef419093731846343409c8bfb03a6293a58dd371163633c468a876b268634729bbc6750d352c6e9b88b1b0bd24ddc216843708662ab419c8aaaa6ef179c2f48abf0bca179c07f8b9296374dc458ac5e70bd24d5c19c8b2b154210d45894aa58bce17a454e8aa516362c529bac1fd149d4dce2f3936c867316bc2d68338a6e3179c2f4936f876a11229b6cb250f6a2caa9b5cc5b1986090c64353698f722e8264acc950eda32729b3c06304794d9611d82390ca6018c5e8536380c608e2936c0631a0b194c11e4af195e23414686876719f92bce5798d0d19fa1d9c1bf8d0495e70dfc578d26d0ed61da469d4aef99ae1dac6674ac9858228f454c8ac915de312c1288c9095df092c1218c649593314c665824718fd2b162f285e7158a2b242f285e7158a1aa45784ac58d4e1a945624ac78bca179c5798ac70d562bba9b0c131062d4d7e090805700f54d3e2478514983b30749a6d34d05b64d3a9a6d34d1989307660e8d1705b233429aec57d16f54a0694080d2a6b707d454b5359886a10a455653578bce17a458b8aa1085e2caa9aac1cf01a54d4e02c932ca6a3109c5bb534f85e20bb4604839718fd4d3616e82d718260e5c645534b885610b455f53498cb208f29a3c2e5015209a29a2c1ff157108de02c8236a68716b42f3859f0f7a1c1c3c753418bca17a402f811ca67f19f4134533d8d924cee321866aa673047c07753378bce1ef299ac3a708914cce02d82ef26594cc603180269637109c58d532f8bce2e945d187b517394cb63238234a6572e840fa8a7a953b179c2f48a9ca65307d45704a998bca179c34286590d7d28f62f285e70d0a193435f4a29816e1af2503c66b119a20a2500c05f022927f61dc8a01140e))) (q (q (ReplayFast.packedGroup 6 0x9e43088342921718a4268890aa89b00ac30f84d12897124c22d544987be1af2033c06700d615cc0d985851535511e3068240a88b05ac2018de2a8871a2413b544197361edc5cb543f96521ee4593543d96c61ee45b2543b96ce1edc5b1498d876e26329cdc66f0cda4622234c7090b0a11a293ac57724e917262bc85c892c304dc4b0526b8b1649aa88dc1c124190ebe344939a81ef0ebc1ef80f7223609ea967c521259d485e3d99216a873175c3c3490b806e242a97ac7b725e945f638b917c8cf7113c33d44958af212526e5c7b71b9550de382853a9b571db46d5543586e650ce3738712908f27ec3db89f6901f211c4075431a276284aa17c6650db950b614e8df4a8571d143ba54298a4e14941a047998f36153c3cc5427943e1ee450e5425969e1edc5a54ba7a84a2e9c3dc8ba4a84b1edc3da8ba2a6ff13049bf54238d261dd2a10c5852301505e2bb9416a83f01249c2541d898a02fa92bc52324ad506e1468fc4a83317143ba54178dde49d2a0ac6570d71504e27584c10a3550463fa8890a81f149c2928344a38317948e0453d88d614f2a06c88d11d5502e18680771b49502603b8498a79f0c0c9e7540783ea25628cfc565032a467aa02c4870ae5500e20192c8a8030fd420b92c90e15484e352921321654e262e19388a7ff0ff438553fda1662d729fdc6a514e14fe60b28530a7ef00440118180a7eb423407a53f3a2fe150c2c190caa7e3144c5be53ef82aa4fb602681888797013c1e5440f9002103a9f5c5270b790cee026822682ef05dc19d53e98b1605ec02953e7a5d61b6a9f2c24926a54f8e06081d8a7c307d453753df95f2009a9eec511171d47460c7843123a14f3e07f86a9279d4f6e53293d983fa28429ebc1f514d9457e0c781de917711f48af45cb8b9622ea89cc06b22714f5602f80268677071c19d53d389ce48ba955c6250441248619b85f10441044e034811280a7119c49092ab257a014a9e8c4df0b794bee23e92faa79f1b6c48684f6a79b13fc2b944d38b9e1dd42cb84d295131a4454453cb82aa0fca564c43515914de69bc85bca79338d46d681211ce54f1e3938af6a70b0acc9c2443b8e4a10ec91c53c5a05a3b741a78f44a7871f143f053798eb64de49e0c3ef0d1213229dfc3a30ae54ef62a790b2a243114c89053bb8d2a136245dc1671175454e468805922a54ee607f9234a40303fc0ef920124694ede25e88ab118a15362a690b2a76b140c0a553b380924e029d8d297036d346e30784530c26115468d53af815e4eb602f8112988f31e4623834f19d94876028921c8b3b15542ce53ab9c7211c29d4c37d274f013411653a5815e044a9d1c15506854e8611c823b00da44429cfd055202a0a4c7a8539d8d2a0c2c0668e2ea73702f413d539995fe16f2562c2931ea513765628d4489af135c2c784dca21312a4884539782aa0da41a053958eda41e29c9c05f01294e4631d82b919391e463c8840aa71f0c24807538d855e4e129c5c7250f594e2625e86ab270f4be43cd5385816603c29c1d1690b394e0631d822ca6ff1224285537d8e9e1e32834c5e5090241a29bdc2230591486690c84b883171d140c553798bce1d6c85783eea6e7097c1e75371924206da91ac6a922e916462c89234a6df3c845888fbea6d3333469586c91a6d4d9613c8603045d4d5e22985230ae54d462e1913aa69b037c072802695f3161c0bc8af8a0bf409c76c835320bd0cee19d815aa697155c2b281b6a5b74b6c9a1d343052e09fc7f05343a02a0a2c7e153419c6614b46f04fbb9f760a741418fda9f77402c1488fba82b706440ad532f9fee3c74150900aa61b065403852fd845218ec3c352ed9b9241841298f44a56b3fdc7ff852d1d6d479e2ad91e692c3017c01f809692bf24b48d883cc810b257c4b08026810745d448686da8003020c0008084a3571e6c8d59174a4d7065404581b68b93172493550b9854642e2869c24b21a54a1e3db92fc958f173c943449b8af2126a562cac5158d10ae2159356a42b0a0c98650838e2e420a906c19903cd2c4613f8b10897f113c25f4f4b8bce3d2a29cc5c10a710f2e31c83caa3c302cc97651438086089a896c19f2429446621c91e0a22715ec906421f840a087a470c03711c11e6635292b50f311b7689d88d912121b72834c5212225411e23e84f08a0f16f405c8506914712f44514fa7838a17a43aa85d90b793dc60e281e689e712f42794f4b8a46114c2c68f018e3615ca6e5c74b25f93636383878899cf339c63483511a7522ee37988bb0a6135f6823905509a2391a66fccdf1afa09341298f00835306a42b94d8588b241a268dc6b70a1534562dd878c99bf372c7d382451e9523766c28cdf11ba3bf41278d8c9a2707d449d4d0f8a46114c39c872b0ae5340610a92df05420a1a1f0c3e10b79337e6c28da51e3e09147b84ccb99961edc66f861a99e3161429e4cdf936e33442f385230e36114c2c685730326301a668c95103fa2572665c9ab0c351dde0c985728a7315dc2f543cb8a7211da1e4c3cb0b360f223b8c7710b221dda662c6930db132fe05b925a997300540764c5b98b632e414982a1199d32e6629829b18d1328e5738a97086a2b42598c3b9166132465ce8abb03ea29da08ec00b001a0472625cabd03ee287a5e8cc53199e0a2c65148d1840e23425ded143066d) (ReplayFast.packedGroup 6 0x46d41ca50b7836606ac2b9472384762c6c39190b6aa4b0c9c2128f7c90f321e48c68394893701e40b2849aaa474b843c4552187a20d9419f551f895219c2a8ec4e72211546e0a384e701e5138e02584e2a14f16f43a790a6aa3315cc1d692aca92b051c1914913841202a402b87be919714b4314814f12261a5ca4a46af91961abaa8bc58722f5281e1268645092600c4314888d11a21a54503511d80764472a8ac061035a0252a89c1e70881322e0a78c8aa27f02bc89f55118ada1d02a87c7410e3e1c641a04a2789a214b4513550d8a5a00ec87ac14f0dc60d4c87a524ba496087aa7bd4f70b914afe02892beaa1744b42dd9208aa132eac2b95507915a22bc84f918d239e14c2a57d4af0a71505e84f9416aa0b212c45a55038d8a1b3c697550199821db466953ad80be00fc9d6527f8ba6102493f54ffa2761aac46988ab22e247e68fc9046a9fb1764a0854fb82ca14baa7cc5d70e0a1e1aa7bc8b7115648aa901c71b240553d60e285bca7f317349fc54f38e36481a029c17f00a553c63869420a9df16ec0f354ed8e1a47129b9c42d125a46c49b9549f8326248ca4f91b88d071a0c26454eb8c6a1d02a5ac5c32969489e2ec9226a9d3140c35d43898c760e22a25c6232895539e0e2875b087a0fbaa53c6470cfa0b8ca5346d78d221b5aa72d0d91066046c2fa88e49f9f3f3c7c682e11cf1538e82c8fd505c63e52554c3030d520bd215fcaa9057e1c2aa70cf4b136d537e2928342a9bb064c0f354db860a2ca2a6cd4d915c60c2c4ee54d9860e0c244fb40b98172045aa6bd0c301b5535609381231aa14c76249931ca9a7065448c54d18142048c5fd54cf89a24c725fdc2a30c562fea6ecc2911e0d019625180650919357e6af812d1bb1505658b8aa1084e2c4a340c5730d025052a66c197032611028cfc191233d193e3279277093e532e2c28476a28319c438f91409e1704e40f34b119e1649f45888fb69e173c6479b82851e1553260e181e6a72b4e5483d524d807a493422d54c5835e5312a63c2b722855316020813d272544c69d083ab2261530e1ec8342a98318ac1519318a97f064c7b853bd915645c49de54238ba61024a1154bd80820622a5dd165158d52e684d92c492bf0c9c4af91f2a6e706f41fe9372a96f1d2420081bd079952d635584bd25f24c2aa59c65d0b7644b203ac075226552c6037823ca95f516446954118eaa105c3c653478e2220ea9a2c0e301d6009a928c44d24a1443688688e48f5b1c6c3d64bbd8bde17ec5de8220a5bf1e8c35d5163974e2e745d087b3173d439633c9346a04712a42384f2f8a5a447487286f68abf157c1d58e98924320dc40c885b12413c9e0cb858b278d3b5615b837704513b2e0518ec58cf209aa74cc23f048201b42b94e8d86b62222611d163089102c607680b103cd1f1e3e389db93b6308c4e749db83e607d44fa47c7945a4d144ed44b7802a003404b44ad8f8e12b425b835706923b2a3e3c7c71d1a3cec1a98f269d1b0d2c1ac8f2e8f8f3a34747834d1d3112de2568ec506a23b52256c35b06aa0d3c8114287802a003404a4173a5be0a1c152828f1bdd031e3629376818b050c01f84ac818706d425b809a80130d6c29682050c5a11340628221018600243e388950fea42fc06881728187030c063941102e50316296844d102a206c40e87bf0fea224c0b980c5217d05c60a78170a95b1b8c19a54ab815242d408287ed107552a6414883d294f08d40018268a94b16ec0f752718f6a49c2a51c8d322e247f23ccd17111561a94a2c81dd0f31528602f92a4a93f04fca4ec1c103cd526e0ca810b03cd526650d81ff1385448e1459122a92f27940ff8b489227053c29686e302e2244c37c549582e25046a08845ea927053c0b6548b848a093c7bc5219a916486428e5491a922524c74d834b1e61524e1aa83491d99524679e8ed7069e4092a47cdc309264122a46c48309710dd61ba8b06a917162428e54898016005c0c4926aa90f0cf48628157036d52160a981ca952707d45495483904a52061168637097151fe05b827a8003188c2498001261e116aa3ec2c5044d37268048f9d0496092412190611b923d14a3dc04328f318dc1165477816e09caa16c5270a4206229b8c58702f64dc29d3c6e7067d4de60df818f084e077a1c4c389274d4bfe02b802b024201fa446c62311a2116c4468822853f0a7ca1652b7887a07143ad85e726f1067695b92ff033a07ba8e2c5872389014e2c18052a75b04dc0578095004e4eb40e0815aa8eb1a1c13c547387ee097c7e34ceba85233aaa2cc8ab22e25162a38c23105e94ef69de8794a8df005411e536586da0ac41ec944f068600749b2546d8066075c069546b86fe4e02a34c2512631519e05080d69d27016c16a82349bf3018c04c4de59bca3a4c6ee803b1bf13a4e01980371d254bce0eb8a48853f519c14f8293052a391214fd4671c5e0a7c979546785420a8c14b8e28a85b519ca168df1054a4bcaa16c29b2859519e7908dfd05323cdaa32d1112489436e343827482df436c0b7546388323632a30c5df0b8648caa2fc5d70e9e1e1aa2ec1530301516e29085250e2551560c9916328a9516627b84f50a9e47e2a2bd14f0e4a09ec34387a8a8ab064c0f654538eb61ea2a28ca5d169207d45535447801e002ca238340a89f003c00683d90562)) (q (ReplayFast.packedGroup 6 0x2efc8828cb6997b4a2c65b86cb197955eeab6827d2af555fe127802f2aee20743ec9537180a207c466881521b2189499e8cb7277a31ec02c864511a201fc182866aaafb55b410a93d3058555ee26584e7199632ba882c02f049e55dc40b884f102a4364ab6827d27ca441463d8c99195555e6ab6827d277a54b46028cab05b20c3a9f2c2d727c955deab6827d210e18bc3128cbb0e6e32c2abac7e50fb2034c03d81f1152d4f4e29093d2961b14b42688b0caae714842938379297955c61bc9520aadb0c6cab6556f877a322a446c493111955b6650870b052e32ca65ec73b1979559e093807e93832f949af8c05185a073c096814113814f4e247849327a632baa9bc057025201faa90c047285917b616a85eca7ab00fc2918527015e4f52a86c8270fda0412a7fc2811c890a3614694ff1c2a0a3c71454ff854a0a447db428d9c5e3efc1468ffa9bfb37f414a829d05063c426fecdef1bfa09fc7104def850a0a5c6f754fb852a0a7463354eb8c02180c35b54e19f6641ec1268dd68a0b17942b085050b792e065c08459173153468a882c6a827504c28e54ab94520f861f183e0a94b1ef4398878ea8d3286ca2cc9f503f629d29a0d3411c55493e0e2924ea89f11c491f94eaa887492491153f9892611729dec0af0276140c0348116a76f0ba4a554009807200225fdc03517f54ebe01a94d0954b00cc552488d80622232000c0310001332e01e8ccaa6bf00ac9af497b856225ea9c4c62d2a194e1e2149536a69315eca7d51238c56448a95dc29528d1117e318845e86df0a141b74c8b86a6322a948c39f2a414a1e09b93aea50715ec9fc511d8c5a44726fcc0431bf10db61b6944e9a37346c0125271808651aa921c2b9195147e605e944288d3175423451998bbe4eda22fc03d08bd43ae36d92eb0a71112e2258e989f4f064c97b91f49e5f00fc91d4cad807e02cc6564d138cf2028c4458893112a20cc47c87e704d61a7420080da999718c4948821e97eb018c9a44b2fa0f23d4c1298dd2935f01341be8226933f18ac843436f859e02a447e415986de0f6c0ac908e93370d3c1a98f568a7b175429e497b86ee25ea4cbc62d1e5d260e2f485bd0aca07a2010c211001a008405b90a492f708a41138603001a09e24a4d47704e6070c0f549478c564c6a45fc5650b7918662c58091036d17b6121812b061e214440c87c5210e17b47494617839e43aa309cbf5165d183e2bb88be8c0f175c92b455fa30615c48d240259356301c012899724e226da012c025132d11462b8855e804b0094603899b133e114430b86190c0e184c30789ae88a3170c25e894712f61c5c9c38451129125ee228916712f5251e21184510b864a648ea894701f215fc2f588d328b22526352898288a3170c355893d0e8a332c9c494ff084610cc94c80f928b252bc4698451258a16242bf956723aa2522665c5c30a92153c4d9c5eb243642ca49fc0f928b124f62e184bd25f24ef43ca88d30a9217aa49bc589097102162e184bd0e8a4a1a012c085004a24dc689893c926f24fc01280210036490c49b4965999625924b1c7171365255635287170f2924fe012896312aa07fc49f49b38d4a47e2012c025132f258c4c949818cca4662012cc07133e11542918fa724e226cc8b3898f136e260438b802529fe144c4cb52718e364aec8c149b393661ed44db5243822e52fa915c1ff13e53fbe11882fb1eb13406962921b245533463a485df097a4a0a4decfd520020a1482b49bb887e067c0f649b9887e19740cf94a492c7258c66889aa92db3ff41e18fee926f24dc0fe893a82e734040b9496392da25144d5808583fe2572012c02512c6174c2e6808493471004563445188a226e498389ba804b1714012496d933e26ac22889bd13664c1c30986170c32183c303895d134645c44d7896d0b1a559c0c9898f23e653824d1c9ab1346184c30b86190c1e181c4698539135f332c4d749bf8b761e1a4dec9ab137e266c28989970afa26f44ae496d83ea25b24dfc9ab12ba06f420089bd0e9226ac30986170c32183c303854528c224744d78ccb158d26f62e287490b1a07d44b695670326263ca70842924e100962e385c1004925a60c6924323e5021622889bf260e26f2012c45100260094010801b010a4c1c4b4556b887e2c0a92bc75524ad55a62c2870d0a81495e2f481c524ad559e38f85e9033e4d5aab2c5b30b5a15caab1c59f0b4249da68ac5a71a2955865c986a916552cee59d8abea4e749cc3c6555f856e54d2aaec5d722f50e0e0268383044d556e3108493223950d631d9434aab30aac62f55578cf248523e6c4e701dd11fe23e847f0f995556a358740aaa73684aa8c12b1ac1294e22c8a52aa9f0e149c052a1a54208b2aa6cd7504923be2aa5c5d92381552635294aeaa8f10cc9c45545926222c491550198d764062aa1c4ff0d75243648690b2aa83291c0695283a5062b1aa9fc193088607a2a9ed1292635461e023918703054e2e21f938aa8cb4af454f50e9a1d25192a9dc71f0ae554e625a851caa6f1c5c3a591f110ee1e7284ad09507e50dd63738374aa6b0e149705533831a23fa842c0af2109512e018944aa4ab1c6c3d692550f5554c62f38b1b274216cc910552584625492a97cf591ed60f0c7b4552d874e2c6aa95c04f08e554a60d790a30971549e8628f68a36b) (q (ReplayFast.packedGroup 6 0x27ca3c8ccb1030600e4626816d06ee2efc2b08557219e32bc25c8493195e2f943e58ca10b62168465984eb053a2c2a0c1c039189a215c0b6c039189a05b41be8039189a05b465385a10b660dfc3c78cbb06ce32940c18c2c8d3f132c90e4411877e2dd2198c7910661060e0e887cb1942329c0c18039189a32cc14d876d0e16189c0b683470a424e242088caf110a48743e784cb01d21a7c4eb830d14810fbe9f282d70492440a0c1c7cb1942329c5f2829902da00e4626818304461c2a0c1c5210a4e0fbc0c18ca717ca30b40eb816d00723134290837f19761fd465790c90956148401c8c4d194e30b45f281d702da0d9c652837f19761fd4657921d099600cc3e58ca105320d1c5df812f01ba1f843f981a529251fd62968a7287df1f2c6508ca717ca0a640b68347007231342b2855703460fbc616803303ae0d9c65294930fea1f8c88a8c05036e00cc3e58ca10072313410685230a4e017c013809f0c2d0fbe0b6803906fa31320b6c5b50b661494293816d07de0fc41cf834082db14942938343194a329c4ec85250a4e0d0c6528a4517ca05b45df8039189a01243e58ca128f232c412a8a4a82db329c4ec8cb3194e00e462685b30a421684938816d104a32ec3c78c2d195e1db4543c52d16a5291606085250a4e0d0c6528ca70f9600e462689d9148a0b144d74a458f9632846538299018230b40eb82c51489292e6588073007231342b08557104a32bc25c84931599270624790c88f9700e462689c1056e16d42d985250a4e1f2c1b383430682288e1cf83ee8f9700e462689c119660adc65382b917ca1f2c5df85b30a4216846528a2306fa0dfc6168cbb0f1e075c3b69389195e4874864812d0a26275a511c039189a270415b8ca7194a276465982b917ca16c42d08825195e13ac2688b4293b300e4626834b069a30b41c48cba938300e462688fb1976270401c89af1899270601c8c4d0b6a16cc2908c2d217a32bc29689c1196218dc654919b1daa2f941b38ca7194a0fc40eb938914d20ffc52549c1985a00e462690bd195e14b43e585650aae06dc2b085570f96197c25c8bbf195e124c29081a514451f2e01c8c4d008616d42d985210b4251ac65d816d185a1f2c8a190bd06ee0d9c6578cb30f1e329c65283f10a5a1db49c493ff16f11f2e01c8c4d02da30b4021946b197616cc29085a105720adc5f28ca719661e3c3b681d7150e14b465784ab219105b602185210a4e0df40d78186807300e4616925f138100e63e58cb10c4a2704ab682150b6a148c2938565007205b460281e727a632841618251025600fcabb8815103e4364466897118f6083c0318027269a12dc4ec848f03ba4cf4655952d196d4f4e4e0935582920c824b8c6451d2505b610a956d13824f4c02f87cb196255d40b68247012a31ec1db936282db00e4abb881d112655d4a958caf042a55b44e093d300be1f2c6588625012a025c0d1848f08b605b49ea957917c905b601c957710361fd49aa8cbb042632940a7834f12e205b41bd81d1194d55d6a958caf138200fc5f295752af313446595575842a55b44e093d3001a55d401f8be5039e1684a9585b109d628e2abac7cb196227042da8565048e31ec0899363074e07a2a95c9c126aa32ec2908045095648b29e9c13d026e0b0a9aac9c127a604fc9e9956d04fa00e43e58cb10c4a0d6c110881d0fca27046029355194205145528be4a6ab4f4c08f956d04fa00e43e58cb10c4a0d6c110881d0fca27040a18be501424d529e9d56d04fa00e43e58cb10c4a0d6c110881521b24f4c657957518f61f2c6588645048e54ac6028e9306423282a95c9c1008a017ca95557593820114031952b8956025a9e9d56d04fa00e43e58cb10c4a0d6c110881d1126206c3fa89c10a5a42fc88e848f09961484aba89f28f972704ab6827d0a424c14657803d0c624f4ca958c2d0e6e32ec29689f306b6088440e88930f9642fc88e84cb091e55d604d84b7034605d4065928917c954ae9e989c1035e12d404d53d3842a55b465e89c0a4bf148429381af0082060a65ec149028a0b0a58ac48f0135270665e8ca1220a32f46508321177e301402b89c1197a3284017956d04fa16d42b2811f028e2f940f380a124be091463d8653192a326411e83a1195632940ee8b1527a6088430e86312a3e32ba9e9c3510e6e32ea58ac0a10a42205440e87e90fca040c06b80d309da132c58a85150766522292fcbbf005e55b413e95772aea20724e0cbbf19622704a9593d324bd54ae6588bbf005e094cabb881f119a1894a958cb70c8619ac3608cb2aa5732c44e08bbf2a56049c602552b9962270408f8bbf04a64a2cabd925f825a2f924e0cbbf005e094cabb881d0fb21f9465e8ca12ada09f4abc8cb7138201fc02b8059180a4c8c63d49c1977e123c9e98be51382132c06b80a1180a050492f49c1977e124c65793d3091e14842b285572a5630b40db81a5138155e65df802f0c4a094cabb881f119a190c65986c10cd144160a08320997b2efc017824f2aee205c42782f92ada08548828cbd180a04a4abf8c7b2af20b0aabfd56d04fa55f616a830e997b0be465e9105091e55b410a85030a3604ec1615105977e0be465e957d196e44143628cb2997b0be4ab6821505862efc127802f2aee20743ec9537180a04ecabf8cb12af632f494591059962) (ReplayFast.packedGroup 6 0x3042d885210b420cd41218249049631646318bb706f64c1463794fb070a319a19ac68504220cd41f68c8318b10fb606085b10a4a148c29085a106f6320c6378c630c9a186ca7d8c670c6a0e162758b0d18c10cd61a38645066a0d941bd8385190e2ffa1c2c3850c8a3a4c411881710b24aec62a8c6f19160ef496b433598b2303414a821d22523a4a014c00500021a14108888706ce0dfc1bb83352a5a00a466d8d03186633dc642820b029e00cc125864507da303405082d500b63a4c411896f0f810fb601982110d0a221c67b85230a42149c05b8cbf1452088c1de80271916015402f885d0f96224c3ec812f2ab601fc4e08cf2805316841bb837f000a00041088685110e16cc1f680291876310c1258c3d0f1e1db40e98a4080530ddc1bf836704221a1444381d70052102c2d985a10f1e103c1258d2b182e1db416a8a58881f28c452082d50eda3062205cc1f1a620b54356402983ae08443428887068e16cc2d08a29077a1e3c0148d391a621b3c1258a3e8053075c0148ce319ca092c99340298532322c400802887db0a6419a952d000a00041bf8367068e326c6148c8103ae0fb451483bd1926322c3b6840e87db075c14c83ed077a00cc64d8c811802322c88a87e510b90fb60eb803305320d1c48086bd1936300404f812519261db454c433586ee0dfc1b38005000208443428887068e16d42d985630aca0fb451489010762238c14c840b191230a46408c010066075c1df83352229102e14c85b30b6a0fb43f1840b10f91f8e6088d111106092c9e189708817075c2058c0b077e0e3c52f440b85a6075c0198299222a1f8c3f2888110a6102c88383bf0496338a471ccdb1a0630cc67b8cef181a238c64249018d0a084429285230cb2186c11292d691c7053c1c7824b12e2431ca5648878a4a148c32686370c3521f65fe8c3b10fa30f2441ccef186a304c608487d824a1b3c869485b987a134461c4839852a0a6462c426b876a0d12002c00506ca09aa310c035006630921c2c6250c4231ba19bc61f0d3509ae1358005800a30c41c283368feb140c96f46ad849628c21c2c0330506028c1c2834706ee0dec62a8ce90bf718bc11045f386ce30922f8c3a7181109ae12e82f901820d9c15f402990fa43b2002c005078616d41fa85b304ba0c941f885f10506028c1a3826b185200a416882cf187e4c8c5fe45f18506028c1a381d7146a2404180946d066b220c205426b868e0a0c00283c301460b2c014c2651072220487640058506028c1a3826b078a001401a8335186630d41bd8c430c5e088440a88171066213c0148c3f2a5a30a412182cb22150cd600280350506028c1048347029e17ec01488371076206442d821d0442094412185f10be618bc19a8711071a01543fa837b0d591fd66428b5719ed1ab66988b57193517ee00286ad006a0a0c05183470fea00d414180a304a2090c64787370bf6326a356c005006a09ac1e2828301460d1c3568cef06f617ec68c46ad800a54b435647f5870a4c82356c0350506028c1a38cff06f635042fdc62f04420e161c2881c800b0a0c05185fb0d5a1fd433e8029106e20ec051825d04120be4060834706ee0dfc6198d030066053c0028cf3058a42f2002c6e310b61134316871111c6190400247f584d60f141bb8cef2a5a33fa2fec5fd04d11ab62fd826b078a0ef414180a318ba0e9c22186ad05a20b3c63592c717fd1ab664c8c630f260e9c3568b1b18d51ab633e80290d92190c41e88870d5917ee2fd8c49184a00cc14180a30fea0b2c14180a311fa319a3c8c24b18c517ee1bb833784ba0be406082c505061c2a135c28301460cdc13585fb06ee0dfc6198c851a060b2c64590f304c917ee6248c59184a0b2c1bd826518de20dc199c85b191509ae14180a3068e085401a826b029e0cca19bc3370506028c1a383330066053c13585fb18b220dc1bd885b191631ba2fdd26717fe4c8c0148c6a84d72ef4490826a86670a0c0518347186630941bd8035188618bc110881510660ccc0148c3e866f0cdc1bb8c32866f0a0c05180330f22053c019828301460d1c19b85fb04d61fd61c2883a8f970ddc5e3433390662004135826524ce17ec1658333066e0e340a78bfd258e30a23c8c85d070b1f9430b4183990a326c1c28c4882db03042d084570b6213ac2908bd3161a2ed201cd0cd01ad00a6168933e800300e4626816d000200a41bb947a805300e4626800102da1f2c65085b10a4a148429385a1196200a4657818317ca49c465d957306ee30b42968cb309d613445758b5104960d4c63d8ca507420d02014c5210072313486484ab000305b43e58ca1007231345df83770052068c3c88cb104aa060c5f28cb3025e00044128cae800313440004791807231340b68377177e1f2c65085b10a42168431b873728f232ec87088252752002c5f28caf09d630b465984d10a5a2bac5a8824906a631ec65283a116ad00a601c8c4d02da0ddc5df87cb194216c429085a10f2218dc39b9479197643848cd8825275200a45f2827d195e13ac616812f196613442968a27217e2d4444a81630fce03723c8c039189a05b41bb8bbf0f963284658825503062f94097879104fa32cc30f86cf0fea32bc249944d09a2221644988f911de4c4c33547f5807231342908527243a432402881870a2630b44e289e702ce))))) (q (q (q (ReplayFast.packedGroup 6 0xa40028183041703042d085b1082213ac67d8cff19e61b142688aec830703042d085b1082213ac00281d3147100160c180050492090c01482f9018216c429085a1041630942fc8c6b176e319c98284eb18c218a4268816d11ee430485f8c6f06f60b249798c588417082c1fa8183000a092c103802906ce0dfc18a8c3b1a5e338c69881d70c8e1b8c1f64315818216842d8841109d616cc1fa878f062a30f46728d391a42075c9c487690e7634f218ac207062a30fc61c8c311886191c33a844d0c5205b437190e2862b075c18a8d411a4a0b5c2688a50862b081c3b6862712ce2a042688d2319c2191c36286750dc643ba105c0050496081c0148377186633ec67f8cf706ce0dfc33a86470822336c6818cf30dc6189c296844d1192224c470418385320a74a7d837719f50016002820b03060a641bb8c848307082c0028521030643242088c8f095609545dd4183800a324c1058215185200cc0148c97191a18a4268816d11ee23e486087e5217e060c0eb813101b9082e0028c29006600a464b83470a42312414a8251049e323c5dd9305191a18c4110881f0f9e324c0b6c6c50cea134434d400580520d1c2908335006600140b6820b160253ec198824f062a27f4982838d081e22241c2881d1836348c3f280a1024a134406b440f868e34841b2837b0c62339451e8d38870b148498283470c5622243628675103a207c3f287cf0d3613445528c14862b0d1c5ea8bb317a6049416e88890d8a205c4278314866353ec5808c6b17fe049416e833110a6319c36283148663049405080330fca0cc4630838529f6035a1c2c4d118cd0cc63f281250142148431a94fb01ae132c811420b800a082c1da936282db001419a8347107205b4329838503ae082c1989362870b31641288cf686630e341c283a1074e31541988c5c870b0e3412883a1074e338c6888331877e0cc2105c20b04a2093c5e7420b976e0954631416d800a0cd40149367047605b40eb8385074e082a1c2c40f070a31aa207c24f17aa0e1616d8a4e82db05b462c420b98ba093c5e4416d849e2f1a002c38526ce103c002800106fe082c5e38bd317ae0ac414e90bd02da2f32105c40f06fe0cd412a8377006633ec6818cf706ce2c042088cdb181a33cc105814f0142015c226852d0f7e222c470440f800a00041c283350052103c1bf81d707ea08442d985a10f1e51bc2918bd517a62f5c3b690ab14b20b745d945238a46149c0219330844b089438545f38eda34c2207c25506fe075c14c8033081e34c41b38b01082233a460f8d250416053c0508057222a1134523440f8b4216cc1fa878f03ae103c580841103ae14841b385f319ca33843b68c368be704bc03981d700660be406085210416053c2f9852d029627ca2f9c2991a4230543b680a100ae44544b38a468823148425490c8881f34bc69586c50eda2a3a1c2c33500521904329838504aa34bc1b3837f06ee338c6988cf704161b8c14c81d707db33dc69885b30b421e3c69586c50cea1db4313869912ce438a1c2c653066a00a42d985a1070a2f545e787cb07ea0a640eb836706fe2f145eb820b0dc62f4c3c7876d12ce43c21c2c6530c020cd401480050002084417c85230a4e010c031822b004e0ac405b83851a6e33ec60c936907d90e1600280010c02010c11585230a4e0844031802704da23d405b82b10b6616841c28c0d06ce0dfc1d38c0b0f1e307c608876d08210e1600280010c02010c11582b10ca60cd401483851a5e33dc36283ed85ba075c52b4385800a000430080430456148c293821100c6009c13688f50562027c13e8641066a00a430f838d068e0d9c1bf83b31bf2123c1c28cff19b6340c33a82dd0416053c37194ad10be25fc47343858c3e1b3c092946d0fc223b43334335805200140008211068e16cc29185270b4230fc19a8215070a194c61d82550be62ed41bf83771862010c0318c431866082c3718027053202dc61e878f17fa1db416e898521e10e161a3800500020cd410a8029187e08442d985250a4616849b38bb504aa17cc61d837f06ee30c45808637188630cc5fe861b05320b7461e878f0eda1c2c1378c9916320efc61a43358a421884612829504a2093c61d8bb516024c145fe8c39014204943188221103a1f9442d80d6805300a419a8c25070a090c1278c2917ea2ed21c2c005000200a43108335184a0a5437a8bfd068e087440d88171102213c2078c29070a0fb41de841321da30ca19ac3350deb00a4002800105f232fc0608a2908260b222fcc2430f210cd619a802905320be406085f88d5b092c4b845f987ea102e164870a866b00a43108521066a09f420582070d5a2ffc62c836518aa0284092805b029e319c2fc824904962edc631930518c2113426890a88bf302842fc87dd154917e602d820721b21efc2fc8e928d5b09f41a38243043a205440d881710022444427840f181a104c1b2837b1832302c60f862b029e1b8ca56838d071e304422187a318421d9c37a440f85aa441a205c33504fa00a4310800500020be406082c908261a141bd83ed1892326c6008c9301420494746881d0fca1f6406b84cb09a23234205800d04f5102e290910908e6323c24784ab04a254dc5dd43ed8cb251bc35e4335805200140008335070a312414a870a870b1964a37925a866b00a431080050002) (ReplayFast.packedGroup 6 0x460088023031106a60d8942d03512b5e00b800b0311291e2c38a98947b28f45234ad388b2135a567c7b7258902c601f8f2f016125c66fe8970959b09cca3b8aa58176079a54cc5d7219e5194aae45438bae150a549cead053a377a547cfc31c460a747f04a5f94be0a0c1488ebc94bf37841428de894b309fc1428f5292e325c4528ca5105463762528cdf105163852523ca471e35292e51982851d2d03b600e800f01d9291e802828b1f71291600692d2948301040c04a3d947a3d0413f8fd6947b0a1494a4a3b8c76494a51cc59f0b5a1e1a51ac28b1d7928ce7588ead052e3a2214ac2f91c020a5c14a8e589463542c99181ec944f44449b34a098eaa27f62ec878e93cf1c6c10e87aa93b347cc20094ba93af2a5c9948a36938b2a4c51949c188ea15024c2c74f0f761e324b8cdfd1e423efc1448e2e911f4af411345f98c52233c447869c84eb17e456741c984ee47e413a81c90b790fae1f5939892df054ca4284150311259e4b3896f1e1a0a446fb496f85460a2c70d49679c963d041448fd6924342348a44901a93207f4a3448eb887a493a473c05f0a0604fc46448e386e64e02470c6c126ed233e314803708b5232605b8116904301ec4109352918f18941299086911319f41718268910f002c23c488383fa01ea440d3d7156121f62f385e50d751bb637d86ec90f300ac8a9483982724a923abd43f16491bd62c285728d3f04e4190469b8f1a176407743158f720c52327c2c116221c2a277d2b1030912566e08dc30ece36f21e2d041078a4092225c327081d109e0059204878b0f147ea440f884a08c48da4315a9722b1a10ec69b062a1a7c3ab874f0eb610743278879043a103c1c6833f0f421004193901d084a0e343ad85bb21f65052207c21d0f42193c34d83b70b762d840fa90fb1555087643c864f0e9e1d6c20e869b062a1a7c200821d076e2d8420781f51555103e4c683b7131e163438d87570eb21d3c3a185b30b4a179c0c9857316c650f43078b5f0e12186c328848320a22d643328ad0843b21e4327858d0e361d3c3ad841d0d360c5434f84010eae1d642d985e7071a0c9c19f84270326125420787a52042112c7bd821d164d12562c6871b03260c9c812838d0b761ee487d87590eb616cc2f387a5089620e2213c69b062a1a7c200875b0eae0e3419f874f083a21e41938cdd204a33640de85d30b6e1d0c43e81f5084e4a143e389ab134e469c3d2887b10ea408440888c7123a4de407c84ef171e1444287850b173a2df45c2847b090e1b1c24a86f5231121f63ad8757067e409455c87b9157500a60148d8890f3193c2c6874f0eb6107434d83150d3e10043ab87590b7616cc2f39451292e064c89690fb2936248c0f3833f167a1e9413d8acb255a2c3c1188f5d1f220504168952e8deb1c6c3a185a5172a161437a84690f622e143ba885f8d222e7242dc16b02c6286242cc00d238520e65b08b25064e408410e8f7a8fc7064ca4d8a088f230c9c5b0469f8eb61a7c5b947098b0a1bd234fc75b167e1a6c34f875b03ea2dc234fc75b0d3e2dc237ac7910e121d0234fc3150d36101c18a87b90d3607fc0fe874f0eb616ec2d985e7083a2ab44f58a11225a526c0c990fb0b1a2d5456a92ad0f423e541188b168d371a6c4ff86f514ee1a7c34d89ff14ba0c543ad8a6507f61d3c20e83b714c20c9c81287cb8f7229d234fc69b13fe297418a875b14ca1d3c20e85bb0f421bd41db869e8deb1d6c3ab83b7067d1a7e530928521f628b215fd47d057d1a6e0d1864f8b76184c89683ba8a47193c338416782ce29ca18ac3150e9e29e218ac69f0f96064c2dd83150d361d3c3ad8b7507f210743e586f50eae1d643a1938b067e2d9419390210fc6108c84b852316511f8e3e5840f0d3d1f2e3a78b9f0e9e1f060fa8abc8f2318d4319917a8d3f1a7c3a78a1e8deb1a7c3d2874f0b76287c37a90fb15791bd63a781f5173d1a7e0fe874f173d1a6e3a78b4c8c43003c04b4617876e184a225d111089517e6569832715ad148e10e8878805300a47c644ffa37206da208c4ff0919103e2dd90fa86f70134a3c433185c20ba47c843158f4207a210ec2ef05c639d4a3f8fc6830736841268ff88053094c77c40098a4e537a003c691149100161a380050306188418a8331043a205c427936106f60d1c00281830c420c54198821d103a1f940148131000e540c3628c3f081e073c06e400785f2148461e9369039e185c39880dd0006001c69c84cb00120e1469043ed825e03721bdc347000a060c31083150662087440f88cd0f9e00a41bd83ed08221b2c3688d3688230014571440f8a42132c26883851a450fb62908d431a7a18ac362867502da1a6c69384cb070b18d4811437b86f634cc6a1862522010dee17c8ae30da24da219ac2dd06250cc60c18c25039e060c0148c6b18ce1b140028a3e862b53ec0c1c37703060014014831506620cd461d81d7146d0cd6014800503060ddc18a8331066a28dc0eb8c3f187a0dec321861f02da476c87f437b8a4230fc61e8c390c86487486484cb091e47b219ac2f90d9e4da2198c52119f633fc67b95030cea190c30f866911d6233c0b6869b0d3e33ca18ac299053a33ea105cc3d1a7214b4690418386ee104400280290416060c42d81d7147e0c546908521147614b41bf8d38862b13443628d228307)) (q (ReplayFast.packedGroup 6 0x14842f48b7d03f627d42ca8b61033e1c7c8b38573164a1074353954320b116565ce8ba10a1e16545c751a38a1e2e3a2cac5810e2e16528cfd1712106278a2cac6a508fa16528c2ca1b157244040c98ba116924a345b88b2508662e743539083126247247b880f922a72b84890c30328e1442e35580fb2355441e94689e8a2030edc5b050ff8de6174c8ad50f395564a3455f50f1a8f6370a877c691142943b61519016955f067c21f8725155d438e0a181b6a1c33fcc1a78f249a3700940868d1a919700ec46547a7a5ee4f7a3a6c0f30baa4b3a22ad0f902f24482229c5e908a611540129357021a142c3d381ec84c71d3413183cea18f1d14a1142a781a21a5415350ad85060f3a260c4c10e4e47fa3e6c04b0f99265e01d899692bf1d2c4af48e18c3e23826f7c5d909d52946528829d1bdd42a631193f8a12f05049454cab8c6a547a228c56508a12f3e3ad8caa856b0ad45e748c7805e231a467c4d1119d1bb638c86ec9e5f04dc79750878b9a4d22811c62525753f0e2c38fc2a043012ca8e447f828246ea227c44f08fd258e3db8962a03b06cca94456b8ad6467a4afc42912bd34062be8d008b9715ec2e550099da2073c7214387a2aa0e1c29d4ff1824a359229ec17f0a793f1e8ac84fe8e4f1794393940489ff064c49184fe9863114c22a8c3093830ee42c6833f274e521c8628605012650844e04523893e148a495c7050f76517a48dc521123624aa7e1c17b0a793e7635486da9bef1c142348df69ecf1aac66f40b9838a17a405c4df79bee479205cc71f01713c86035850911911d7638e918b0eba468a78dc6570ae53c468e0875f0eba462ca024f0d88ce150273ac71f0b0a148473a4f078d565514985490b8326248c2f481c50eaa348ca4d85bd1216132273ad131076138662eb870524493856978864e9bfb05cc3854df78ea61f2438285850a424ac49fb815123be462c93b87409be31d54a7c4dd98cba0eea6a8d08f2565350e29d86708bbf177c9194d1189a23e2a610c1930bd2491c6108d11004d35062d085b109d534de2da81ee9a5f1aaca5740b9960a02e42b94d23821a52fa68cc0e9244d344663d94d299ff15cc88894b099df18d43384ce384623ec266ec19303ce169c3c34cd986fa0b1a65dc277001a08aa65bcb51200132ce73791851f6d32c62d1868a995f481c21e857123b132ae21e81c507e512de01f84b701dd2a9635e8a291549329e27084e90b793296160885b0589328600b81912489325e16093b30589323e38d92070c2532260b594f698af183462b4c87a3124882641c2312a4e3a7263dc5b503cd31c67c686cd1f1d19ee3a0865f04ad12fe25f867a98df16243a04c6ba22e0c6c7564c578c221ae262ac6650db5313639e85728a0f176c2834c378d52411a610d2470222009a2a6c4bd0ba21a9c2f081bd23fa1d2c2a64bad887a4a625d4ca0917292cce4d186a916652cd686c88d089eb1b6448189051156247c85684f49667466448e45058cca1412596cb3516662ea43538b2c966b2cd45d64b338d561a94599454d925a24c445088b10a99306e38b9546983303449dd4849a6e647f217ac2f5076e308217aca0918420bd442493ff16be064c1de8b970e1607fc4f98b23159a0bfc60c825f077a0d1c193841b28e63edc19e8141293930661dc8b4690930bd46108b83172e30645af8c1b037a30dc4248b990e922c8c1dc8b4708962b7a61bc74f077a1eec1dc872323ca2c8c5a38adf274e0c9c1188f869837171c60d8b9b0e961c5c97a8b7b03fe144c4f94c19972e2d7c1de87b1288230643a7946323ca2d1c59193a7064e1ec43918adf04623e0c39b86cd1f01306e2148b9a941307d455b490b8c2a009a424c40117310bd653982f516dd21163db908285eb2e0c60d81f505e91f46075937a85eb0bd48b38ab689f3105c50442f585ea171c5af8b23156e475c27c45519066242a27ccb9918322e6c2198797125e24cc8c688db15be08c48e785ea85eb2d7c5918ab723ba2e6c61a870b24561c5c21994bf15be03e4086823105f62e3435582f5109221148e487d1231a24c447f879d0aa2165c27c4c35882e53f439a8a089863142c0124c2d8e361eba613c0e123d5309627382c8984307f450c4c1b943207f45394c1997321ee45cb489fa40a02622cad2110b2a227a4c0c58100f22602282c695271d02e603585610b7a141405c4c17a496117a609c5e906820cf4a1486eb29e9216e024947882cf216c0b389fe98232cfc5a6840114b9302e6f18ed305223aba602cdc31e7a094c8284c01a2ba1e225f2ca4b25952f562d383f0979f02cc8a44bc986b63fc254acc2518aa0d4c63749c598ae309c1a98c7084eb09d454a832713892f1672b83531c752efe54f8788977b002c00a80f497770164322928e97673f4c16e8e6c96f31d541f84b578b46169c05f4b5196a23f5414c8e2496a30a0c1408e489633325458c8fc51ef20b7c8044b1996323e741668f6696330b2c1698fd896232c4458c8b5105020a6c7884b519e420a3c7834b19962249f4150936e961b1cdc3c44b0b816609e22adc55b2a212bb61bf952295d72bac12582491aa92bae6a682551c1929666a88e05049a38b2146c28d14b22bac14194fe95d729647e882991c41296614d829d050a3862525c01d001e03d20d8ca4b1d15008e78a8a591e49) (q (ReplayFast.packedGroup 6 0x28c90a82691f2a0b3c8e750c3806e0a7426888cf218603728ecc12d01b9474679e8dc3006e134446782a31996225460282450fce3e5433e91cf960239fa8e6c0a10d5a016ca8651c9827e025a8e1c64d23ed46ee015812f053a18a426880dd0fc21f743f390c10fd21f3ca25816d20a2416428a84ed0a0639fc02b80a1020a46d616a82d9235f3e5464c9040a32b052428e51918c3e134498e516f8142370c02b811f005629d406a87e10fba1f5c3f48105020607dc9af8d091a1a28542c683b7274246545ad515382664002893c0c120ae0b242688e04a217048c73f50ff89a243c62559048a1d3091c8284f678e5e15ca788c72f1d313c2e82484d1025a2742768d05911ce39fa33ec0a10242034a133d0d91066499c13282671cfe000c2fa867d046a4164750d3231f293a3e1d091909c0b432c824464b96c22c941188ae080bb192c02e82349beb140c5f64c0b95c22e741818b2495332e145ca845916f92a464fa8b9d061a2b82545cba1086a2d8251aca4f146a2992544c24515812a1613e832294ff299453d842914c1296e5328a4f084a2982492d3fb12491e463c88b70946b097c3854a338496090c124905121e23cf2492ca9114b61aa4542491b97ea3e52447d14d0b7921ce5278a65085a29ea42fc1b1173d20fe23d90b28f33173ca15469795661a4455e442f95762e942178b72800f1a4c0034427875e43f2117ca8b151229fa0d8c85f170905ce0b285cd100a4f8c48d4163836228cc13f8a34819f2d243ca82fd045e068c213827d0f32033c0c288590bae058c9838705219e09f484c878f28ea2c420b1c1a3030a175c42c827d260e1c142c290cf009e4ac4a2e815102c609f484c878f28ea05ca0b1cf0b0c25033e213822f05fa058c0678eb7173a0c2457040cf884e08bc17e87950f321f245ca811f02c6051c13e94450d2e302c06780d1219e466c8a18afd1d9e3b446b48ea10926512c02c824d26211e66a2c822e8f2b2d24213822f05fa1ef40b18ed704fa2b8410b89af1e791d360688e448d2f3a3c76982a31bc5136e1248f0485fb08bc0d1842704fa106c17e91670c250bf6893822f9742109c50d8b49045e2e1417e8795157206ec26d8b9502d64b24401880722e245a42e48b7d076e2d8421a87170f3614446fa42a9842e0c2415444db970a06ec34b8b9f0f9205749648803101245c44539101260e115c06885d122de165c3a684da8f2b2d2457083b716c21c5c9468b7123aa348c3ca94be8d2f03443a2869724fe249441f8ae1042e0aa417d8b2485fb1f1c213827d045e03cc5c280d114362e8417e841b1c8a1d3634a8b9c85fb064c4fa80d104fa47548b38f7108462c945b082fd0e2e442c5c7811115c20c6411c82311c090c7e0bc87c8845f109c5d0822f15720c7c2898b7d0a1e2e745c786a50f32240c570830918a90c7e3e3822f845e2d2450d8ba1084e064c3a6831f076e2d845708717251a2dc48ea8f711a461e562118b2501f22e3c17d82310d5647343cd431f96922e544fa80c902d6176413e8b9d06161e5418f8b71037a257c880431f8bd21d5418f8cc11c52451475b4795973a064c20d91d522ce3dc42118b2516c203e43539083126247248a9474d9436064c1178b491356269c5d08fc30e9a248c3e483b702f22d84013928d293607145b8474d94363f0c213827d0b0e08bc54c81930e9a27d4064827d173a0c2c3ca831f1c511e5613e831f10e508be5a48a1b17422e7c3ca8ab9045e2e5487f891d22e246bc880422f884e09f42108b4914363f0c234822f0f7a46ea3cacba1173e1d145a4888f172a497487f85490af224745be91710f2a14346facb8f0d4a2e72447ca1b032617a4213827d08422d244d589a7174214842c385d51bea144c23483b715c2223c5b08217251a3cf45b8873b0e6a1cb40e28f111ee246042b990e9164a2e3c86b81af1ecd37d650d8fc30b0e064c213827d08422d244fa80c908d208bc3a691b51be91d362f4874d247653ba8ddcf3d236b085c570518582aa4b2a783cf070d261a545c44f0797461a5c5c34df7876e2aaa61ac0c901a227ba439c27d083647541e98970884f109c0f8842714362e841db8b9d16c22b8459285958e2e420c43991d0884f2d243858595230a068c55c8ba11e0e0eec2138b95186a2e148b38b711bee2e3c8da851116f946d60b191b5173937de8dd8b24986b2b845ca85e10bb203a461a8b71037a1d2c48d889927e2143c5c789811739246e2e6851f213e228484384bb2481109e0d183bb033e17a45d085210bae1c7c2c28705238615cc9588b7103822c948988427170a46ec9378b8e884f4c1c41287c9084e2b8438285850e3e175c4d594370a1e37dc48d8b8f091a1cec355865719bd470e20b85d70e0a42628dac5c9116e45c48fe8b249e0f51648c245cb8b961a9c3528b208b972e443558b268b2b46143858b9f16922ae45d087450b962e542ca8b851e0e46d45b0819f0e3e459c8348b2516e22e3c8ddc54d17393c1e2ca8b8516922e7c5d087450b962e542c285210bd226ac4d38b7d03f627d48da8b61033e1c7c8b389230ae62c945b8841d085a3c1c5c7810d0e4e12240f385a703824d3401387bd173a4af435394d120b146d659284330f2e24bc8c691abaa662b822cac59503f6144c4fa459597422e743de8b49173e1d142e58b950b0a) (ReplayFast.packedGroup 6 0x4bc06e87e10fba1f9c3f287c5218220cc3e7885302ea05b47ea4269a75253c20bac29d0cf2473c82886cf066d05b6265829d02da41640978d091a1a05d482886cf04aa512c98983132092137c27282691f2a3a4c1698e7f29564102134c2691cfe0b64a96904084d31964342850314524b1c8a786be82eb04bc3268df51cfe05d47ca82492af905d6326863721121434338416d818e2384314862720a2412482d805109524e04386922c814f415c03d9001014e09f44de800309ce3d9c82486291b86000c2658ca920a20954055d48f289650342f740a7a0ae01ec6e190010006132c27390490c52029c65490510d9e0954a4788852895029e00180e9139e454c6e1407b9b86400479e824f005e000c2659057052e267c40e87e500f60fb4724407ba0ae370c03d8f3d20020a5c6e1824f158101ee00184cb2002415c79e862b052e00bc127899f103e1f3c0639059103a224c273904928964144326845b091e117c3ec82c101d208443428df51cfe04a402b807b13a624ec00184cb103e1f3c06390590c9a341c68585c10a72146c46988d509da427c0b680ab014e231433b869d22261d944e486ff20b505b640a87e903ee040a078c02f2502231a003c73720b5000e0b680f11c92415c001814911da414430f81751e7a010c98b904909a22744134848f119e4844449827d052223bc62f8fd50c762bf43c48f9515021914003866684d3025c02f910a82eb05b400188ed20a203c472490570546465424790ff09564844824400382da03c472490571b8600ac0018269023e050473f80a1127241448c890490c7a487485e8825275214a413e83471dae19f40d287e10fe605d249cc0f11c9205b413481411cfe028408f90571272123c2549049138f18a4a67493982da09a40a08e7f000603c472490572196145482484ed09a245ba19ac4a9219509a600180f11c92370c015816d20ae09a473f8121127227442689049217a209413e82ab06fa0d9c33e8fd51dae40943ee814f122509a60018dc302da425c82c826920a228dc1268f950be22bf4034823920823f541d082e7078a0fa4526431784fa08aa134cdc301e2392482b851d09523c2a001c0f11c92370c015816d20ae3cf415180030a3a145408f814109da39fc02b80a10cfa1f843ee88190fd253040818c05048a07748d7400381e2392482b848f00064744824416d84d203c4724905720020a7418b8dc3027e39fc19a9317209200dc31491db222a1f843f387c50f9e05b482c91c320a21ab47ca85f59bf20edc58d433584d20c5c6e1813f1cfe03c4724905720020a7479e82c9006a292488a84d10fc2412440c92ef2046414218bc269023e03c4724905720020c5c2fa848f2186412425490510d9e0cd22fac0f11c92415c8dd8e04862f3924015811f20ae400414e8f3d059218ac12794c1103a1f9433e80d31cfe028c7ea8cbf21ba1b1482c426984d2370c80080f11c92415c18b82c9262e41248ed851c862f09a46e180f11c92415c800829d149243fc28e426981e2392482b9001053a04bc4e889c709a2449c82484a920a21b3c4ea40f181e2051c078905701e60ae479e826913c2303a134c0f305723cf413e8dc3005e17d44a3881d0fb209a473f80570a3a123cab3426981e609f415c8f3d128e207c46688151066436431582af1faa425c82c94a70a3a3e542478b010bde4142078c317028a0c5c01f900101e603bc05982c104d203c219ac255147d0c5e82b90011b860c5c8f08fd5137a012419a811f0cf204ec73f805706de02a4167883b0fda04040ee9041106a0954124905119323e5219ac0ef013e02bc73f812900ae0dbc167883b0fda04142768518862f370c80090571e7a093c14b8947102e213c19a811f236a41443678316a36b047c09d8e7f236a0c3a19acdc320ae400479e8297049e251c40e87d9005e03cc16080b301de012c19a90592516147473f848f2a6d0cd66e18297049e251c40b884f103e233440a90d90c561b149f283351f2a39fc5809051291e17ba90ac7d700f947b697592c49ecf424482c49e1828600fc6848d0d11da41441238f952a2a278403181b5012e4ab42518ea1875a15ca607c03f02864e347ea828b0c5623b48289195091e12ac82491ed043e416440f88cd0bdd23b625a919491d3116c01d8ed684d300fc6848d0d028a09a4828824b1f2a018c428d515012e128c259951884d30514a9c40f1a00200fc82b8145270a3f544de8851091e12d407890511cfe1b3c054812b04d121460a2851c8d5f00fc0a28c0e81e3415c828861f20021b3c02480af027603c41598fd50cf221447ca93bd20b24cf432182d10a3223a427686ae90a30b2c322866b119a52a219ac129066917d679e8dc31a12343460282451f2a146428e86530e7e11442408f668bdf1b0499d4269a62a4164750831310a22134476883304d217bc2fa866a9d430b3c1658ea11cfd000e6e1802b091e3cf41519215200204bc1278947103a1f943ec80d3000601fa90acf3d0546370c015848f0952414460288c7103a1f9433e8e7f212e4164360929ea3b7123c87f8629119e0a74861889323d6049447c80a31cfe476c7ea5211919e224c47c862923d623840509059212e39fa902c2ab197d47b684b8bf51cfe3e5412394e5102a087a8f5c03729ae116a8edc4b511ce41444709058a39f)))) (q (q (ReplayFast.packedGroup 6 0x143402d80a10ce2036c31a87e101564122176c00300f6001c1028f95018e3924326905705da3cf431b91f706463f54189836b8722370a189c003099600ac18987e106310c8e155868519750c66051829101b50c4e24790c1119e12a482442ed800601ec00382051f2a031c724864d20ae132c1518035298220743f2833701b63f540508bed0a0639fa063c64d20ae132c9218f3d04563f5433c828b062609146e180c71cfe016c05488e5106e0bb4055c03d01550c4e9218f3d04563f54145864d0d3e39fca728815128e087c6e182eda09212bc677422b8d0a00ca102c0070c9a34246868b1b047a01bc036914129d61c9439f8cfe82c3047c18c414da42a1f82062c143064502ae8608819040a1134318845f0f860884294814d02c20d1ca5e8ed6800f416403d80030996415c33a800704fa02ac0628fd504120a441458e491e7a490c9c8914318be414482d90bd0c3a190c1159048818b09f482b86750996031463f914318be2bf485e90510c3a18ec7ca90490c86416c103822b889a05b64d7836706263b5a062d0571e7a0a8c0628e488157001c13e905920ae19d403d80030996370c0b680ab1faa08241488e490092490c828861f0c8642f4824948f006249449c8822720b60d9c37190248157370c82b807b0006132c57e8f950456414430f824d217a02aa115c07b15fa3e5402c82070006132c92186372336392411590bd005601348248ed7089a0bb473f8121014203543f090c10f8642fc0a7905b06d64092176c141063905b679e800702da01ea0cbc4e7209105b682b82a31c92036613e94948157370c0559048800f416482b807b0006132c003905111c223cc47b8833218203640b68dc3032e3e541768fd5216a222473f80a31c920ae479742edaab20aac31d863d20b6412485f89af1dad065e0218d091a1a2bf40318fd5216a39fc09e90ab2726025c9b181970b1644420b6c0d920b2000c26588e111f21f9447b90c111e6436403d8d091a1a512c824816d1f2a0934468933329c60bb473f84df09ca0aac82083e128ed05b603d800309962bf485e8fd505723924051802b01b5036682c80030996238447c87e511ee2064479883300f63cf44638dc301b23f5485a8e7f066e05b47244337806a447a0b6c05f107214344b040d98006132c47088f710323cf44638dc311f21f9447990d900f603647ca824729824ccc7248e7f055e3cba06ccf3d118e370c03d80030996452c9b180331c9200d495580db014239fc1d094c5292100ce1579258800f415c82c807b0006132c00392430c6e39240b68dc328f655647ea80a307da3e54444883b0fca036c06c8033006e047c76b904907124c1425785d5238a026a0b6c07b2486392482c8003099600ac0b686370cea2bf41558f950456466c85e82070c8e01348248ed7089a18a41bf836720b60c4e81290bf0dc617fa0b6cfd50146036c3ee8833216a23f473f8b0129c5001e79e800300f6415c0038dc302da392401a84cb062239fc05080db0fc2052425a881901361cdc0d7905b1d1a3b5a188c13d064105b66848d0d0286030e06184b50d5e026c39794d2818f017c35740079e7a18ac0038e4902da031c7ca416d805e000c2658245263620743f291d8818f3cf46848d0d1602194c73f823d192a0284090806f00da2fec8a086331d1d001e31590590006031c7ea80071f2a538c02c82450c8e54f411a4007805e18ac2658b011cfe42d441b883d103243043e782212246139c824845f0de6001a063c07b055e031c5448f94818f01ec1578b011cfe32541d3904105e2290a03dd057018e414430f90010d9e05b403d800309960cdc724829d0bde0c4482c85f51f2a092c32283131faa239c73f812521a50c4682b800300f605b406383371c9217bc800829d20a21b3c26588e111f21f3c3f2885509323e5412582d70621126602180030996018c24c80971cfe047c05080d88bdf01ec80091db21e10cde82b90510996139c19b8667028a187c80086cf099617bc7ca824b0c8a0c4c7ea82b3158117be0218d091a1a018c60e8097012a065c25184b31d410cde824905720a2400482c83371f2a17bc333c27d195a26f22f7c24b0c86187c36788e121a223da19bc1450086415c8008063012e025424794d90c3e238447b90c1035e23a2063c16d00f60e4482c905720020cdc724807b02da31fc13e80430006132c25a84991cfe028409280d90fce1f3c93880c70c4e416a24cc05f23910fb625a91a0866f01ec0b68337072312d48e14337a00205b403d8c7f05663f540538f950596415c80090590d8a295a189c679059624a4a544175891e025a0b6d05720023cf414b8003099605b472482c9006a05d47ca831320a21b3c12890232172207433a86790fca41647ea80db013e496a0bac03520020a5c315807b0006132c121899f102a207440f88330fca1f3caab8174862749b403d4175a22a031c7688fd482db415c8008f3d052e18ac03d80030996139c824803d01ba41443678251133e207c3e788cd262619a206ecf3d007a415c80082970c56197c0538f950486267c6658c17102a207c2bc90d90f9e031c82c80dd05822b0206ec0731a0e342c05988e71cfe0b5402d8e9300ba08cc3248499112e230c1c983912082512481240a780c61aba03dc07b1b86400400184cb20ae029c724802b053a) (ReplayFast.packedGroup 6 0x144419b88ef058a1f2c4768b9f03623cdc1228f8e91db1ee40fa81fd157a287ca79819315490cde5c38d7d17460cdc3b383b711da3e3a442c99f00521cdc8b1871b0f522214618821d27360ee419b4a499a2a0c8452489d5244626142ec8a3715c207d40fe9097152e53745024a498f121cdc0a48028948740241268d53039e35a237fc24d0dfd28fe59281ff13c528a6576878893c3051c19049df8772184a4cfc99f15c527565718ae10f6e2b9a4e9cae103fe27724e8c06d22812726a1e8b60933f2b843dc8ae492cb196458d823d002a453c35e493b8e3617d248dc91b18e124e64708929a0961b0c826491b9f9e1b347e882e11cf5238636386cd20a50eb61d68cfe91930b847e84885910a1b0c79b8f8f048a36f2442cf911e7209146df46318c0218c237ac06911911896312904d1cf20bc481e42eb85d61bd240fc14301351e960008c0d05c2321237fcd6105c23662175c2eb1cca0b7c73642eb85d60b947ae418782a206ac0c346f59cee3e241708fcc8da70bbc37a86d31f1d1bd617782c5049a412c2688e428cd316341dd46258c4a094c6df8d6105e236da312cf391cc20bc4799401991ea08e411d826f28a6180400c43318c8a1894334929d263100a619880288beb1ea4a2990da86630cc4123824d1ae913ee6cc8dbf05d23582198cf351b7609147c643138a421bd2177d0431b7209347c542e3858e37f2117c22f1f223d741748e64845f08bc19882e31cf908be7e982ef1cd9046e00187a51ff6046c7fc86cd14ed046e001811b103e046c326822f02361e947fd800309f60c4c14644fb8c9a18dc33884a91fee18a4247868517da190c65d8df50a1a38a413e8e6f0bea02848f5422f910a1e946608ffb1986046c001864f013e1bfc5f6920314ee13ec1f084e9045e1ee453c4885910a000a40fc7890e0e238440f48f796363daa400c801103d23be5c487b9170923b6571869f04622d8a474c2451b4123963668ff88fe7053c3e147a580061fcc3d2481f903e1e223f9cb0d0fe523863c486fb24ca1934108868512ca2002442ca7710ab29d4429c7b714f521463c487070c9a216ca3c828d0026200241cc7072701207e3278c972a452006108868518011fce00187e794ee1f2e3e58a788f4b19d453b46ff8c9e1a1470a46d389a23822180ca4f146e0c044e746bf8d7e090c1258f348d7f3be41288f8c8d3f50fc59b4677a29e28a233ac6d10da6412a333d03b207e134471f46558bd25422321c2b3212118ce5d581ee8c632a6c11e462ba182447230fc4932a6d0f9e1f386eb0689046e08d8ffb00063ff43618a768bff010c5e145f589a20cd47fb45ef8f120dfc24f4313a0423fdc31b93a91d6e00ec314804910b651ac1b38fff06263f9a24fc8250bb21e243c693b324151266024805109d511fe015807e88bf38246888f8e881700145f443ed9da6378c2688ece858b354c6de84d11b710a36162828d0e150dae04b809b0b1a534a19bcae3174628745bf807905d90c7653a8a790f6a29ea18cc25504923e32189c52d0ece43d2188cd0319e614b461942ed9b7a1d9c6e042d1a6da2ca2115c1332aa10816329873f1e2107965d982d1059e39f20cbc297209505b6031803f028a21420b0c1611aea095479a416184a2093c6dd411b8006015453b4113aa9a093c1218d8881b70b5c99640d58256277a062d4772162044c0e290fc8157123c23a409f853e102a03dd3e505ae435202ac6d10d96414a003c48f0ce1000e03d80c7018a027c001807b000e415c055905100aa3924265802b049a3e549918afd2a5a39fc7ea904105220c6486690e4818b01ec06280c7a6aa370a062c0ab20a203147ca8645000601ec003905700aa3924015809f0996342468680c71cfe0284090919101aa41243f084df09ca1f14468811b05d63f5482082ab07c24b5a063c07b000e000c82b80ab20a20154724802b013e132c6848d0d08fe53a49028fd506321f843e290c111a2512c16f90492082137c27281e30f4a16f2062c00300f6001c82b80ab20a20154724809f26462c6c57e8e7f1faa02a4090919120920ed4412409f815641440038f3d013e3014123891a813f000c03d800720ae02ac82880551c9200d415184cb298220743f2833701b63f5404f80a10d7a39fc23f8df529d2195490340558c3e132c1158fd5041219e40638f3d00920ae402a9391044e42f482d9049089a03146e18bf51f2a19140b640c5a17a4124126944b1f2a222ca9689af06ce200476b9025078a322a02ac0c71e7a0ae402a80c51b8501560638f3d0572012426580551f2a08ac7ea84cb09ce412444682e1227e39fa02ac0730cb208f485e80552092523ca258031112a1f6c0b0807e818f08ac7ea828b018e370c5fa8f95048e2fd47ca864504563f541458679221a39fc02f85031071031e26588c7103a224ca2581968157415c003807b000608147ca80c71c9202ac1b5807b000e18dc1918fd50522028c33c864d23ee123c00184cb1a12343401583190fc21f7439790c11066233c4728ec511fa412473f83bd05be209424f9041076a079422040ab85da000c03d8007040a3e540638e4920ae132c79e82a3048a370c0558fd5058e19e419b87dd1066239473f813d063902ae1028f9505da3cf41228dc3000601ec00380c71c9200d482b82a30c9a132c5f683111cfe)) (q (ReplayFast.packedGroup 6 0x41041e283e905ce2c5a00cc22b0032004c107811b00aa060c0f28637238621442889163004a54b492a41e58026006408d8055058a193a08dc2330e360064009811b051a25943d69453074e23d208dc42f0466004c08d82b312ca24ea08dc019023608cc5ce801303ca4c8c58d89b9075107963d68b270be20792217c2330032046c5ce8013013e193c059847f085e1af465783a888ff1c6c91094530eb23852119c01902362e748b180131a2a07f41198a1d00d20edc11c445f8cb245420f2c1e5196508ae009822b2646196400c8b1b047a002c162864f08be12ba0b0c1611e3236841298ff88457006402a822a885f19dc96342238ca6341403789d08033004c1118019058b19644b2915080330c6c2178321028224e41908ae30026088c5938afd00320524162401992722b8c0098223164e2bf49b18239003218940368c22885f004c111820f0ca62c046828c9518620054036945722c61c7c93292732342167c175c5a124f10b161d3862480c7010c03185ff1e4e025a111c01304464c8c58d82c505d6458a162c01313c20b8c1118659047a002c1624223802627841718321094a11fc49c831b15c610bc8b192210e36087411195550b1a162450e807916fd10be0a082e30f1218ec68a8939041e30c4a3585ef0016014411e82390c160e9c1d08b8703d64aa45bc842f0ccd1296190801313c20b8c2528939164e12c4031804326ce196c98f95548963050427d44af858a458a252c9e105c6004c23fc20f0ca618dc5808c31190e458c93991df1962300222fc9b90f8d116ea7586bb0a1a439a1b5c00b19710bae1db89b90c250b2605982b32175099e0fe8a1c81bb0374aa9422b8456046a119c1f503fa2aeca6e8a1c84572e740ff89f6822707f44e140dd8456049c73740c7891e1472040c74f116501ee89b946880bb00bc62089468027004c06390571f2a400402e90510d9e092c571405d8026031c7ca900120ae0dac02e8dc300f62b8c362839120b101ee02e8dc320ae4004089836b15820b2425a8145204212dc82484cb01b9017608d900106d6415c089845f00f641648e1848f0952412402e8e49025e0bac98788ce80bb044c1b5807b20b2470c2549049006218a424780591582341c685885b00920acc1a3946b1faa416c165867908fe39fc281813b0a32132c22d888b1122224c44a90d91066099c48888f90fb652a402e823311fa06f434e80810bee19240c680ad0ba61d9437b852b0b3911fe094883488bf415c800811306d62b0479e82c1128e205440b90d9109e4f9482c864d1bea39fc094957c80f71b1403d43ed8c9a37d21b5c243049228cc79e8dc3068e18dc93893a906ce416c76b90250dc60dac24784af132e41221b5cd0d1a12090c1248a331e7a370c1dc80430e7e1cbc04c82ed80c22462089c27d053a0a5c7248ca91e79031e00980c702260bb219cc04327010bb657181838cea23947fd4113818e004c089864d133e25d43c487071001044e571805580aa0fb47fd40c78026031c0898f8f1ed61b4417686bf24e2060a176c2ed0227031c009833906d6092c33a86bf209649c43c48113209d0dae7fd8ff90d9a11fc9714339818e004c08d836b008618dc63f947b0672117c9d483b9094a33ec7698319028a073c72244a58da2127e50e81fd1739117e063836b00263fec22f847fa4e21e240898ffe88bf1b0c1c88ffc86d7031c009809f26d600fc22f824318b20daa22fc09f007e33041b5c14506331cbc39f9515094a0daa063c013018e3dac6c4831905db004c7b58f8f0da21cdc0c1c7891f26044e3b38ba2818f004c06381130306092c1248dba8227046c31b93a9022609246b4845f049236f4368804928d61e241768ba2822718dc9d4811b1d6e044c7fd804910b651ac16283b51ffe27243b382311651117e0e78d5287db1b0c7fe42ef82b646e2089c1cf1c51031e08988e91e31004e4f080131f2a392406382ef20ae0fb479e8ae308be0aac7ea8ac305c2050473f445f8e1628a43498ae487db00d4a60881d0fb22b841f681491b850fb608f800300b2220a177c0c70026274c00142eb80b211fa063c0131f2a278472480c7000609141268f3d20a218dc9d481cf1dad0b1641c8788845f08a4113860324d1004e162801322c61c6c175832105de014485e82ab07da55543ab85130282470c11743ed8b0a162486443a983ea2aea177c32105d6004c8b1899f058a278419a851302920504910831b0556470c17783a912361d5a1d4c69f16fe3f3c37f84931b110cd62d2920a85d7004c8b1871b0bce267c16289e1064205240a0833507da1f2c477849f0da61c2c31b82ab0eae1e9411782eb21ce49e41d489c90462117a1f6c2c50026458c38d8335064205040a4899f13c22e1c53b849f17461c2c1f682ab045e2c9a19ac051066a487486585832aa90fb6369863721ce12c439b8d7d27521d9c2a083ed208a14b45cb449f9e0e1d32009c2c5041a27843c48d150c760e2437d8707093e548c412822d0556004c021832102822214a2185150b121cdc25c929723ce23b60f38612910b275444286bb0a22439c3698b8718e2290c5374885845e0cde5938b2b0f6e2c92162c9e105c60844524899f06420b140a481410a1e00a4442864d17d90b161908a4922c6267c4f082e3042205240a080290e6e22143268bed1956) (q (ReplayFast.packedGroup 6 0x2c9c5958b232a922c82206c3b9081909ce3a785e915fe17d4566827301761e0c45f440d81f6103430983b5082607f453d841508321eec2fa8a3514c2293c385872306363fbc51b441381f6106420a8a210f7617d407d8415142210643858a0b04be1eec5078a0b0e161c8c18d8fef1409103607d84150832184c1da8793088625240898d1b082607f44ac8873149e28d453091f5001608e42068a36882703ec20a84190f26110c4a48d1b0e161894505894d1422283c12f91f5001608e4502840d84623d7a1bcca1d141627fc3db85ee86cb12bc46a4267852a38048768e3481f7099c5cf80fb04ce0d945d043778b4e46fa1b2c3b904ce29d41338b9d01f6458c1b28b7108261c2c1bb83b516c10dde863891d22e2420c592436584ce03ec8b18a1b173a2c948fe892f231a0ed48d58b6084cf099c53c83b908190cb6309916727b5099e1da83b901f60cb48b1861306ca0ee41bb826714ed0dde2e283f506ee0de43858693285624748b88a61073b21145274379882629921bbc3b906ee07f450743778e8a17141bb870b218e07fc48e892722e2236c4aa913b03fa285c4188a1286ef104c9ec4365974a0d941bb432d81f6458c1bc832d09a50de61fa83790e920ef42e2839d14fe29843cb8717125a24cc97a891f11b629b45638a6f070e107e29c8a72873b0e740fe851c873b1d242e2871723e610a40fe89d912664bd446d93030aee0bd41dc85f686f329ec0fe852a86ef17141fa8a7b14422ddc209870b0d2607fc4fd94bf1a462cac07c8b930ca60bfc27a436583fa29ea196c1fd14ed03ee1dc80fa84c33af4805852d20290966a03896a833b15dc9ae4169955608c455040fb8c2612c430980fb15c22e7c0b48b7108261d6c21e81c50e162e7434983090c960c6c0ce8f7282d303ec5cf946902d2162453a8b9d14361c6c592864b181609645ca816504c254c428981b106f23a9a130d3dd0f622c943ed8513170909660de85d30e920e1c5c28511171e1f6c35487b123321e64481865f0dad05a653a8a1b16fa03f65ce8ae10cca01e42c08b61031a2c943258c0b084a0964415882f10d21ffc44e839d034e153c0ae8165092e2e5422b956881f703eca1387e701f7184c07d80fd1422104c38d9183087a0d9207ec7cb0b8a15fc07d871b1002104c8c1870b0d4207f453b8a370bd60c2446c8909198903ee3468a1d0d1a27fc0de8a1f0e9217145028a0f077a107c1fa864d143215dc41a85eb11aa247c95386f106ee47bc5058231084a103c1968577062a28540de87490b8a281446988d5108621d484f891f079e098c953877504c2189c07d850d142d03ee18185771296253c55485dd01fa03ec3309133138605a4074852f08ae379241ac577062a147c502894b142619945058425060612fa326c1bd143e1d242e283f523de53c43268a150eea0c5448e85450afa177c5098a1703fe20c628889c28d1b1a343e547998e1a1b6e2c287408d1b07f453b8a3707ea29842e2937504620c0c3468a6d0afe0c5453782010a26273a346c0792276199412c883111bd177635490ea897f06f43a485c50bba44ec36e88d311aa2364347868d10ea1e6448f8909296e0f3c9538f9d0db61b8c13084be900307f453247e783fa1f9a3edc1bd0e92174c59947cb83fa29e2089c07b0226273a2fad2d7159a15c42fa47b38b063c323d6c5cf19a11e965a58b7f19122e423ccc749037a2312252c7b309491d9e0ae87c902cd1d967f88d588eb3091c6ca474d88b20594843909d259106fe0df8a648da7225c44c88ab213e1b4c27846ff924a29da369c58f0a611afe2f089688d3f260451b469d942247cc50746778cca226c4c0467583762ab2333c66729aa357a333c133025604c46a5465b9d7e06946d446538b965582327cccd29f62fca326d0ef143d19268b2942a8c4b28442148a0e8b3b16745778b668b3b2b242ce45f7942a0e1c50945ef8e9621222ced359155514ae1dc8a208a3b0ee450744fb876e2982269c3b9143912de1298f4086cb0d9494c44b1955e067c21f8a3086bf0c9c1af44af914a247c26944a58d221e6224fc60b0c1a1d821b2ccbf06ca2f3a23fcd631aba091c6ad4235a20608d2228c3ab1d4110be01890a88817024c309401393ee004c4fa43c5826e52821d6c1ed0c250ea638d8c6e85cf055c19e41e595162ae203dc1e500f50b6e3da89b0858f211c4fa42c5801e0cf2115c041113d088e05991ac83cb0804a34405583261f1a00dc40b198100666f18e410a5a391a009c7b913f1000e009801b000600641628afd2002415c82c86c5164e0b6c16e90410be239fa001c01300360b1400c90590026006c82b800315862b8c36086a720a22b9c6828c95002a515a001c01920b2004c82b8d0d1a12000c360805520a1000e00c80130006343468481e5180a4d9c9b1865b075633fc0da849e83cb343468480558ca6325422882228037079402a80191faa415c009822b20b2196411e801b00164c8c107952d1cfe410485282e504670774550422b9a1a3424360818320a1079600c8fd520ae3cf414581e505821c2a111c73f0759079600c8fd520ae3cf4145870b13c20b1a0c1c6370237088c64a405580323f5400980550cb24c8c11d8e7f2a5a0e8482083c507d20b9458b405580323f54009905900aa39fc1748b2680ab3f5460485f10742) (ReplayFast.packedGroup 6 0x2d6a22acb670b8e44ec469917123fa2c4a229cb3d16962d3c8f9871708521d2c49992f511b62d0422985111689114e6e584bd0a722d0ca1b8b46867b263c4db928d13110c5602983bd0326107435f80030b1a0edc324831516522d9457283b904622d341938f7b218a0cf487c8496862b014c0de8749062a25cc4c6897d0896103e1dc8986862b1d2402981930f7a0edc2c686490e36114c1de841d037a171c1dc873b0dae183c3768423062a0c9c8d3887b10ea236c48e8455081e2b8c89d89a315b2144c56d44558b8e2c9c89d89a3163a144c58f431580a6064c49185e913162d8c5688b1316be0c0c97b831308aa2d642be8665062a33d425f46ed877a4a4c7d3833d16be2c8ca928ade8daf2cf45a58acb161e10941188c851f123e343d186651f222d0435488b916891afe20083f907722d3234ec539214249d2326c1d31cb519262f48c0918f64e822bac389104a01349664497832617a40e0915903ce0cfc086860d0dd2125a2a2c1d103a637aa295c3af0b790cb638e8af680a7044c029832d043a14ac3d88dd88a57014c1dd916703fa0cb4ab5843f033e15d402985e9143e14ac50887490c1e28642c28545021a07bc57d8e750b4e35422a2c5e9033e0cb439285752ad6287c3a4860f14320c4c0de8053043a28749048a170a8a285421f819f03da144c86b457580a615d22a2c7ad0a8a0c522bac1fd14191536385841b0a93100c07e453d883a03f46088407079f0fe45ba432d83fa28743268a2100a628342e38a0b0d4e0cb43248a0f251a420c508892d126224cc0e2891f1162236c2f5913b0aea284c29e8a1f0bae50dc3828a1525620f3c906453d880e456c25286ef26010cb629e832d033e282c50e864d1442171c8fe871f1266236c2f5913b0aee284c50c943720d228542a68a168a7b14f41de832c8a7b014c5068a1f080e1ef450e8a2114161a9c32685c7142210748fe905912661aec46d8511286114ae5088401143d014e0fe80528a0f1ed45b342db85b626d212fcb8702ff1edc5c5405380a6097c32680ad01fa1ec4a798a110802518c50f405383fa014c0bf811280a7014c1da8e1923ba19220bfca1f00a6171c5058507143a161438683b5141e25444a6852b144210f42af929923ea1a84086817f0a7a285c3d98a151a02284a295c70d0e2e1d1421992f514264c0404286d68a0f28642bb8053076a07142f485c70c9217ac21e875b0abe469446992990d42159445580f9021a141c50b84f708fa1afa1e7c0f9021a45d450b405383fa0ed41e7870704be171c4a68951143a1a740ff85eb2276270c2a385490aee284c50c85d72602014c8fa84230a56288490986d78a22285a34ec8d322e21a7451087bb28c5148e31a8522879f07f41e7468d8d522db21e7ca1d0226282c1da8a1f142210041e78a15062a1f6c2be8a170a22284a1e7ca11141e282c2128749037a10042e3868d04ba0f3c43d88db22761afe2898a128d1b097c07480ad0d1a286466c94f08d1b283c2008513106919fe68d89448cfb169c8c9464d943a1edc51046498b8e28745058a0f1442286438b86a7086615dc8b946258c922112178c40905e1097e0fe862504be44642e38a1d1416283c70c91dd143228842bb87b708661c5c1bcc6a722e5097e12f8625015a07f41bc452b8e9e1eec295437986361c2c50e8a051416283c5088379061208c41fe88f72445097e385825f087e07f41bcc3791421097e18d80ad03fa1c2c50e8a0b14220bfc12f42f187fa2dd212fc3fd04be3edc17892d71ff9189618d81fd0e1602b450f8a1d140a102434983091ff50bc617894771f6d0bc67fa82f11cdd0cc612383308bf304948e645f786a6232a2fac7b72a9101ee08f807a85fb02b417e45ef805619f22e9c0ad237905f60be8a468b0302b4a61452b815a46a21c5c0ad071510860568420883702b420d441d815a107228ec7510dd913d605694c68173067c05c44d3a4ae242a258c5630eb909d61a38274892f149c650444f849a2eea0d4c041035110663af9094882b0a44689440d95d629621c3c24d10f10cbe26885f8854f1ee48b04273a396448207ec7b1000502b6056840d14e902b61dc80ac81f715c4a6687aa815b03ec2068b9d143610545b881bd08321c2c1fa8b2505fe097c07e80ad170a174406882a71082202c0ec815d02ca43dc5ca40ad81fa03ec20a840d015a184c50d841904e60e1c5ca81650e162dc4592825f173a0bfc63540fd815a184c258840d16fa286c07d8415081a03f45b840ad877210345ce8ba1076a2d84a34840d143602b424b8b94815b103407d841516e21064385874b037a0fd428f85cd02ca02b45c2874d25922df4401825b8bbe4f72056c3f501f610643858415081a2dc421487170b9a0594269825b0e9617840de85d9015a2df42868b8f0d4a1e740b9892c84b71d2c0de86cb0f3a24b440291b1215a0762056c4cb07ea03ec206841516e205942bd85cd0a3e063438b84290e9617840de89a5236e2b8419780790cca069c3fc87fb0ffa21d446288c3213e20b41e7867f015a113c941862f04b5134e0b2857b0b9a147c214874b0bc206f44d291f30d7e24b440291b1213e228496483cf079a4a0c843867f015a2e14197862d089e4fc224bc0fb0832105424b44af8f6e2afa1bcc3791441107e5369437083d125e88b87c88827)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24fc4694025833a0bdc2eb825f0eaa014c2c38521260e1f24012804f02f2134c4f689f701720c52012c19d00a63f0c17b802504be07143e483b702f21f8c15f89ec862b0c544f442f78f26014c0c985c7042626744ca89ad136244ec90b88d2833b1e4c0ce425f83fe00444c8879300a60674294825e826f014c00883b9042606743db8b731a46009409b815d23aa108ca5f80f9076e071419e835f05ea2d7c5c68b7b16462b7c8be84f30e2e1aac43682310b3622b445a8395100a212c192940105ee09745bc435f80a6348c3db85cb0f4a2e1a19ecd23076e52fc60487b129fa0bee38585cb0d762c9c5b189d5063608c417d8f74833b014c2e3833d033a348c4f189f30aee459c4f4871708660de44fb42eb9a4627b48b382bf93d20c544fb419d867a06744f889f300a6171c1db89e90e2e0d7c4fb419d833a0cf402983b7297e475407c842305d60afc2fa851316c62c9c60d8b86857f2d7456e8b211722172c139c2732105067619e8053076e52fc8ea80f908460bac0ce85c7082634bc5ae87170b9645ca09bc58d032652fc8ea8fc709fe06dc1e883df001e04f409b82be867b014c19e80110b8e27ac5b78b3f076e05ac5aa83c70a22143c5b4917716d50f1e5b683c716d2144c5b58c1b162d0f1e89d88d3115645c44b18b728753043c7b8435f8aee17d435280f922e6108c94c43158b8e44ec8cf88d285d7459c17542f396ee348c4fd42eb96462d7c17a8c1b1719097e33f89eb16de0edc2218fa6842707fc0088ba70f7a0cf410985c70cfe097c4fc89fb13ca27dc4f18745080e183c4f9916713d210cc3cb87170c4a24b497a8691123e27b44f792c10ee5097e0e287bd174e014c2c68193076e52fc8ea8d232936192407c84230d76097c1758ba516562b9c3298ce285d7014c0c98923174e172c38b879b126222c417585470aee13dca4f87a717190bae38b85cb174e171c8b9425f974e171c5b18b6516ce2d743298085097e1152109c41d16ea2cfc20380028023097c1078213062a0ef4029898d077214f44c3832705d624ac4d0801112fa05ac74f823112e50bae12f8315136a1edc4d6425f85d60c541de833d0a7a24ac12f42eb80a6097c18a83bd174e175c38287b1076e26fca9f425f83fe0c543d8825f067a087432e844b077a14f40de80530b8e279c91184230e461a841af90f90a220bac0ae80fd11660fe45658b4b168e2cf458782310606147c17988b724ea1bbc3c4435f877a27cc4fb89e513d2278c4ee8321060605ac1938c8285d70c541de833d0a7a014c3d8844b04be1c6c10e865d0e46064c2f490f9218a144c1758b97168e2d7c5918adf064e08c46408f830d9a49e47c042eb862a1ec41de853d043a488c02981931246144434190f902ba024c1fa86a113ce108c32e858b037a17a42e3851f0aee0bac37787850e6e428c93a84b9291a22dc23d8561214e22ac0e081e32596052c17c83a9084a0bcc118835f15950bce4348843072a0bcc19383c71686177c5a24425a7fa2d6a1d4cb0f06be2c4a175c3150f6208741de853d00a6064c38d85e9058f0ea4175878684bf014c225858b062a0ef419e81930bd20b1c1db90f913aa54fca1d94890b6a070495692cb0312144c027825f066e110c21282311c163e6c2688f968897112c2ba83150f62112c19e821d0cba0ef429e805313e627dc4f289ed13d216344f3871b2446108c4f186bf23ca54b44f7944f13ba0c8422c830304623dba35fd2230d4205ac4a286ef0e061bec93a9443116e27c443a88ab208e165c8d34575862a1ec419e83bd0a7a125c0298411843a19740c985e90b1a1c6c7a59223082215cc2d085b10b6a15d40f3810d0a29112e18a83bd067a14f402982c7076e54fc0e085bb0b6a169c4ea8193124616343d885e90f0e343c38187370e56112c8dc93a90ae608fc22188dd028207b22bac50f01d2479401284eb0896013c9164497877a106c9ff80fc88a702b43e8444b892e13fa18ac31508a60cf42ba8053032616340ff844b292d177639d88dc889727741fc89e913ee06f451f864906420c0c22582311ef21d243dd89f888a70c5419e84530aeb0edc029445383fe525c88389fa867b0ee40294315862a0cf402983bd0b8e163438d83b92ad61eec911892b2a62114c1fc8003083615d44c6897d12e62684008823102d63aaa2bac5c700a6163438d83b92ad6064c3dd9223125654c422986a11e96047c1de81a30bd215d487c809302ba431435f83270bba2d8a35fc27d19d63e1c6da832d1172016435c90370c064ea4798824500b9177638d8ad116262d7c18185770d7e079c0868b5d0bba17ac32f88d5282e0ea235fc5e90b6a15cc45c847b16ba144c4d98b5a8aeb1a8402981930bd2171c208857319d60c9c22a8b628823064c32b90d703ce070427f8ad7082111565688b1316b20c0c20744538d42064c2f48b3d16962c3c5658b4704620c0c64f85730cae103c5a090f9012622e46ca8b450d721774301825327523c12207d13b0cca4f9a19ec053067a26d44c6928d081d0cf618a80530326248c1de85e90b8e16341dc83b7067a114ca9f85a70b6a16e40e08c13237213fc2ba8455251a0c9c57386bf1b6a3cc412291311f0d1afe396873b0ae608fc6d88f2b1dee09346b944558b8e014c1db8b6716c611545ac851116ba372c25e84bf8a26) (ReplayFast.packedGroup 6 0x1c2a15dc2bb0e1503ae075870a85630ac438542ab85561c2a157c2af0e1509be137870a855b0ab4385427184e21c2a071c0e30e1508a613e8228844f09f4113431b84fa0c6a07ac27d01e909e613e827884ef09f413b42c385861c2a210c27d0841106e13e841a81bf037c38540e581ca1c2a136c26d0e1522860f98a76913f067c9e340e981d21c2a44ec03f008e36f40d28ed291371ec444bd4f322c522565ce8a7703ea29dc55d889380222e72448d4c9004d223e1be837f0a8122161698a06910729ac1938a6290f70a3c7dc487990f621e4807487b85020a6c7ee4019803221ec14c829b1c9e395c2968de890f70984152934090f30a3c7de486d93960c9c4e647cba17a4b743e5468d81ce1ffa00cd2b500320a7476990450a5a41522fac0fd20ad08be117868c875317d41d4439b8bea0e6a27bc5f509ed216e2fa8fc690a317d49a2410f8bea043a32ac5f50ca918ce2fa863289ff17d427f44c18bea1302424c5f5184112c62fa84b0908f17d461348438bea300241fc5f5231520e62fa9442906b17d45d5456b8bea15aa418c5f5275920be2fa939a905717d49a6419b8bea066a402c5f523fd20062fa910e8fff17d48fa47fd8bea42923fdc5f524911fe62fa91de8fcf17d48ae47e38bea2452390c5f50e411f462fa91888c3717d430d40278bea009a3e5c33525f9065e3e58f35032e3fe23e5c7cb05260a8480747cb9e920a6c78f47b3a01e3fe41528e2c8f5b3cec7a8829b1e450bbe2fa81af05dd1eae0c08185009e5572312c3470c4910162028a788227044ca3447a796322b0a3d2d29322ce0d045e74797998e241c61741e1a532260c0f091d28f2b00244474775a5260f448ac47738ee62a3c3a4852d15251dce142829126810e1e24983868ed73fb471d82831f911d963b28e888ebf1d7c78947659d2e0a446ee475f9ea20a446ff475d98a253ec5ef474d9eb20a7470147499f763872196c5f5065a4572378c71b0e3e110a12cc9a704b21bb6008895884b309644d346eb93364b6474d46e9a9221cd425642c185822c4438544f989f21c2a36bc60125711afe2fa821111e11aae5a4801128a11a361138049051919fe3aa90da8cfb44d49d186eb0f1d189620180ce8c4347b415345dd8bba32da307c4d11705181e0b192d106a64b6a2fac9ab12ba004460345df85423c922eecb51283638d22e5cf171e460d4c745459b8b3626f47e2828f202d0b1e2ee82c6831717140c5459b937a0a0414d8fe28aeb2e7434a8b8489ef084449a44f39b9e09147d544db96920fe45b843f788060fdc53244d398f234d41298bda897f00440674437949e29ec21b8a2c89370a9480b44898e8a24f222cc0b723f22c242de429f853e451c588445588d2350a225c43714a9109e89d92c514f9023e8e1808f28f110961818c548827199424d44118376457a1e3d3a7233a0cfa1d4c5b30b5a49dc8ef439ba3be1e321bcc0f904e504be9e48765025204bc6ed435f884e09ea19ecd471a4e14b4622432d8b120cb2139c4330d4e09ca19bd2352a0a2aa217ec3f505f90c7e6d6812b1ac90c5611c8c0900da079c32487390cf90b1616292a085f740b41e18fd885ef1dac6e8408f811e052c288811c85b70df49f942c785b60b1ca4584da85e72b5c0db42eb847632549d086010e3a516c3a042db858e36041218d94858f36b4a458f24857f18141a0425f8dd24e5a109c23b0472183400b8340833b03f40674137880e1e5205cc2310735014ea7e8052810b005c310405381fa100c3854025861a0c14561401183fe00940088053010a04dc0e280b9260e1f2430391dd009e05e44da87e313f502e60298011004a021409b8193017104de290858d032626444c989eb16ee248c97b8fa7076e0ee438d8649138219545aa892b0a7a2cfc56a8b171f8e2dd420e8407046205e47ca80270f4612245b9868d1f210216029858d004a064c0088085026e47744fd82f3297e459c3248b6716562b9c1188b2b174a1aec329830302823dd209bc08500a600940c980110bd2171c5b789eb16ee0edc1dc8b0324462d5459f8ad508461a8458b816b046204dc87c851116da144c5b5819d0dde1cdc80e9507107d067638d874f0f760b1a09bc011004a2ddc58b805315aa26441dc87bb16e60c0c91186a1167e171c5b4840f08221532042c0530326004404280b9a34a00944da8212810b16340c98b7516de10741db83b90c922d5429e8b3f15aa2c5c379840704623e4c39a8f94804b004401287b7010a02e43d88df116e502e60ff805300221e4c01287b7010a2dcc05c81370b8e211c5cb91d5297e459c69183b921f2108c07c943b066e2e442e5942502ba275460491750e2e08c417d886d072a541c20b834d01f904de04280250f6e1ec43c98053108e2e1ca5f91671a4653f460482fa817300943db8793108e26b409b4085804a1e4c16d8212804b07fc0ce8053004a162c12f82eb010a175c9f482bf0996175c3aa87930cfe14840c987c902f2134c4a080b913d2306c1d489f0810b009412f879300a6084c4d88941135a348c4ce8513010a2662175c19d00a6009412f879312fa084c2eb93e90c0e0c7c4be81c50fc6278a15fc5d727d214843e4943702f2134c4f7419d83fe0672079c27d01e500960ff825f00a60bac12f879300a6171c012899d132a26b489d94bf0ca6)) (q (ReplayFast.packedGroup 6 0x191402c862309262234335939d00fd27d65d78bb10b7922166968d2b0b791d3671282851cb104768eb811c8e930a143a687491c36387c4428d4e93e3071420d43fd8f021cdc71a8e2f13ee38b21fbc3f7167e0ff452e4331866224824b2cb6100222982368c9f50022273a25bc78723ca0cc62eb896485e72aac8a78aac84eb0edc2c680ad0d3e10749d387050f021cdc2208b030b3a0cc417988950da212dc4ea8275205912de05684b7056e27c46e486cd1f351b46830905d1b8a3e644ea86d1048a400c15b8f3e896f4bb436684b71b8d27c6126824b1b450bce0568239032a0bca198c3b7083a1104581859d26c606bc05683390e6e10743c083b7274e1a7c9e287c713e23df48148f29204e1b3419881451c6d27c634f827513e23d0479f89f78d9a22524f8c34f1db2091c751405d80b201724f7c3b70cd319a43a04099891e02624f6c1ab0366444229ed14f0a790ec60cf8439076127a646e81af077527764ee81190ccd227e2f4889e93cb27941238ebb069e3faa4f2cf69069e3a72244ca7b14f229bc53a848914e1141e5b2850716c1172e2e589b7936e3ad41a88ec0936f0d3c5e449b5936e26d2215c42b1a3927867a78ee906b641ea373cf151d660d6c7f24159a25e1b9c0ac929103d127661d0821293a3087432e49cb8d3e02b44e58cea89bb21f426e49cd9c6a04b46d649cb98ea0d446a342f585ea2e524e1c5e5279927066768c7906a235224ded0e11d8526ae0d786128dd71bac79889ab207126e62ce844520ce3d141a8902c936f26dc7a183531e5126de1ad834f205526d67638e9106a23b6a4d8d0671e8a0d6c76e49ab86b63b324cacb6116e21a7c53a8a1b24c22e824bac0111329258e0568af50c25245e7818e8706a63bda43dc2df140d214e0c9811282f305e401347cb9f663c141a88f868da71c6c91c469f815a2d2405686d30d3e004452e46d383b602b4a28469f815a2a9a326c547121914ae21e87a10a551896312864d200a0a047eb464d853621ea312d03f1f9a0a147fa45c194f21ee453b44dba00a3dcc16f8fbe88334ea40db43ff88320722178c2f107fd131607e84bb94ea2dc42008b9e80a7143c35d84c5112a136c0088ba10b82014c8b182fd0976416420480e90c99170635291a289b7014c8b1889514ea29ec25d85c50a1e144c5388a6d2276234c46b88ab22e2465c4b18a61076e1a7c4ff44bb80a611a64d58a7880a7014c26284bb14ea0bf42348b49033a189449c44bb88d2176426287cb08d200442ec84c501d2143c49c882509d612ec98385c088d302b42628d8c80a72254029801110a5014e2ec84c514ea11a4029891923c6125c5b840539692014c0ce4469912a2e8453a84c5015a2d2426d841b16e2143c15b8b8f0d4a4e1c5b0819f076e1c7c3b384690d7613fa234c20d030a11a4382858529f20ea43a044ff9dd61b4475f44db815a176426287cb082d131628987bd098a014498380490a1e17643d884db07ea02b425f84eb0976201453a8a7114da1bfc97d853889b70834262800f009a13fc28987bd00a24c1c28787b1112a136c008880514362e845be8b8f144a059423e86a515c2260433b86d306121bbc4ba44ff8b1a13fa26dc7b10f7a131402893070a2629d402880490a1e29c42ec880514da1bfc29c847d2436245a262c7bd0a26136c10685d9136a03a428789b109d60cd42d885b9098a26dc39a878e936f105c10688350bd208b430089af021612343ff86f11899170644a880514ca29d453d8a710b82372a4dac4db041a26c411349b3951e40541488e328ed73ed43b582911c4d09863b982609363176405687070f1e471c19a813b01c226be41a81e6900b29cc0088b9489b743243de8705284218f49d4419d8022136c0ce44c38c16130c40249ad94c229ec4ff8a5d231e29924d5c011173d0ffe53283ff14f1268e01389a186fa0d9c8ac444f8c46124c227499d9c7a37ac1a98e5c93373b0c7f98353203526669f08ab2932f2acc9f08b84932b07d45594993973e1f0600887c093231c743fc878e931f0edc86248fb91262aec0fa8b9c9143224c4508aba9127224c53b427d84fa23ea4c6c27d16151f2e13e87ca845f09f4117467f84fa19fa385c27d25b9116613e845889ef13dc385429f84fa0a7a24bc27d092d2146428870a88a7114c385498b984a1c2a4c4c27d241d153613e854c86d709f41b5422384fa088a4c3c27d1939031613e80c4867709f419d417d84fa05f24c1c27d23f525f613e918692eb34643854973994a1c2a4b5c27d27e9068613e81a092d309f45df496584fa2f924aec27d1495255613e8bbc924309f4490495184fa45124a7c27d1475072613e81c881db09f407643eb84fa0faa4a4c27d129102c613e80b0929b32f4385494b84fa26ba4a3c27d19590e0e13e8382928b09f4a9a494184fa44fa49fc27d18bd24f613e951a89c709f4271493b84fa433a49cd4fd0e1524d613e919a924f09f49704925a8221c2a491c27d28e9247613e9476923709f48fc4919a8c61c2a48ac27d153d20ae415870a921709f463f490784fa32a247ec27d197d23e613e923a91ef09f48a146a384fa1a8a478c27d216123be13e914891d309f484848e584fa42f246fc27d15fd232e13e8b08917f09f484542b7856e1c2a15ec2bd0e15105e20b870a85670acc38542b98572) (ReplayFast.packedGroup 6 0x2f8a105c521000a432429285271a4228845e9820b1a560d041d084931926093457442bd86761a7c2928527068625ec5108a250522000200dc0890a42149c15e93ed00350af62d985a10c76516c39a878c803716c42d08521000a432404484eb0b6a16cc292852700360cbc00483410556288a044c0ad06fa0d9c1bf801b8b4216d42908005219216cc2d884eb0f1e0cbc155800107e2006c04484150a8a340c1cd8ce90786299a044c52119f614f4672820b078629a200dc521000a43245c48b9916ea2e0418883c319c100160028825077214840028a132439001615e837d057a0dfc15e80ad041a16d42938565000a1e9400084090036340c669828106de022419e436f8812006c00287a519a60af40568d391a4a1134621803b0092189c5eb83670002340c2da85b30a4e0fc467483c3029e0dbc60f85691936092456a436f841202a41b78057268d189e204801b000a1e940008cd3057a02b4681820d0b6a16cc9ea8c1f06ce0fc4674812b078627aa204c00510a215842ab9243057212e40a180f280370af400d8797015a33042d985210b421e3c666876d1731006e00287a50002012415e80ad10a208342d985a1003633cc140878f1a42189c3b68409100a1a6484988f310660dbc33c8c148d33536c4fc46798a4e4f542b48bcd119e323200dc005057a02b42da85650cf20c4400d81450679006e29089f30a42006a33cc62d000a1e940008049057a02b4428820d0b66168414084090f1e082c296876d0cf2201447693d517fa0dbc41e87cf0d321b3c25a8c3a91db149c5da89f902522ff42b48c29119f09245724805841616d42938565011204ec42f934b03ce312a3d2c85123c11026002820d0a42149c2048089003627ca044c089105510262da85210aca006c4f9833d82764d2c476401b95be0c345cb4005857a02b4428833d081220143d2801b0a42001461781d714e520165fb800519a510262048a168f4b14842d085b30f1e2fcc2a28b98867b0af4204833d142e1e5a19ec2f9067a00145fb401b815a006a314c80517510cf63cb80050679102615e80ad10a216cc29085a10f1e10241cd853d0a8a2e645c4833d0b661684056878f0a422e640028797019605244fc45458a4210543b68311170514f65f98cfb03ae30f2204c521081229ca20ac41509a234943b68cf2882b2fa43b68bf6881316cc2d082bd015a1e3c42883110416123c19784090eda29e2204c0ad062234945fb8037119e18a42688005082a1e5c1558000865f0cbc29e8311041610241528bf68a7b1484539432f8b6616843c78521073610241978b8288130c4410582a5067b2f742968bee865f14840688b9908122fa215ec32f11ee083415e832f00860cf4158853d10a2044c29385630aae1f1c42485188a7b16d42d88527011204fc05f8026867b0af450e85b5065e010c2938565051a0cf4049808b0d7e079c3e3439b98862fdc0eb8d02867b0cbc2da80430aca184c0f3813f27250cbe5178a1126960af42478525067a0fd4158800107360cbc309807b082e1e9444d87bd097e271a1cdc5570ac21cdc25c433d8aae158425c8637041a16841cd8a112696155c2b084b9057a16d42d985210b420eec39d878b000614f4539833d0c2644b48b1453d8a8a14f48b14a2f8aae158449a84b88737516c398866d073528a653b8303149d0cbe34f85250a4e10741a18763143e28845128679065d28965ee8bf706a62f9a510cc3d1a720d4c6724a1f9a4a30e41a98ce0938f2fe46938d3d0146271a50ec5210a4e4fb49aa8a178b6a15949a58613220a079a15ec5610aae548415e9243057223dc25c42bd809215842ab948128f60514428804901de03cc15e941f000208349ea848f276608b4143861d143a285c50f8c431a4a34e460f803b0d9e0dbc41b90c108ba2d2c0b58a76943f4ecc50e93b30a420edc44a94290d9e339461e820b06a62d1a50bc5b30b421e3c2908c2f19823334a808797142d28762d985a10f1e16d42908cf7187634c468f849506b22a1a50bccd306b22d4a428c851142e1c2c6a04a178b62168427580ad10a2144c54282c913ed21462d885a110a213aa50aca9100220c02428c20d0a42149c4288a1324d60df4a444a138a26044a508c04d2859283e2da85650f8e044c0f380b1269602bc4c14a0d81fa416a4a4c73f0ae60e8c17347778e7e1ddc1dd491b8da21f1a225c2fd145e112c54641e19236252401088cb03c1282e08686110991281e8e98021106901c62b285610a4e01c2502d3eb004d0afe1138229001e0afa24dc003093638d24b8c527021d1aae3558a5c911b17248bc8ad28f6b1eec04044c38c06130a310c7b90c411e9621e87a483171ed40c5444f8062113a202c403080917e616a85f88ad3083c44643a592e20b0a12fc3a504bd13062f284c0818b02dc06240c3828a030a258c569096127ee2d28bd48a5f4e0c29749f7800227dc140828f199927de660828519f522161238d8a8ed310242018b4c826f0d1c09b407180e2009a2f9c5f318a2319c14d8c588be717cc14982a1199917ce67d8297198112562d985b1110a17cc67b42f7892a1da417b8dd68ed31da43b68dd291a327dc4fd88d11ae127ee14b829b1ae927de6d38d7b052636f2468c2a11b4123360088a36911b02bc0348026905320041f8466b91a220a446688270fb2))) (q (q (ReplayFast.packedGroup 6 0x85c8b38b6106c6218443288691b2214c42a588ff164901d6257916301a21c1c3828b950dde2e8412d8ab90196286c94188b710d201d40ce8b2522ce2d84a9989d480eb12bc8b180d10e0a2e5437780cb14364a0c460880d116e45c443a8707169205ac2e6851f174217841fa841716e206f43a581d9118a0294592842d0d4e098c1e6879d06560ca42a98715095e458c0688705172a1bbc94188c10fa6219c2bd8707169205ac4d489a506c6069c4ea821b043201d2065c3b704b612bc55c81930b1a458c068870716921c145ca816b0e061bec2f489a717421ec40b9819d1a2a1d5449c8925164a05fc2d086a703f61aec691891b01960aa45bc8375261203bc00e800f0d9a1a6c6f442a98d0a13dc41f8f1a81df0c94984801d001e03bc6f38729138507ee3d889250b4624e43aa8d1503f61b341548b790d160dd442195631dc90aa62d087030e0a1bec13784f7065a558c91f8a9920d507ee2d087051dd60dd485189fb20de09bc1968a9882e72d8438381fb169103462578ba122c61ec40688173076e0ee45b08b490f1207ee20b8b7109e24e1a0b9c4af0f62458c12d8ab9134e05cc06883a9172a0aa450d857b02ca05fc2e88ba10bc21e2420b8b71037a1d2c22a841303f5115628f84d1099e14ba1d4c5210b0a4c1c2eb87c91be2135402784750f1226543c3889f0ff10aa62578a1b01a205cc0bf8ba104b62ae48b187b10a52059415483a9082716242f487891232105c0c28995187a1c7c0cf92790e810ea60b2851f0ba217843c483f5082e2dc40de874b03b2200c40388c522d21332154c4af143605cc0bf81fb96fa104c4ea40d1895e1ec48b1849716e237c45ca817302fe034434a85d103f615245a482a911522b4c26c8b7d097a2e3c28883b912010aa6257849716e2458c12d8ab903f615245a4911916c22e8443889d50772286ca998b2483f712bc3d89163092e2dc46f88b9502e605fc068869507ea1a7c0b581fb10820aa44ea41fb81a2174440588a90b324b220b9d1630f62176441e869f09ae12bc0b98b7d0b1220f44d38ba104b62ae48b187b1127247942bc85b3132a1c7c44f87410cde1fe20b9c83d0d3e0fd48b185d9095e2e842f089a704b62ae43d88555127247945b88743037a15e450d89950ece067c59286a7075216145ca8173113207ec368850f171e26044ea43a98e3e1ec48f287530b6e02b4ab287410ca20ea435b84550c6a37bc0c282bb09fd15e63d891e50ea216dc49c8b710d3e02b44d3858d076e064c5b0833f270e0c9c36586c70d8640cc7f683a9057618d46f74555907a1a7c8b185d90f62135e26b854c89e31a9c59244af84b60044257425b83ea096a26bc7550f0d13562eb93070e1238e4387871f0eaa265212dc25b03e2286a12dc7b122c6096c5ca83b716c2063c5d083b716c2175ca768b490e0a50e43aa91b316e1096e0dd91630a5217340f884f102fe07d45d08a1b04b61c1c5a4816b0af22e3c2aa8b7d1532172445b88bd118221d48b888a7101a500c1db8a8b16c21c5c8f88b71082e03f40e984d709aa1b0c2cb457983ea07c450d84f102fe06ec1db8a8b16c2063c9008b248aab076c28887c684b707d45d081f1143613c40bf85cd0a3e06ec0ed91630aaa22dc45e8875114e1f1c2bc80d10d2a2b4c12d8b7c8af31ec41db8b61077215e45a4455583e207d450d855507722d222aac7b122c613c40bf81f503e2286c2aa8ba1076e2d840b585c903e62df448d85e3101214445c786a5270e2dc420b81d301f920260b585cd037607641fa87888bc71ec440188750af347c45b884170f1115562e6851f0376034434a83b9169205ac2e4940303e62df440188091236229c12dc59104b513c60f881db03ea2e8450d83b715162d840c787170f8e144c28f85e316fa15e42878b8f08fa1a942aa88af125e13c42cbc5970f3920f68b187b10f1105fe0bf8b8480df0cd4459406d80de01b4a9d93a0903f207c6ba8d7f069a35ca40fc81f1b660d5c6d7481f86920d446e04805861a246a33ed0990cf91f3e10682110581122e4f6848a8a7b4f042de44f58a7a13d2266c4cd210d16063e3858102251e9610b842e8d331d5449146798ef21d82066cc35139e033453746278766044a2c0c1930ad316341dc894b11ee06da245c48b261915162a28f61048a36722a2c253048e360a29ec53d1f3209146e2453d84a62212292c253048e363a1c0c3810e8113d679f8efb049a35da217cf4f1e0a09346c043eb8f2a0faa20ac99d05224204204d03706a63bba1fdcfcb1d660d4c7f243f1978a37a21e1c259107e27ba1cdd2310cd10dbe4668ae0867b3bfc7a4824d1af50c460a380f2857b1a14160420b87f6101c53241ef80be009a019c94f0571006e00d885705721c2c1b38049062e180c01985b30b424e443c7894103de0bc467d41ef80360ae402483170c06215c385836700662634000894b2722490c290800521920a3c1888d0319b630cc67b8c0d029e33cc2fb80890346207c5e34089889a00ec2178913111500ce2da85b300660fc200dc521000a43242da85b10a4a15942d0808909d6006c34f82b72abe3b5427a833b126a180c15e820b065e0a44000936507a623c450f81ef09a2265a197c69f0b6a16cc2d885250a4e15842b185650b42155c5f78a2513ea2fc42c083d106820e840008beb10f6) (ReplayFast.packedGroup 6 0xf641e98a9518ba50b40d481dd009e2edc25c8c6109262ac2065c5b10a4202b43ae893b09d6284447b832f053a1e5c3078cc68077062439d87810f061dec0fd80b50636086c06c82b500760e0c30981af02960e8c1cb80ca83131e043bd80d9016a0c6c10d82b500760f6409c87830d3e06242e5829d034d062610d8613016a07ec05688f70ab21e0c3c0877b01b20c6c10d82b500760f7422c814a807702b45288613127605f40c4803b04c210b41954189815a013415f896f2796062215ac31b016a03643c083d307a229441c182b484370c6c05a81fb01b21dec3c18781015a09642f489f122ce16f40658a5104360f4421e8053056a013445f82bf106a13240868c22856b1a7c01d89b30ed60d4c195421b815a0c6c05a80d90f061dec2f481fb0196294449d916713e21e0412c91d50ffe4a6494983f30086013495f810d068200ec130860d14321eec8ab8b2d0cb502d6056870b083607ec09c80d90ef61e0c3c0873b05fe02d4ab8821b07ba0ad44748ca718da3194198c6c11129086e05680b52ae2086c1989571211a011c65384e708290e8e46e89d6816b1a7c1d185e90eea02d43038a95019502d68b380ad04b20f44609834125321a3405a8a0a8747184c29f869f0746181c54a89c501950e8e309825907b60f641e8821b02c64b6c1d18087012610b429683ff09c648bc29388468747058c309934b09c6113c1ff42ff828e07ea145c0ad04b2184ca2e8859135d07ee0fd877b08360fc41ea8a0f01e60dac3e381132a964a94a6e421b989e0a145e841fb950a036410d80ad0f021e0c3bd80d902720cec0fd421b83c229420fdc69f015a07ec14e821b0eba294462985cb03b20faa10dc0ad1276150c0f0893b05220a743b989f3025a23dc6cb41fb8d3e069c0f0841b00760fc47198de107a20d4c71341e1883607661e983f0834f1a7c0568dff17c21d745288ddd06a610146f941398f02036409c87830ef6069c10a84ae834f0a5c14582150d3e07641d18001150a2f4496d8951034d076614b82150d3e07640598983150a172a0ecc69f150a07ea0d3c35b02c504e606c829705161a7c10b82150ef61e0c3c0841b03b2069c1ed83d90002078420d83d102724a644eb41a783b2106c34f82170f02069c0fd813912c652fc4eb41fb842a07ea0d3c41b0d3e085c0d341fba5a20d4496d41e197a24b6c271835b05fe3ab20ecc41b0f020364151869f042e07841ec83d1099e07620f0c2150f021a7c10b84970836069e3c183d303c2275a06cc77b0f061e0434f81fb08aa106c06c83d919ce133406540d988361a7c22a821701b207ec3c081a704360d4478483d1099f055426784d5a3aa275a267c0ad030a1eac2999306899b34e41a88ce4895f1a7c20d83f107a20f4c24bcf0906a2069a246ca9d145511d66338c69067a06cc898445583f6036422a831b0749115620d81fb18ce31a43bd878301950fc63e3827fa3aa044a06cc1fb0ef61e0c3c0827f01b21a7c7a88e9718ce31a41f883db0836138c1e885431e8e113e296842d8d3e059c5ca8a7323aa282206cc78103f61a7c13f83f1085a0d6c20d83d901b2058a216c44f0f0207ec34f827f07e210b41edc3db0835113e3c0869f04fe07ec1f880f308360f640a39342885b1e043bd8d391a76329a1f8c3f1085a40d41a78eec885b0d6c1a88ec887e33d4474b83531e5909fe0fd87810f061dec13f95710d3e339c490908d0836011c1f88ca7082b02b40e2945d2a2e25ba1f8c7832ae21dec34f81fb0f0209fc67384e7124109fe20d957105fe0f641ed84e3196a31a413f893d199d0e8e1ec841a85ff02b48c2951722490bd602c84930062113c03f82ff166a1f5215fc85902fa291213bc11f0b0107ee20d80ad03f60afc8b383a30ad2184a0fdc78103f5089e0b582f483f71a7c05683830e160fc41148603044e003413b81fb0636098a209d0711dbe0d4c817440587b20fae46f83ea837f27fc0088a1a837b0dbc3258011052905ee0bd81bd0ce905ee0df8a2c82f305ec0bc428994e6004450441a78ebe069c14482a31fc10d8634f83f506c2498c93a406b80d649e4280848c87ff3c747a382851e1d0f2643b83c8879b097c9184301815a0fd4a8584bf060106660cc819309dd0ea6949861286db2b8451b836f26b50d8e4eb81698c960a540fa8168852b29841188a4e85070a541b1829d05320a0c82b8fe30d3e251484083a9009a0db420443a9853a0a6482b80ad044d0d8e3a68e59053639244a2869f015a089c1c1836d133901d603a80ce865b1da42028a5c8657297c7564263a02a3af41a98fec807702b449d89450d3e07ec1318a5f050a2f1472783d10076392c16688f71aae0aa470782490cd624d472942a987420afa131c94503f602b449d869f1c422a3c6ef83531c2e0f4447b8935057e0e843a441fb8d3e0a0c14e81fa84b71a7c3de91630dd508de20a83fa843707641448fe106b63ac20fdcfe103f60e0c75841fb868e24ec7ed83531f9223dc6cf8935057e3f741c683a12ab63d8c4458645049a436411b41d9834e0d6c6f4828b1bbd069e711828b1cad05fe05b80af074905ce4a2894f0519019e033924481df02ec85740a5814a1edc03a8a7a81970f4c1ec83dd07fd029653a807584b612bc55c807522c603443838b490a9a100c3828b9502d617343778ba113aa)) (q (ReplayFast.packedGroup 6 0x1d54a1c42b580ce006c15a8ae113aa1c6c9039324856b019c20b8755003602b434f8895014a0c2490183d107a60c6c2e584b70749019e00d83b7056a019c581874f0882441466e406781a2019a15ac067056a03460688894856b0edc58182b50882302c173c01114520dba15fc44121f2285215ac01b0e9e1e1c2d092230b1a1c6c3a08a39076e1a7c05682bf05ce0ad44db42e780361d3c3c385a10b1a1c6c3a083b7052228e40d5857324f22c0c1739222857f488c581952d076e0afc77a42e7a1ae544a15fc1bd08810ad619f82e70c0a49e4873406780360edc4e5869f015a28e415a806703261bac163833f0c0a184438c83010785019e15f82b500360a4451c83b71396163405681ab058e43ec0f3832f0de2019c3a0866f06550ad61db82b508822c0a197c1ab03ce0434190432b803628e4180d2790ce10bfe00d869f085e53841a88db0858f163400d80ad0c02182c93b83c2857f006c1488a39076e272c2c6869f057e1bac0d581af06da0b1c888801b076e272c2c692291d32079c38d82b4857f006c51c83b7139602b419f86050c1a184438c83c31292128433842b580360edc222859d0d3e02b44dc898f13610a8653f801112ca2e842148b708523169c4df40d181a22152145d16305030a043d88b031746480c5b98b9d083a03f420085c085032c0c14087b905162af40088a7885171ee42d742818f62480c581841d16061ec490184c484c72d343dc8b4884c31f042e0403b8d823ff4152803a84bb3ffc14e8e468457180c4c3421b85360a3c75642158502367a0feceb105023af20fdcffb20961b2482941e9830a14ec115406980d24e920dcc37127dd06c64c181b682f705ec9cf41898eb6248a0bdc7ad05420a5c7ff4041848a3ea200dc01b083a01044b140658f221a7a020c01b015a0fd43d88065083a01040c991a5097d01060208065003610740bd83b7112a06245c781b10d42069e5b08ab9153a192c60580ff0862069a0d8cb6115721b4c2118a9d0c96302c07f86a9034f203c20841898e761f1c0bd801b13ae02b444a83b70b1a2e7c2f3851116fa192c3328189274208e49b1852115ae4d2a0c4cfa50a1e06c20bdc06503ea1f1c0bd85111562006c2e387b1112a275c246866506061b74287869682f7019400d81f50b8e1cec3d88ab50b1a22544eb8abd0f8e0fd424686a90606103c55880930a26265c34b82a70312243206cd1d5083901960208a75003629e42e2895712b6107439d83f50f6222542c6806523ae28b451b80d914e205ec53680930a2629bc34884bd0312069c85988a30daa22b445586230cc2229448f88d309b250643b88539006e1d1c37092a2834f1aa452741898b8a11ec2a384b90bd6115c1b2417b8cca11f49e78a4e81b328dc53a85c50a2229b4514942f0d22143c53740658082006c20e89cf23ae30aa020c7bd00371a7c05683f50f62006c20b804100ca1eec25f8a7b14ea299406783b712ca29fc8f9871712be0c9c4978593231a0e642a5929a819f105c1fa80ad097e299453a889514f60be40df857f146e033c52791fd0d4e24cc46d92c514de143c5388677083d033e0df82010da1019600d84170d3e0fd43d8817b0f76184c1db806503122992032c1a70c2501063dd80410c260104067801b082e1a7c1fa87b114ca29ec0bd895f09f501063d8801b082e019412e80cf0f76010453f869f07ea29944b28a7b064e0f248f9404181b20e9c032819f01b2006c20b8aa5019e0ac43c0873b0d3e1ec40dc88dd073e07a451485cb0226010409f828a83d3096434f81af036a172c42d83008373033c51b41a9a29a09ea06cc19f03d216e403280210f7617a4067801b0562105c3bd87830f021a7c056887304f61e544da83b71cea0612067c01b082e02b434f83f50f62036430987bb019e07d45568abf251a37da06cc0ad07ea1ec43dd84be80cb019406c81a78036105c3d883b70f7604e206cc01b082e2994032869f07ea1ec406c817b0f760edc0c4ca7b12be298206cc065076e006c20b80650f621eec065c96514ca1a7c1fa8a7b12be06e4a9f406580ca006c20b80ad04b20fd43d881130c26039407487ff037e108c3dd84bf14ea299453d8a6f0afe1d2c2e18a4f296a29c428888952946109a032c06500360b0c06587bb01b2006c20b87b1076e04e605683f5019e12fc34f81f521e62ab206cc2150036105c34f83f50f6229943dd8a7b076e298419391f310c624b2065c06500360b0c06587bb015a184c06c80ad030a209451b811300a628a45378de11d7a134475c40d9904a4c1a065c7b1019607f43dd82fc819706fc5e58a0280cb1a7c3b3878102ba14fc00d84170f621eec1db806514e61a7c5af8b9b251a2dba032c69f02d61eec00d841714fe02b444a878102ba032c161873b058a0364032844481b3057482f86cf200e0d4c7f44065815a20942c6878304b217a40c9915910b606dc3968043045a2124300941300ca00142b940cb82ba006c16184170f0202b412c869f019614fc3dd83b70b1a209416280d904c62f14209816b0a5a29fc81a9063026221b442d844481b31a7c05682c5178a073c53940cb8ece1a7a05acc67050a314201dc6c11c61006e20d80b503f604e406c87830f021cec34f80ad0076155c2b285630ac216a42da80cb003605045ef8c6303ce2ffc14886130002) (q (ReplayFast.packedGroup 6 0x56c12c882b076e1634a988013010a216c39b89d700ba1a7c3ab89c90462023419e8e871bda3bf436681cf14ed02366d8834f1d4a094c6b3408580ca163405682590072216c00080130e560edc00d8339011a021c0d6880102b60bbc210882b04da0e9409e80bf16ae16c42d585b7098e0fcc34087a908910196000841c807300040d780130712047c39b872b076e163400d80ad083a10841de80392a62279c90383d313ae27a415d805d0eae2724118806508ea021477e40658d3e08642a280650a4a02163668c9080cb3e947068ecb014600dc41d8f9f0fca44ac851405d80360d8c2178d9504a63eaa01cc421083a06ac0d7801307121cdc1db858d00720edc009844913ae10840d783890e6e163400d80ad014a225426992ed05d610dc0f289e9085e2a0c0fa82ad0a8a2afc55582e504e500e608f81a3003602b41fa8d230c92029435d84bf0dfe3d547d88dd520fe337c02e400180261df43828737076e1634056801b000222540328417014a249c0428ad7148a00e418d82392ae24b2c47789e902a613746534085814a096442d801b0d3e112418d93c5137a0c2465140658026163412c808507120192042c013076e00042218737003602140d78023014a0dbc15092ec810b163412c806590b6008a000c0130df61c0c38287370e560edc377858d04b21a7c2f39223160620e4a9680010882216c0ae8389035e0dbc032808514ca02d41938964816b006c6d88f3106c23cb479586cd172d021634f8b61164a220c118806a80cb00440de806500d736c477b40018efa1e14056825907aa0f4c20b892706360e9496880010b7a1a0484681950322211c3414001874a1a7c000957102c60d3c05a40398036029418d82668047004c20d8274802701ac4eb801300d60edc0b44013810a00e400983b701a2008c06c40d180361a7c4e589c1040a1f2a011c0d100d6021401c8013004610741de842100360edc2c6869f015a0a2c8b1887f07a60f5c38d945312f206bc0d582eb0f8e047c09c82130c6a1b5c11b824f04820d447d68f651eee3e8415d80371c2109067c18f691eb63dfc15d80371c0d08de62489c2842721fc3388213189249e2109c69f04260d4464d92788427320493c41399ade361c1a88d9281b3008c4cf40d1803600e4009869f0dd601ac01183b70b1a02b44eb825b0bce1d5c4e482eb0462245c068835b069e3e12068cea906a23a7a035c01b004610740c985e9010a004c1db858d015a3dc406889cb24ee1cbc035877681a3008c00d88970839021600d83b70046004c01c80ad0cd21c7438d801b0d3e458c37581af06da08ec17f40398026008c20e801b076e163405683d907a2480c01c86692a1e1c7412f80170482034404291d522c6108400d869f1362328c4a680d8810b02141e640d980361a7c09c89e081a3008c20e83d101b2034209cc42f29c20d6c1298d6c81b3006c1db80ad007219a404983cc8073008c20e801b07a2480c05683b728521634145889500722c1c302860d0c221c6433881ab11721ae493c86531a8900e6011841d07a20a2c34f80130036008c20e83d113620f643739203015a0edc8ea81e50602084c54182df1d563c141ad8fb28027008c20e801b00260f4490191630071034606c87c68073004c01c811f004610741e891d50f8d00e6011841d00260f4400d920323aa10841de8857015a209415b82b100ce0edc44a803928f22c64a2387a71b92112c5418a288073008c20e801307a2006c21083bd10ae02b441282b70562019c1db858d0cd203ec09c825f0a8208dc0688037089e3bba009c02308420ac415b80ad104a215c20e83bd00360edc009837b0cd206bc38e871b112a458c01c891b029648a403380fb0272023c11bce590d9e395209ccfe30d9e3f7a07dd0730d9e41b2047c0371f5e374c83c82cb070d019e80b8e35201a00dc7e24039803600944e640138046108415b885700361a7c0098067023e008c20e889b0f8d004e011842105620adc056882510ae10741de801b0b1a00e48b1889b00261c6ca29808f0e8100e600d869f07f6267406880391d9600dc41b8ee1066640c201cc01b08121a7a01bc03701463b2c268803881a3028c00d869f210241d477985511d95019e4ce81311335008e011801b0272019c2c68a3901a21c6c911874f0e821e1c8e185a101f649e209cc0670046006c1db80ad082e24d4334871b014b029444a4067815a008c00d83b700ce105c47b893506760e6a033c237160602b40118825260e006c1db897b058a019c15b8a39052204e415a82bf8542167215ac01b0d3e419c81683531db904e62c6801b015a06ac5088ad721f64ab42ce8dc9027228da11bc0ad0046006c1db8237056a0dec3788668856b006c011823712f602b41db82c500ce0adc34f899b0886008c00d83b70b1a1c6c9118741057e470a033c85700361a7c0568066846f215c00d869f015a105c1e883d300cf0cec11b402380361a7c0338417056a0db410b82c707a60c6c01142c78d3e019c20b836d042e0ad400d83b7015a279c7a291d503ca0b1c180ca7b14c210d451642c783ea0c0403384170d3e0db410b82b5003602b44f391d51e8a31e463b8c73076e272c2c683f5156e2afc555857702d61c5c74d81ab035e2b5c16382410f4a3c14397838f072615cc1ae847b11862182180c0670036) (ReplayFast.packedGroup 6 0x411482a8ed30a5a02240a7901f06ce0aa2082c1470061023e00082e905c20b948298f8f2a5a40fa018c00100b239ec7fd803120a60b7404781fb164d023e00080591cf63fec018905305ba023c59340e580021cec2fa408f80021b2c39d90568063000467d8cfd027a3e3c07281830002412c00080e5027a3e3c0a1828d028a00047fd80e5027a3e3c0a18fd11b7a0164018828d00921f3c73d86bb0bea1e8c81f87fd011d00c6000825500b239ec02b80a9059e047c27685110a1e041486587eb208a1f5c018861e82871964844864326ce4ed2072c001027a3e3c160809f11d202cc15e827b01ca117c7fd87cf00b239ec01b808f02b240fa09ec0011ff6016473d813d0286058c79b809f01d217b4017803d1b7a4bbc82241638002050c09e80591cf63fec0b18dbd0296092481082b3208a3f4401894e50faa54dc24791c282c70e4409e4143800204f40a18dbd12160b04474809e8287000409e805900e6052c48388e9058104f600080591cf63fec16a904b0d5a047c09e824b051a0b0486c884d061e00040a28dbd1ff6412c125811f05ea050a09ec001209604f46de814500023fec02c8e7b0d5a209c3f682d500b6047c72280a10bf2040427681dd207e1aec0acc7a30be904f600080731ff601640a580010166016473d86ad21b2213412582d5023e0c3c17a904501db139c07640598002047c0a08ffb027e04ec6de828d02b204f46fa83ed0fea23f428190890c82412c81f8f8f04aa01641698234827b000409f8dbd027639140158141013e3fec08f8cfb19fa414c44a81fb0c6e060c7c7813d02bb092402c82d71041056600085f482872394822413d834a4ea4769413980020954127904b120e3cda08ec1491b7903b602580f481b30004124825501a33e3c580904a819f000412e905481030194608406b8002029407e82810e0e033c0358441145a07dc1db89fe80d71c1c0528281087e0eec00080fd014a0a0438382590f621d3c91086fb0e061fec04080cf14ba299421f93a712ca0c9c2c6851910b64ea40d783150e6e28dc0de806a819f00440fa8aad07f22a9a065c00101fa12ec2e081f50b82004455d87b9157902fe1a2861104f102b600085db0a7901066e680411e9900de41a8f70803700fc05781ee8027050c54240018002184c00d80ad0026274401b40b58bd2179c223408f85b208ca046c0bb035100de05680010775008e2b386570fc5004e0008113002602340088a7b003600dc0118df114f21d142e2831d000206fc2bf83f514ee02d453785d50a26023c53686ef22da44ea05ac4a521362b3a047c013011a004400d80ad006e008c6f88a7914f600040df857f0b0a45fc9598199149e023c53087170866062a047c5e9087239d2011c013011a004401b85850bd20004056841d0f921c142eb8199014a26b438f8022811b02b41fa8a7500eb01d45ce4037814a02b41fa8013097e000401b8963135900de00d8001015a0614046801307ea12fc01b80671d85023600081670d3d02167778ef10d823ba2033ca29146d019610583cf14f1017630686050ff227f202ac71f277d00e6141849a806f00044b180010c26106c20e8001003602b44e880a5019d008e000801b015a06142908585260e1c143a0804f0a45004e3098001876e00dc00080130b1a006c34f80ad274e0dd498483d907a2003c0c89203270200e43828023082e015487189670602328c10b876502d610b202ac69f074a28f40b1895d0996089c1804039802602b40009309001e4e049d3819107b20dd42c68039084225340db40398f8e00de00081590025008e05693a72612105c1ec8a8501da0e92000c013004600042c680ad06720e2402a81b680470004190805d00720004009872b00360b0c01b806503b2019c3be80230326021455287a8810b006c34f80a5112a20144de4067800200e402e82c303b21072032c05d00720b0c00081d9010900de02e8039058600040098737076e06bc01b806511ba019c042c36f0045019e1e984d480cb163400d80ad05d6105c47a405d80ba00043e3405d80720aec00080130e6e1cac1db858d003602b42f48065082e0bac02e4065876e02b41fa8065014a12fc065406580720aec00080130e6e1cac1db858d083a488c58d805d942a0dbc2f480ad04b21a7c46e89e9007e20c48ac89e529ba31440e182ed004d00e60008a85007207841d240398002096401c81af0f8e27c441894dc807300e400984210efa1e14000858d0f8e17a40c9908d036100e62108001150a004c507875d0c9e0a8c14b83fc806f17a42f28b3913b9000603283bd0b1a02b412c803910b6000408f80130e6e0edc042805d10ae209431d82292abe553c158800b047202344eb8449081a02d401b8067052a192c1658a8280cf006c03382d1011e3e8a033cd9b059a09547cc40378892006c03382d10a0e136c11880371edd02d6224801b016a02fc0338fb91f6a0e3c28340bf849609246ce408d8026553caaf88570e56006c04640b59b063d8412a8f58811b514c0a593b5023901762c682590072216c00083b700361a7c02e844922c64f1421b83b70b1a02b412c803910b6017422480130002275c21080850e6e006c34f8c47278a0bf41758a8311ba10bc156854505be023202ec039010a01742c6923680bb00042108065015a006c4f3803907aa))))) (q (q (q (ReplayFast.packedGroup 6 0xf1473d405f800201fc0958ffa80b7000403f8ffb0026414c722828d024a239c73d403d826636f2016c12b1cf5004e009803113a628da009c001006200b402f8a8500b639ec01e82ab1fa20ba40098e450246278a02fc001005a00f4072805f05563f4202fc001007a00b402d8e7b00be03946de8e450056048402b803101520ba485a93b7106e20ec27687d70fca1fb42f794670202132c28b848f03e201f202fc03100bd00b6000805b1cf600f40188ffb011201a46de80570252095409c894320960acc4b9863727523f441b38ed3041202a485a901f005a018a034c001007a3fec01880970bfe026c7c7824b00d1025e00081b5006200f404480492a2a3fec67d8cfd012e412c1258a271f1d025e0008031007a02240248cfb19fa0c62044c00100b639ec7fd8e45024a0b7401889e280b7000402d8dbd00fe03647fd40638fe620da02fca850571016e000803d041a00c402f8043012e016c057801b00263fec0318069896a412a031c0010062010c9c9819100be025c2c58cfb19fa092c7c785f1255a4a4c22884811401004e00982b880b700047228031007a010c9c9805f012e162c67d8cfd096a128c825805b1ff6092c7c784511811016e000803d006233ec67e8a8505563f44051805b2156018c604405b800200f40188a8505563f4402f8043012e12ac822848f1f1e222493894c5106e41543158ed2807b000479b805b007a01a46de805f0112000467d8cfd0d5e412c12380f080d30004129824501a100f6000807f013e0b047fd87cf00b600c467d8cfd007a3e3c03480a1003636f409986d081431bd427e8069252603dc061915909d2421201ec001007a01fc04f805b014e36f40509286814f000403f809f1ff63cdc9f29129014d0286000807f007a016c3e78ffb013e028481f817f058200c467d8cfd078a13f406184e9251102860008423014236f400d9293250d028609983ee807b01fc0008f370062016c04f80a1208a00f40bf82c11ff633ec67e891d11960dac9d281c522ce329c351898904463e3c44e8dbd02660572061c0b703c60f841af40a189ce012c4c4405b800239ec061805b1b7a3cdc05080d30002030c7fd803129b1034e0008ffb0252093c16e80a7102e213c18740a78002231c10f80d72095016e00080a1007e030c16080b31ff639ec79b8031014e3e3c02d824301b6208c40b80d3043e1f3482240d38002030c018829e814f000405080c31ff639ec79b86a10062029c82581fb04a20352061c001014239ec79b8cfb19fa034c6de80e5055e3f4485a88370f8a030c078c16d1f1d030e0008cfb19fa4ccc12380c3209503960188a8481a700040508e7b1e6e00c45428001055e3f4485a88371032231c82580d3043e035e810904481a700041578fd1216a20dc40c88c7209600bc06b82210c5e034a06bc001048a3e3c67d8cfd040a0e8480f835101a71cdc82a40a18002022604f807f80620c8202cc48f079500c6000813d1b7a016473d805701a6039482581051c8a022479b80350142047c01888c701e2205440e81d50fd21f943ec8ae301ae01fc9af8ac30922124c0f881030d52228a018c31b0061034e00080e52096022479b803104a60472044c00119f633f4044818301a50226000811b1da6412c9d48001029e050c02c8e7b027a36f402b8089020a3914050811f0c7a53ac822849325fe1f543f481030bea07743d1903e828713b40a1814f8002034c0009053011200c402c8e7b15fa3f441748ac28287000408d8ed30dae4ea209ec1490061046e0008089020a39140e78a3681a73e3c00080890062016473d831b15860aac4644089800200c4044811c811f18dc9d440898002016473d81051c8a02840188057005602248258637011e3f441558afd0646239449a83171f1e414c822800d009a081c323844d1da609f41b39055203e18b40a786e322661c44339885d2ade09e2047c0010112412c31b81051c8a00ac02c8e7b00ae028408f808f1f1e0b849d48ed301a614a439b90550a5a4114412921d06ce132c80f814f11ca08240b140d380020224825811b0e6e00040478f8f0c6e4ea4769813d104a411402c8e7b05c22c3c0828e450056015c050811f20aa18b40a1815f01a61f84860873f217e11742a08a5282870004226820900b239ec0828e4501421efc388888b1076117485a848f2386414a09ec00100b239ec17081051c8a0d9c80f897f029e0824015805701421efc3ee81cf0bdd046e0008089209618dc9d48ed304120414722802b00b239ec02b80a111ca24d413e9045068e0d9c82a844d203e053c3df87f1111605c403c911c811f000431b8cfb19fa046a044c001020a391401580591cf60284018824d1f1e2bf47e8808f027a050c80f8089104a2c3c822844d0c46124c0ac845d111620cc489832904c905660008825208a113401880591cf62bf47e8808f161e33f467d91310286407c10481051c8a00ac02b80a1023e14a40ac8ed3036618c49d44159829e05acaa04089800200c402c8e7b15fa3f4409e8143203e023c10481051c8a00ac02b80a1023e0df41bf8ed320aa053c044904502b214a490e84cb02c7035c3f087dd0f8620cc2fe41598002407c769814f00b239ec7e8808f04120414722802b00ae02840e781a512a605ba044c52d0111050e1b389d8827b0004472827d1296) (ReplayFast.packedGroup 6 0x28c53d806b14ee4d440f1c8d322e20e720a8c289170903ee355800307f20ac45b880fb22ce348c8ea94bf012e2e3c21180f906da06f419b88fa81f70ac415a82850d56000c1fc82b116e21d5420181d303a2132c2c694f91532132c3aa94f903c6096447d806b1a4e3b846948e5115ae46140a3882b02de05c412f851d201a054438184f724ee03ea15ac3b70a222e3c0d3c8fb153a1aa40d342b18d56000c1fc81d1050a174400881f5155a1d5403582b10aee14e446a909f0a621bbc0b842b1a9f22ada14ec093014d0a163558993080e000a125c59d088a092a13fc5a30b6e05ba13ac7e70331028e04b80a30562224c03580a706da199413a89bb037a4d8c07b873b035109d6449836d0cca000c39d82850285028e053827508d20ac413f8401077a12ec03588930afa4c0c46c890911ae465c2e2836d00ce50bc212829f0d221a8405180cb0a1e487c368847b05390ac613a889304fe0ef4158810d0da20c1415a84bb010208041dc81be856b029c086836d1126199419080030e7604f2158c0f900d6224c05380a30d5222ec4558903084a0dba13ac7bb0e9e0964910827504ae1452156c0970e9e19741b68723037a0c0c7bc427f84fe0ab4532801116e10ab68ee84688147028c538427f855a2dc413f82ad0562475c05381bf173a025c5d680f9021a2e3c45d88af232e260457042b196e20ab60088a65014e01ac21e86d311260b9c2e286a1081e0dba13fc43d04fd0aa60088a64823b0c9c08e429f8d52109420789030b1e22ac61b40a796fa029c440429d8cca5022142c36f00f206fc0c9836f0006224c2c683b70cca1cec0de864903510a066d58104808700fc021809e84c705742f493a1037a04920acc15906b60a7a0b1c16301f90736745829b1d2d058e1ab83551de503f67ab816306b23a6a065ca6f00222e12052c27d013d01ae065806b0bb21ec414280a480d70294131806b0196029453a8b85173a1ec407e8b8f039a53cc5b883f9052e2d220e6c281084629d455c81bb164a48040c791010c2501ae0528263014a0734140842314ee29bc527829d0d42032c3d88a7100d628b407f93b9116a184c42583b714c2448451b41cd83ea032c3d88297002202940e68aa6853b032c052874f0f624882144c97514dd098e12c80cb0f62098691182578d621acc10c40cb8196458a0e6c1cd04ea09820e6c26104c61ec444a82590502108c0e68a6f04ae184c51683b713ae05c491187030df61fec527829514e203fc19b42578f620984035c281087a01ac0b841cd8502108c38d80fd0f620fe400881d103a607d40e686130f8e2acc179858d13ae2a74118830304ae0e54435886f213e20b493a86ef06ae19ea12bc51f06920d3493a88b7117a20b445382570cca1b3455885910a22518455a426392560a22130c0fd053a0d1c3d8826129e62af40fa85c084c3020407e40cb81fa032c1dc826304c22e7c2038a7484c3032c13083b904c603f414ec4070b81032e06587b1191d098e1318b4a81b71344152829d0305033e72b8e330536033a068c2a901a2036c0b140d181a22b12154c00301a2405a150c2a100250a8e472894b04fa0062150c1010d8205a202ec2a105450006000805c8073000401c403b800200ea151c00112510a8600088e0853f00045064297800236320bdc00102f50a4600087ce80530004014428f8002207a146c0010be50a2e000867c80df0004037428580024df2141c001092909e600089f684eb00043da426780020bda132c00111a1097e00089fa84bb0004414425b800225a200cc00100310676000819c849f00044c8424b80021892117c001045d090e0009226848300044fe41978002065a11bc0010f6508d600086e8846700042cd422b80020f1a114c001053d089e000898a81fb000407e40038002000a0b0c00102c1037600080dc844700048e342218002177210fc00116f1086e0008c048433000442142178002261210ac0010519084e00088ea84170004a52420980023452103c00112d90816000950083fb0004a7341fb800212b20f8c001292107be00092b683cb000484c409f8002027a0f1c00127550786000932e83bb000457841d98002316a0eac001116506d600092ae8367000474a41b1800233e20d5c00119ed06a60008f8c833300043c5418b800239020c1c0011fed05fe000878e82e300043c4416f80021e320b6c0011ff905ae000904c82d3000482c416380023cf20afc00105c505760008cc082b3000476b414f800234220a1c0011b7504f60008ff882730004827412980023ffa092c0011ed504860008d52823b00047bd411b800238a2082c0011b41040e00083e88203000482840f780023e52078c0012001039614c829d0025036e14b801281af000406b80131d5e0a1475b40d981b208546d340d9851e0a6c6cb40d7843607f206ac6930025034e115898c81a30a6c2ef40c39ce20a3c73540a980021fe445940a796fa004453640a380222e3a050c0010581017e00082c10636017a04dc07f0f8d025e5928011149d0226008869d14e501fe37689a680d303a4089406394ba00445a4405f80020b8c07483210581016e00087370e761e2201ec00121d23cf2018c43d0c6500b65d687c68027004c018891a8027000403f8ffb007a000403f8ffb0026414c02d85030059016e000805b00be)) (q (ReplayFast.packedGroup 6 0xe418d8019014205cc0f283f7028a006a01cc31b042a039401c413f8cca2252072c0190cfe039209dd0791ba6124c839411b95461aa455a40f58aca34da079c707124d030605986990181039613e817e81b70dcc48a40d7912a0346332836c818305bc39a817e80e70834108805e8077062c01d80e5030500ee0c580e5054a402a00cc0d10182006401cc31b013d006618d85d70bb2034407280c100d6169c3b1803901e61dfc021890b019a225409f80c1042a4874106823701ae036c01d8997170601cca6e92e70031035e90e80d7002503ce06880c100d600e43bf85d70bb248743b1801b05320a9406bd01501ae06e47f6834d03a60df452e40d785320a9480a900b1d7a075c1ac938914ba0d9c7f640d1823603442ec80f30bae169c1888145027653744be81bf003617640e8877f01ea478406c81a501ad03d600d826502f600b40d2806306ae0732068c5d9023601ac07a831101a103d62ec811b01e6051408d80f5014e17642eb831102d602840a8889506da241c282416b8622006c91780a723c209940b584930e76065a07ac5d90236175c0bc822f047e0924059861311de03d430c804b0e764a5a124c0a1243a0b1c309894b120e4ec211fc40b01e508be08d81790bb2074603580d181a2478411940d180d603420bcc5d90621046e08d8a8500d6175c2ec85bf112a05e45398a6f14ea14e434a88d5114a136456984bd050a029a0bcc11b045e22542eb85d9047e05440e88629111a05e405393dd0bb2054417c806b0b7e12f460c88a5120a1b643548b24847f17640bc8574845f052400d41798bb205e208dc5d9112a046c71785750d2a0a220bcc01102f1062e7158e4f0536062a0f0c36706fa389c2fb8de08363264c53c4163884a0db20acc32d003503f603580fd02c605620d5c133024e39ca0d4c11f0f8d05b62c580a681db18e4a2d40bf84a20db2039c835006e2a92016c0a1013e00b44a38264805b027c01680a1016603b2016c0bf166201ac068873b00e6006c0b58197005a0af2062c1c50f8d00b600d82f1051a028404f82a7252e06a4270851309d20314016816c8353028404f80b301e623bc07a813b0c323dc4309418982d6124c02d8196817f02fc0c480a1013e02cc47780f302761c1c1c583df2532277a0c4c0a1013e02cc34c8707048105e60fa80fa817f028404f80b30d321c1c12088ef12ba0e2c1da80be82db01ac0b6416b83c20a6c0b5416d8f7a03420b5c1e105263d1a0b0cb8f03ea29c20aec1f516c1052e49b80a680bb0174150401b8636006a090c0b3024104b63de8002819312e4053401b8192006c001412183121a643de40c98242004c44a869301920cd40528241173e004c34987c114f1032600980c9112a1a5409685150aea02bc0868998825b225404f822f00261a540648513025a2e0c151809e825b004c34a86930192144c09085830e1a55745c441218026085409084a9112a04b447e80ae8243027c86590c90baa24ec06480a5238a184c029c0a300a5046e44a830906d904162ec869902fd032648d80c90266046c48d40c9820a048418580c914ed04d63a7817e825b0b140b686cf02d5046e096811a824b0dfc16d40dd985a1ef2057c14b0cce246a04dc1930585006e39d836d02ba246c450830d0026037401f8113015e07fc0f98ab90136064c092808b0586006c9498321027a1fd4360816c824b057448d801306da228406e8113015e07cc0ff8135157102be009836d02ba246c45080dd061a1ec40928a2d14ea02bc09ac0a312c21ef415894dc815f064c4ac803f00e6030404582c301f202bc96181350fde236429c8a7302f24552092c15d13b5037648d830d0642037409e86c1024a4c8c0b6415d8026225439d814506da051c0ae8125028606a409e41258d9e0414126812482bb004c0ae836d028a1cf4396813b02c2012414881b1049208fa0aec1ab0d9e057211fc36d047e0e9c3fe8612847f0eec11f8b3109723a6405386590cca05ac362813c849301244728825000a037c1da8613047e19520d8c013028a06c41db86cf0cca029c0a3858d02c2041402483b9049a520c11f8124836316340a183b70e5a0b2c1dc8049036206ac385822d0572180409e8e99035309240d442cb828e0582163c58b0c250b1636286c102790b0e88d889085830d5c2fd42bd8926029a15dc58d299a15ca15bc481014d0ad68b387c6854f23741b6420f8b12532a0cdc20f2742066c67f40058a42001486441db876e01ea07dc9df06da28b43e3861302a203ec15381db1bed0a9e4c98151112a1a5c1b682a706061232153c36d0f8e2ae42e887b1285e029c2888ab5153a078e18186a90c42193415341db8f76076c0f18b3b03b60ad421a843309190ad638b815103c617441c688950f62076c15a84bd0d4a1e6c97c81a6856b078c0ed82b5156a07d45c742b58e2e05440f185d1112a1ec40ed8511014e0ad455c857d22e61a9c24642b58f62165454e41e3871a22543dd81db02a229d453d83010e2e078c3d892c526a2151c0539213050b144453841db876e25941b683b903b61ec444a87bb04060a14a9f82b18e6a088a142d4bf06f2025a101ca7b00222e820edc3b70326076c0a8858d0346047c07d820310261f7c142809300d6019c0de86491ef236540a3831b0282384c2f78e68850b29d41db8965014e) (q (ReplayFast.packedGroup 6 0x3b9c1aa8f4c811702440458026823b459c0bd40978b4616dc0bf40118022025c08e418f8c02221a08ad13902290636592801114e9062e592823116c102661768098831305540d783691481040e081817a830703342b940d981b24c1a0bec493019105ee5b88af305522ab20bcc10d058505d608382c282e718e4079415d82da05740db416f85da025208fc11f02e9031e08f80c681f7047c07d4095823e02520b5c11f0a31045608f811482d3047c58a4165823e0c8208cc11f0231058e08f8a84816302c448d40cf819e246a0aec29d123503a6074891a82b3143c48d41418282246a0a3c147123505260a4891a828b051448d410b8216246a086c10d1235041e083891a81bf037c48d4087810e246a084c109123502d605a82ba826f06bc245413586060a7a018c1c5006104ce2d08282825f01ac11a40a980e602a2094c6e50cf1049e1088a06824b1854261408d87ca0232069c0d30565048605a842a823b004454e411780320562089c0190659041600c84f881ff006449c40fb891e146a07ac48f08e103ce247847681cf123c23940a788ce029a072c50d014d038625480a681b712ac05340d988c2029a068c463014d033e28880a6819b128c05340cb893a029a062c465014d030633680a6817319bc05340ad8942029a052c4b5014d028e25380a6813b12cc053408b8116029a048c091014d024e24280a68107120c053407f8b12029a03ac5e70a55018e03984c080a710bc27982530eb1004602983b70c26014c049956b00a601d4313801100c601fa03ac08300222e3c029810d160a02945b840638022018c1fc80748127020c0088b8f00a6024c1da871f033e0674051843f043a1ebc2c488b90a0603d2049c1b100d6004458283b50a06018c21d81368107014c0568083123601ec3e382b507720672041c093015a246c029874f0106027432e81f3157102763dd8093815a1f1c05684ed00a617a40cf80111126459c35484bb01261c94051843f225a437c0f685b50b12027408b40ad815a020e0088082815b2254354806b09da014c041916716e202b40d884bb0fb6024c5c28513014502b602980832ad602961de83b50339024e03586bb0f7a05a2041c61700a501fe8b38b7080db01b411e4053912a0294008806b00a601fc1019083125e4634570953304e606fc07c945480ff01fc48d8305014a028c2c4871b002217a40de832104c6020c25d8bad03fa460c6048f2118fa214c2b9408380d61eec156407f814a028c2c4801100a601fc0c991d701260ee43248b71290e06f403183f9023901fe02980a50182028c0088a1b031a01fc4958ae11816144c0d88011171e1aa403580cb10be1f6c36c8b711206084c43488ab064a42cc2a780b880ff029406080a30a2602940088a1b172a05945c786a9014616242f4807f163608e49d092e5187d01fe052807f00222e3c35480cb037a286c0418b9502ca028c2c4871b00d602b45b887db03621eec7558381077502b68ee885f0bb6324c0f7408398162e3c05185e900d6197c4178c95018a020c0e291dd087a07f407c85db01ea03bc05640c580d61cec07b805b0975030628880a2814b03040fa80c500a60304218818f037602944d38b8524022e3c06687bb04c10336062885f0362184c1dc8b49080e004a062c0c103ea1f1c0d391a28187176409a40c181f62ae403587c706da0c0c2878513156a0a7c05340a580a6029455f80fb00d62ae4841893311b607fc48d85c7227602c628980a6814b01ac02981bb031e10c4052932b210624cc40881f50f8e077c07f91a2814b4cac03590830d4e24c4458890903ea265c3e393b9171e01ac2888163014d014e4b2815d15550126028863d243a4b54092882480771fe40bf40398ca6225200dc1cf06aa300a00cc31b0036012404f80190c7a24fa00cc31b0092027c00d8043003200e419a817f0c760c5a01cc01b0636012404f893f0636012410a8019013e18ec0bf86990076006c01c891b014a0db414383070346014c06681e11c5d029618d8049003623dc04f4053819e04a415290148093006c18d8043007208a40708019042e0c6c00d803901e605fc0f2812100920edc12581930161012601c81128037006c3aa804900720c6c00c828d014207640298689018a16f2029c049063602840ec828d003600643aa81c88037012418d801b005a0fda024c0530092083401c831b00320294060817f02261d4c19a817d0326163431e90c9093a20fcab240c180721f1a029c0c30032012418d821500a602dc34c817f018200e4105870712764862061c019042d014e024803912360c6c333404980a60c6c00d80d90072246c09980530636006c06c80490072246c09388f90185030601c80c10592030401c891b0636006403580a5025e066405b869881830c6c060806b04410306024829704b5014e1648039863600e402980c1014201244aa81450036036c1fb837d01a1036e18d80a1052200643aa81e501b60972068c31b007203040a280e50cbe006c07080a10092014c0d0895504f20a4400c83f7166225ac3bc93f3243a225406892970586277a068c0d1014d039605080e500350386060831b00d608ca060c019018200e2029c51306360384016805313bd0396483887881c300e40a2803900360c6c07380e101ca041448a82650a26139c0c480a681cb) (ReplayFast.packedGroup 6 0xd5407f404f80761aac00f863522121cc4a1080f280772cc4083838b076a503c1f383450b7a181427280aa803f1cd40484015800a031c273815f016e007c0068015009e01ea010c0050042089c0b2803a809f026c0d4403b80da00ec002804f0042139c0af826d017609c411384df003e01640ac814900e218d407980070a42016c0d880c30bce03bc10e91c50e7601e2073c1f700d101e61b6805904ce066403c81be818701ac3de849f024216f2038c36d05f2013c273815f002a01b402c80710c0203cc073800101861aec01c8cdf076a23d2073c52106da02dc00f806b02ea1c7407786db093e1e8410e87fd238a184a038c89506da19940358bed047a337c02080290072030c0cb81b0804301b401d801f002a013c02c800501ce02ac88485210a6618043018605018e4d3c06f85e5098e042404f815f029209b4077836d047a00843a794eb0206142c27a856f02f2111a010c0df013e0524035836d002a08f4029815f04da1d8408787a1004101b602784e50a6e039a01dc071018e013c03880ab0c12180407385332212016401d81e5000a14849a785e500da050401b810e80db148404f814500da0a9a087c895036201ac17c814906da1994036804100521db43b78613285e3e941db818a80e30164027803b03ca06c400284e709be089c0af821104de043c0ac8149028222541b680370cca066499b87bd0eb601c44008a0480e3013c0f287bd0e3606c439d873d00e2066c2da813280e3084401b80710c260f8409b86b90da5066644a836d0cca0164027806b000607749ca863501e6001c41f85210ca242dc309410f82be084407d85e50352049c01b897107c100ee002804f0076031c273815f042209ec35e86030d0e03cc29080fb2382054ca428027021e4dfa01dc04f000a00ec273814701560284301827a8077013c02c806b000a027c0af82f90292084413d836d112a180c305866501e6001c01d85210a6606c40ba806d005201040cbc4bb0eda1dbca174175a66e134a0b9c0970d4e02a2083c70d02e503a6348815080a3394c7a480111d0501260d5831e800b20941dc800506da06340a88049036218f402880ab00f602be44a809703c6033c06c406384be05ea002c3b90c26018c155818701d201441068005106a070c083941c800b061c0ba820d00a202bc59880510c7a001410693a91342083ca7880270ae603cc049417580a2157431e8199016102be00a817481330e241b9915880c70ee4309818701d2018c59880510c7a0014106820f032e02640838835034102660578099016106860028b3101d2014431e820f034208340ba89a283430bb408580ae832f184c07485710e361c7c10a86f122d60ea408586be830f0ee403d413da01e04f43b6901080c70684155806306ce097a031c19702ee061c598800523d2018a0d0c19702ee018c071826d0429018e31e805100c60834013819508320664045419d89ca4f420ccc19901e5065e03d81871662014431e80050162139426f80f30b7a07140cb8612833351ac9d49180832f0dfc8e24187830e18f43aa875b00a2028c07087bd0b76169410684b12aa9061e31e805104d203ca0c2c2811b4d00460088c0282ff004414a40678022019a0b4c011091104a60088436822700442f741058022296a081c01110e503fe00893ae81b3004453840d580222982069c01114e5034600889fe8153004453d40978022293a034c0111459017e08182fb07820efc7e540198362044c06a4009835e07a2000c0190012017c00082b302510006034800100be1c1438181850e6a075405485b30b5a1c7404b90b701f6020a04bc487216d01a6000805f003202c4074805900d1000602f800100222974035873503e1018e0b6858701e5017e004805f020a034c412824280bf0044000817114ba018c058836d112a0c3404b805f0cbe036403f82410b5a16cc12c85d9003207ec04f8227030a03ac31f8187076e00ec88889e8812f0044031817101b201fc52e82410012000400c82af0556090c0fd80d101961cb407f406386da09042d685b302e2030c0048001003204fc44a806301d205641218825013e052439e873b22621aec01c8cde80c700441b68a5d00ee0c3402f82ab03f60a3c0d7816880bf1cec09c40098022176402f8063012e12640048001003251e44128def01d20ae452e836d027e04e40a1c30d112904e609e9011069a3faa094c82500d31cd4037400980be00042ec8069020a087c2dc800881ff061cab2406982f60394058800100c6030c12080970ea600442ec805f0932225400c836d045a209418686011bde1ad415c86ff040e3f02031c73500be17640b8827f001312649c040018002018c07f908f02ae07543a985d90456002412c80690e3e0864041956480d30024058816d00f5002600480010032096403485b30eaa1d4c3a78129274e423c0ab813900de03a407d87270fcd04e603487550002423c00786390e0a03ca034c1d500c71cd400040098002006439987050e06163407f908f001e03cc034806e800305c439e82590002041419f800903b602c2004c5d9051645fc12c8001020a0d0c0ab800f067e002411180190272018c079824301f603a209cc00f002e05c439d801114ba006409c863d06da090c074811f00ee04fc0a18dcd06b235aa09cc01114ba035c048c1b30272)))) (q (q (ReplayFast.packedGroup 6 0x7c003801b112a00240128165013e18dc112863b06da0004332813d0361002600380e50dae00bc003801b0012180ca3f81650429002600f800b0012005c072802f0036157c08c4009803e002c03781b1112a001c301860100d6006c1b680370c6e089431d86ab00521994072855b00fe1d04064871b00121ad4042805d06b241f201bc165013d00d60b2801a805f007c0058377003601eca6e81a880534e54080400786da006c03d81a9007201ac00380e502da22540b28067004200a41db81a900f6064c8d281050c9200bc7b687a3006900be0de81a8805300a4a598c09037a3de2010c7bd006d001e00d807b0352064c2f4803900d622540b280670cca001c3de8cd52026163401040078076006c03d81a90326007c00591a5112a199400d81650326491c1bb821529ba09ec088860b005e001ca05403b81f6006a01cc01f001601bc00b8001003e002c121870100e60ddc5988d41024a186c19a954b0bb248f400d872101f6020c0b2807b08a605b432a81a8802f005c3de40378072406201ac00d1ee900be0b28043023d00ae176811e805300a473981231c6900a6098812b1bb5008693b8006803f006c0b1801f004200b408b4021803e02844a3809e803f09dc00dc89502b202c41b6806b01b2063409a8096802f090c3838000802b23940024011807a03da007c06103260252006c0970d520362005c36d001a038406d8005001e23740b2800a801f002c0b28005001a028c06580db01c22ce40058895061a005c6648c5104a62f02005c00d01c2032c06d80a3000a02c4067889506da002c15381470282003c008801b24f61b5c66f86c10029006e035836d00a6225439686630036007c0ae401b86da2ee4309801b033e31ec2b9401b86da0eec0bf8347003635bc6f68e5f1d0e00ac0898057034a053200fc06b00a61cd444a83b7077206440c986ab154607ec1a08c5719be046c35481608023002c00680db01c200141b6806b00a61cd4002800d0146036c06580e106da002c15381470282007c0208021012200a43178010803f318c00f4011848a11fc0088d5480533bf47338e0d0c5e0042010c00d01b60db4002800b01c2010400782a70282051c014806b00a6033c058927b0c3a1b5c66f80390f7606c43b6833d06ae0142007c00b001a036c070800506da0a9c0a08147005201ac02988950196028c2948521014e003c00f8735008218bc1ab86ab006e0da46d886e300421d8c37c891110360b0401780351aa9008601483570c5e008201bc005001a038406d836d001600a405180cb054e051c0a08521112a029c007801f00d6014c39a804106ae18bc062917f25aa00860d8876d00a1007e5dc8e631bf63bf46bc80570056044c3f087d700fa068c309817f0e3e25da007c52906da2ee4014806b00a6198c39a872d0626003c309819f07760d1c00d817f1ade3c0c6f68e5f0056044c02b87e10fae243c03e86f7034a1b7c3718e87272e3bda00dc253048e11fc0088d4c801f14849868af90772096485b80270d5645fc29f806504da2d5a005c00d0016148406780cb0146005c2f485e710fa00e409493351a2d002e00680b1001649ec300823d04762b5c1d992e48017002c00680b101c2036c0518005003e0db4033800f0d56174c00d401f801a02c40a08021003708e40c7823a8017003405880050c72428c00f84790016006c0a0823900430eac1d3815d0759007e00680b12146038406d80050f9206c41b6889500d61cd40748b2e8037012c04f401788a24e8200ac5250679003e59c834713b244c4147813904a63142006c00d000a003c00a80a102be051c2739338802b003c002804b02bd003e0078021000a005402280170036139426f822708da11ac44a836d02ca19940ac89df0d56007c07e873b0121007e000806b00761b94a2d87372866315c0ba81f107c2037200dc017112a0084002836d0cca006c1c280f50c7202444ef86aa8037031c0028021002a012c04f8141269e005c44a800f042201ac3e4846f0362007c01b81290f7a04b48328edd1e8a3934740868f003500de2c285210bca1b4c3fd86b30dfa001c087401f87be007a00bc005002e00dc0a0810d044e4d3a01bc00f22ce07142f48021000a3dc40f594dd0aca0f7c1f1801f033a03d431c838b0775007e09786ab0e1a0e2a00bc005018e05941134015801e08440068021000a00540138017006e042c08880fa802f084400680050042003c00a80270c2606542c681b70352021a00ac017038e005400f81570c2616340db804f023e051404f401f82b6184a00ac12707be4562007c00d0042001400a800f0a4e09ec35e86030d0e02ac07984e5044e53c43e48081009e000c096801f01ba070403a404f801e005c08f8148803f2be43094015802a0114005800d004201ac002801e80770004389401f912a0db413d86650c06182c3088007047a014c00f87350d5609ac1c5401580760ebc00a403b800a00840068211004e072c41a8aa501ae007408587fd04f61bc4301860b015603cc003803b29e2007c355403b8412000c3cc8080803b031c07d811126fd0056010800500761aac00a80d7009d005603580fd211e07c2006c02100d60014006801d112a005406f809f02be050405e826d01760db4332804f0006016431a910901e61cdca1040599caa3a1477490791e9e) (ReplayFast.packedGroup 6 0x42cc68088ab0126234c1618539258a034c2bf937101a1001e911800080070024034800501520964035818d000606c449587bb2446034c04b853911a622ac015825701b10016003818d001e0364005800500d207e406740058012001c0c6800f01b2002c15b85e50b8601ac0008259000a03443c98193002203540228717253615dc06985d70e0a4c1c18980c5049d004600280d10326025c003818d001e036400582b70bca01ac00f893311b61c7c189853901a5002e004800700d606342e1913b11a645c48f9800b01a9003e00485c3097a0092003c00700d2025c035800b01aa00c41b6400b800a003a003c027012e0014068806b29ba047407c8965009e0db2002c007001201ac0c6857f258a234c8b88097031a01ac017801f023a2592001c763000300040d8806b0006005c35580090036004c002873b00050016840835706b23d4c0478eee8007001400a800500060c6c00540038006002a002c36d000a06c4004801b00d600040118011111e0ee406980d10052063410080ae80231aac00281b10012006c0098001002241dc1a6835920663b8c0aa804d2752060430283b7272d004600081b100d6008c004801b002600643558005027e007406985210fee45ec0c693a90b3e181400882ab00ce025c898901500ba3dcc1a680d902fe3fb415b8054803b04fc3558009003614a437990811a7234ec396801d1ba209348988fac803b34ec69c86ab25d23bb40b381ad030500160d880090036004c000836d000a14a400b86ab0de63d4483b825306aa37449748eec802f0ee40688017003900a609f8d84804701fc39e813f005100760c681b100d60db401180d906da00242e7801b00ce0072011c0090362017404b400581a600040d88009003616148bd859f031a1fdc290836d0b9e01ac00282f9006a05940578008800b027c05080b3008e017c8988004803b00d4067401784020632008c3470002010406985850fee45ec01d8063073e4e5a002c145054d000e0168018800301ac000837f0e6a1cdc00181b106da01845974003800600041bf872b07722cc439c8005007e05bc0a24005813e00dc0a4400380020dfc1da87350e6e31d4001836d1a6631d41239363193d000e6998bd904a60db2000c7370e6a1ce4035801d000203b400b4001803a0044001806b0e6e1cd40d886ab000200cc021821b06d9000635581b10022000c03587370e6a0004002805b00b20d541a5800900a6006ca1a9036800b06c417c86a10012034c0c6857700a1000600e81b10022000c035872b0e6e1cd402586ab022e1cdc39a800500da00040678009031a036404b805d06d9001643e82590e561cd439c8535000a07c40af912f011a008c2b9404b822e002c17c8cf10b4a16fc00087a9031a019402b836d0096033a029cf4f1eaa0cc47a9401d8e6a01ac0018011003a49c439587390d5607c4897836d03620be4004818d0b9e006c01a8d3f0305010e004801b1ea60d54777401da4e231d40a78c4506aa1aaa008c06b0e6e1cd439c801d008600442938521297a005a021c5e9135634d4694856702fa2f6a008c7390e6a1cac1c4806b0e6e44c41b68053002206bc0c480410776010c309400380d61cdc39a80030362018480b8f53017e41e2001c06b0e6e1cd493881b100c2405c6e9800320f101b609d806180360022000c00100c2002c15b814a801b003444a406582e62252000c001018d0186000816a80bf000499c40198032225202ec1e31129016e02e889480b3021444a4057800205a2028c6211129013e13988948097103c44a4035a85e2252018c595112900be422889480574ee444a40259b962252010cac71129007e8fe8894803b0004851401b8d22225200bc56117b2349c0be8d32801f0edc068400980020542003c0e70319000e12a836c8003225400d836d006a000400e80fb0006029400b4003800e007c035801b06da00d40a18001003a00842f3804f01f605b4075804b001203242b7856d0ac233fc46e946b00050026027801b003a03ec0b68007003e01ac1b680350286000401081b10522138427480eb01c6012c26581a9078a03340458009001e00c429381c10f3e00ba00ec007003e00040d8801b06da00d40a1804f01d6179407280770cca00740128da51992163438d802a804b01ac012858d0e36047c1768cd5199a1cc4102401d800e007c1b68665003601dc000806b006a050c07587bd202636b40d4811f08b60072027c07b0035012e00f800a805f0ef40174049877a02d2018c03102f501161de82be80870ec40bd4041877a020201ed1dd02f500ee0da817a807346940bd4027838a05ea012c06b0071000600081870035000e00b801b003e001c03d858d112a0c340d8829101d613a4071800b030a000c1dc80770f7a087406485e70ad615840498ca7004e054c0db40178036007c003807b0b1a225418681b100d60a4407584e901c600e403b80e5017202b4060803b00061ef43e8856b004a005a001c06b0006405c3b6901a807701ac398872919ae335432a8115009100e66d68731030900be80980f1201a3c943318065249900961028ccc8013007c00382b30ec601ac14880eb01c6006c04e80cd112a01ec186808b0a4e064400487bd002f179c78040098322149c078901719ae1db42b9901b2766238c38f871b013205dc222805e800f)) (q (ReplayFast.packedGroup 2 0x400287bb0151001e0018009000a02a42b7848704b207b40f385a70b76001c35887a304ea0002004c0090ade00140548039001a11ec06c800b097a44f2006c009031a01ac00280a9115a22ac48f88d30a724b14069857f125603440d883b900820082005c00901b211ec2b7818d00d609640f385a7001a) (q (ReplayFast.packedGroup 1 0xc00280a90e3600f43dd892b1606085c14b81710b421aac377804902ce0222003c003000a02a42b68009000e1424005874f0001002e00280a90f52) (ReplayFast.packedGroup 0 0x4003818d00d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33327 : (runProg 6 (evenMask 217) (s33327,get4 s33327 0) p33327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h84 h87 h92 h96 h104 h112 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,Z7659,(R u1 Z3 1)⟩,⟨(R u16 Z795 16),(R Z4921 u84 84),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1529,Z6114,Z1529,Z1529⟩,⟨(R u113 Z2506 113),Z6945,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z165,Z3602,(R Z7851 u118 118),Z165⟩,⟨Z1097,(R Z5170 u78 78),Z1097,Z1097⟩,⟨(R u107 Z1815 107),Z6358,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2718 113),Z7151,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z321,Z3825,Z321,Z321⟩,⟨Z1207,(R (R Z5467 u32 32) u96 96),Z1207,Z1207⟩,⟨(R u104 Z2029 104),Z6592,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2979,Z7408,Z2979,Z2979⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4384 u32 32) u87 87) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1349 92),(R (R Z5759 u32 32) u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2251 43),Z6792,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3197,Z7517,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z7702,(R u65 Z30 65)⟩,⟨Z908,(R (R Z5020 u32 32) u96 96),Z908,Z908⟩,⟨(R (R Z1571 u78 78) u96 96),Z6166,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u49 Z2524 49),(R Z6967 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3668,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1113,(R (R (R Z5225 u32 32) u87 87) u96 96),Z1113,Z1113⟩,⟨(R u104 Z1869 104),Z6402,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2787,Z7206,Z2787,Z2787⟩⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R Z5544 u32 32) u87 87) u96 96),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6638 u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7430 u118 118),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4566 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1388 92),(R (R (R Z5782 u32 32) u96 96) u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2314 109),Z6820,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3241,Z7550,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3533,Z7775,(R u65 Z63 65)⟩,⟨(R Z988 u87 87),(R (R Z5086 u78 78) u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1619 u87 87) u96 96),Z6224,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨Z2575,Z7002,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3715,Z247,Z247⟩,⟨(R Z1143 u118 118),(R (R (R Z5317 u32 32) u84 84) u96 96),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u109 Z1918 109),Z6458,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2841,Z7236,Z2841,Z2841⟩⟩,⟨⟨(R u104 Z389 104),(R (R Z4010 u32 32) u96 96),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1304,(R (R Z5608 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2205,Z6702,Z2205,Z2205⟩,⟨(R u124 Z3099 124),(R Z7464 u118 118),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4733 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1468,Z5982,Z1468,Z1468⟩,⟨(R u45 Z2330 45),Z6854,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,Z7575,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,Z7811,(R u65 Z116 65)⟩,⟨Z1056,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1056,Z1056⟩,⟨Z1768,Z6322,Z1768,Z1768⟩,⟨Z2635,Z7073,Z2635,Z2635⟩⟩,⟨⟨Z277,Z3765,Z277,Z277⟩,⟨Z1160,(R (R (R (R Z5377 u32 32) u84 84) u96 96) u112 112),Z1160,Z1160⟩,⟨(R u104 Z1973 104),Z6506,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u49 Z2898 49),Z7277,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z469,(R Z4168 u78 78),Z469,Z469⟩,⟨Z1332,(R (R (R Z5667 u32 32) u96 96) u112 112),Z1332,Z1332⟩,⟨(R u107 Z2232 107),Z6739,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3153,Z7496,Z3153,Z3153⟩⟩,⟨⟨Z761,(R (R Z4803 u32 32) u96 96),Z761,Z761⟩,⟨Z1506,Z6044,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6905,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3375,(R Z7628 u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,Z7666,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4956 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1539,Z6124,Z1539,Z1539⟩,⟨(R u113 Z2510 113),Z6950,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z174,Z3620,Z174,Z174⟩,⟨Z1101,(R (R (R Z5183 u78 78) u112 112) u120 120),Z1101,Z1101⟩,⟨(R u107 Z1828 107),Z6370,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2726 113),Z7189,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z330,Z3829,Z330,Z330⟩,⟨Z1214,(R (R Z5472 u32 32) u96 96),Z1214,Z1214⟩,⟨Z2041,Z6598,Z2041,Z2041⟩,⟨(R u124 Z2986 124),Z7412,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4432 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,(R (R Z5766 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6797,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R Z3206 u118 118),Z7531,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R Z7708 u118 118),Z35⟩,⟨(R Z931 u84 84),(R (R Z5057 u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1585,Z6178,Z1585,Z1585⟩,⟨(R u49 Z2528 49),Z6973,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3677,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1121,Z5247,Z1121,Z1121⟩,⟨(R u104 Z1875 104),Z6416,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2797,Z7213,Z2797,Z2797⟩⟩,⟨⟨Z359,Z3880,Z359,Z359⟩,⟨Z1260,(R (R (R Z5549 u32 32) u87 87) u96 96),Z1260,Z1260⟩,⟨Z2155,Z6652,Z2155,Z2155⟩,⟨(R u124 Z3080 124),Z7436,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z593,(R (R (R Z4571 u32 32) u96 96) u112 112),Z593,Z593⟩,⟨(R u92 Z1392 92),(R Z5839 u120 120),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2318 109),Z6826,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3258,Z7559,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3542,Z7781,(R u65 Z67 65)⟩,⟨Z995,(R Z5094 u78 78),Z995,Z995⟩,⟨(R (R Z1623 u87 87) u96 96),Z6294,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2590 49),Z7008,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z261,Z3733,Z261,Z261⟩,⟨(R Z1147 u118 118),(R (R Z5339 u84 84) u87 87),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1939,Z6474,Z1939,Z1939⟩,⟨Z2847,(R Z7244 u118 118),Z2847,Z2847⟩⟩,⟨⟨(R u104 Z398 104),Z4076,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1312,(R (R (R Z5612 u32 32) u96 96) u112 112),Z1312,Z1312⟩,⟨(R u43 Z2213 43),Z6712,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3115 45),(R Z7479 u118 118),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4755 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1487,Z5998,Z1487,Z1487⟩,⟨(R u45 Z2334 45),Z6862,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,(R Z7584 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R Z7823 u118 118),(R u65 Z126 65)⟩,⟨Z1065,(R Z5142 u78 78),Z1065,Z1065⟩,⟨Z1774,(R Z6336 u118 118),Z1774,Z1774⟩,⟨(R Z2650 u60 60),Z7094,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z289,Z3793,Z289,Z289⟩,⟨Z1164,(R Z5384 u84 84),Z1164,Z1164⟩,⟨(R u104 Z1984 104),Z6526,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u113 Z2934 113),Z7286,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z477,(R Z4184 u78 78),Z477,Z477⟩,⟨(R u92 Z1336 92),(R (R Z5708 u32 32) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2236 107),Z6755,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3171,Z7501,Z3171,Z3171⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4839 u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1513,Z6066,Z1513,Z1513⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6913 u118 118),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3382,Z7635,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z7680,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5002 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1545 u32 32),Z6138,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u113 Z2515 113),Z6957,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3637,Z182,Z182⟩,⟨Z1105,(R (R Z5189 u78 78) u120 120),Z1105,Z1105⟩,⟨Z1847,Z6384,Z1847,Z1847⟩,⟨Z2748,Z7194,Z2748,Z2748⟩⟩,⟨⟨Z344,Z3847,Z344,Z344⟩,⟨(R Z1223 u32 32),(R Z5521 u87 87),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u104 Z2082 104),Z6610,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2991,(R Z7419 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4514 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1374,(R (R (R Z5770 u32 32) u96 96) u120 120),Z1374,Z1374⟩,⟨(R u45 Z2300 45),Z6803,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3210 u118 118),Z7536,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3515,Z7717,(R u1 Z39 1)⟩,⟨Z941,(R (R (R Z5074 u78 78) u84 84) u87 87),Z941,Z941⟩,⟨Z1589,Z6190,Z1589,Z1589⟩,⟨(R u49 Z2532 49),Z6979,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1126,(R (R Z5268 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u104 Z1880 104),Z6430,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2827,(R Z7223 u118 118),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z367 16),Z3884,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1275,(R (R Z5572 u87 87) u112 112),Z1275,Z1275⟩,⟨Z2178,Z6682,Z2178,Z2178⟩,⟨(R u124 Z3089 124),Z7443,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z606,(R (R Z4582 u32 32) u96 96),Z606,Z606⟩,⟨Z1412,Z5956,Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6834,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3264,Z7565,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,Z7790,(R u65 Z71 65)⟩,⟨Z1002,(R (R Z5107 u78 78) u87 87),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6302,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2604 113),Z7021,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,Z3756,Z267,Z267⟩,⟨Z1152,(R (R (R Z5353 u32 32) u84 84) u96 96),Z1152,Z1152⟩,⟨Z1962,Z6484,Z1962,Z1962⟩,⟨Z2855,Z7260,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4084 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,Z5626,Z1316,Z1316⟩,⟨(R u43 Z2223 43),Z6719,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3137 109),(R Z7484 u118 118),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4760 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1493,Z6012,Z1493,Z1493⟩,⟨(R u45 Z2338 45),(R Z6879 u118 118),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,(R Z7601 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,Z3578,(R Z7828 u118 118),Z139⟩,⟨Z1078,(R (R (R Z5150 u32 32) u78 78) u96 96),Z1078,Z1078⟩,⟨Z1778,Z6344,Z1778,Z1778⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7114 u118 118),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z296,Z3800,Z296,Z296⟩,⟨Z1168,(R Z5402 u84 84),Z1168,Z1168⟩,⟨(R Z2017 u40 40),Z6572,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2952,Z7291,Z2952,Z2952⟩⟩,⟨⟨Z483,(R Z4262 u84 84),Z483,Z483⟩,⟨Z1341,(R (R (R Z5712 u32 32) u96 96) u112 112),Z1341,Z1341⟩,⟨(R u107 Z2240 107),Z6781,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3180,Z7507,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4861 u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1517,Z6082,Z1517,Z1517⟩,⟨(R u49 Z2492 49),Z6934,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3412,Z7641,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,Z7686,(R u65 Z26 65)⟩,⟨Z897,(R (R Z5015 u32 32) u96 96),Z897,Z897⟩,⟨Z1563,(R Z6154 u118 118),Z1563,Z1563⟩,⟨(R u113 Z2520 113),Z6962,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3653,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1109,(R (R Z5203 u84 84) u112 112),Z1109,Z1109⟩,⟨(R Z1862 u40 40),Z6392,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2756,Z7200,Z2756,Z2756⟩⟩,⟨⟨(R Z350 u87 87),Z3866,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z5540 u87 87),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R (R (R u104 Z2099 104) u112 112) u120 120),Z6622,(R (R (R u104 Z2099 104) u112 112) u120 120),(R (R (R u104 Z2099 104) u112 112) u120 120)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7425,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4558 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1383 u28 28),(R (R Z5777 u32 32) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2310 45),Z6809,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3235,Z7541,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,Z7732,(R u1 Z43 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z5080 u78 78) u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1610,Z6206,Z1610,Z1610⟩,⟨(R u113 Z2556 113),Z6987,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,(R (R (R Z5272 u32 32) u96 96) u112 112),Z1133,Z1133⟩,⟨Z1887,Z6440,Z1887,Z1887⟩,⟨(R (R Z2836 u87 87) u120 120),Z7231,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z382,(R Z3979 u78 78),Z382,Z382⟩,⟨Z1281,(R (R Z5582 u87 87) u120 120),Z1281,Z1281⟩,⟨Z2201,(R Z6694 u118 118),Z2201,Z2201⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7458,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z618,Z4600,Z618,Z618⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5972,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2326 109),Z6849,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3278,Z7570,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,Z7795,(R u1 Z91 1)⟩,⟨(R Z1014 u28 28),(R (R Z5113 u78 78) u87 87),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1742,Z6314,Z1742,Z1742⟩,⟨(R u113 Z2614 113),(R Z7033 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z271,Z3761,Z271,Z271⟩,⟨Z1156,(R (R (R Z5373 u32 32) u84 84) u96 96),Z1156,Z1156⟩,⟨(R Z1967 u40 40),Z6497,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R Z2864 u40 40),Z7267,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1326,(R (R Z5663 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u107 Z2227 107),Z6730,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),Z7489,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z696,(R Z4768 u84 84),Z696,Z696⟩,⟨Z1497,Z6026,Z1497,Z1497⟩,⟨(R u109 Z2363 109),Z6889,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3357,Z7611,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z161,Z3593,(R Z7845 u118 118),Z161⟩,⟨Z1093,(R (R (R Z5155 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨Z1782,Z6348,Z1782,Z1782⟩,⟨(R u49 Z2688 49),Z7140,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨Z1201,(R (R Z5444 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2022,Z6584,Z2022,Z2022⟩,⟨Z2971,Z7402,Z2971,Z2971⟩⟩,⟨⟨Z489,(R (R Z4332 u32 32) u96 96),Z489,Z489⟩,⟨(R u92 Z1345 92),Z5741,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2244 43),Z6788,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3185,Z7511,Z3185,Z3185⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4866 u32 32) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1525,Z6098,Z1525,Z1525⟩,⟨(R u49 Z2497 49),Z6939,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3432,Z7655,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3451,Z7662,(R u1 Z8 1)⟩,⟨(R (R u16 Z798 16) u32 32),(R (R Z4927 u32 32) u96 96),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨Z1536,Z6116,Z1536,Z1536⟩,⟨(R u113 Z2507 113),Z6946,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z166,Z3603,Z7852,Z166⟩,⟨Z1098,(R (R Z5174 u78 78) u120 120),Z1098,Z1098⟩,⟨(R u107 Z1818 107),Z6360,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2719 113),(R Z7163 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z322,Z3826,Z322,Z322⟩,⟨Z1208,(R (R (R Z5468 u32 32) u96 96) u112 112),Z1208,Z1208⟩,⟨(R u104 Z2032 104),Z6594,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u124 Z2983 124),Z7409,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4408 u87 87) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1350,(R (R Z5762 u32 32) u96 96),Z1350,Z1350⟩,⟨(R u107 Z2270 107),Z6793,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3200,(R Z7518 u118 118),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7703,(R u65 Z31 65)⟩,⟨Z926,Z5023,Z926,Z926⟩,⟨Z1572,Z6168,Z1572,Z1572⟩,⟨(R u49 Z2525 49),Z6969,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3671,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1114,(R Z5229 u87 87),Z1114,Z1114⟩,⟨(R u104 Z1870 104),Z6404,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2794,Z7207,Z2794,Z2794⟩⟩,⟨⟨(R u16 Z355 16),Z3876,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z5545 u32 32) u87 87) u96 96),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6642,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3042 107),Z7432,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z565,(R (R Z4568 u32 32) u96 96),Z565,Z565⟩,⟨(R u92 Z1389 92),(R (R (R Z5784 u32 32) u96 96) u120 120),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2315 109),Z6821,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3246,Z7551,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,Z7777,(R u65 Z64 65)⟩,⟨Z990,(R (R Z5088 u78 78) u87 87),Z990,Z990⟩,⟨(R (R Z1620 u87 87) u96 96),Z6226,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2576 49),Z7004,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z255,Z3716,Z255,Z255⟩,⟨(R Z1144 u118 118),(R (R (R (R Z5330 u32 32) u84 84) u87 87) u96 96),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u109 Z1924 109),Z6460,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2842,Z7237,Z2842,Z2842⟩⟩,⟨⟨Z391,(R (R Z4011 u32 32) u96 96),Z391,Z391⟩,⟨Z1305,(R (R Z5609 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2206,Z6706,Z2206,Z2206⟩,⟨Z3105,Z7466,Z3105,Z3105⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4741 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1471,Z5984,Z1471,Z1471⟩,⟨(R u45 Z2331 45),Z6855,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3321,Z7576,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R Z7813 u118 118),(R u65 Z117 65)⟩,⟨Z1057,(R (R Z5133 u78 78) u112 112),Z1057,Z1057⟩,⟨Z1770,Z6330,Z1770,Z1770⟩,⟨Z2641,Z7077,Z2641,Z2641⟩⟩,⟨⟨Z283,Z3769,Z283,Z283⟩,⟨Z1161,(R (R (R (R Z5378 u32 32) u84 84) u96 96) u120 120),Z1161,Z1161⟩,⟨Z1976,Z6514,Z1976,Z1976⟩,⟨(R u49 Z2902 49),(R Z7283 u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z471,(R (R Z4172 u78 78) u112 112),Z471,Z471⟩,⟨(R Z1333 u28 28),(R (R (R Z5668 u32 32) u96 96) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2233 107),Z6743,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3158,(R Z7497 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z764,(R (R (R Z4816 u32 32) u87 87) u96 96),Z764,Z764⟩,⟨Z1507,Z6046,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6908,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3376,(R Z7629 u118 118),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R Z7669 u118 118),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4969 u32 32) u87 87) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1540 u32 32),Z6126,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u113 Z2511 113),Z6951,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z176,Z3632,Z176,Z176⟩,⟨Z1102,(R (R Z5185 u78 78) u112 112),Z1102,Z1102⟩,⟨(R u107 Z1830 107),Z6372,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2731 u118 118),Z7190,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z331,Z3830,Z331,Z331⟩,⟨Z1217,Z5473,Z1217,Z1217⟩,⟨Z2048,Z6599,Z2048,Z2048⟩,⟨(R u124 Z2987 124),Z7414,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4473 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1358,(R (R Z5767 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u107 Z2277 107),Z6798,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3207,Z7532,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3508,Z7710,(R u1 Z36 1)⟩,⟨(R Z932 u84 84),(R (R Z5059 u78 78) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1586,Z6180,Z1586,Z1586⟩,⟨(R u49 Z2529 49),Z6975,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3680,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1122,(R (R Z5248 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u104 Z1876 104),Z6418,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2807,Z7214,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z361 16),Z3881,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1261,(R (R (R Z5550 u32 32) u87 87) u96 96),Z1261,Z1261⟩,⟨Z2169,(R Z6674 u118 118),Z2169,Z2169⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7439,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u92 Z594 92),(R (R (R Z4572 u32 32) u96 96) u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1394 92),Z5842,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2319 109),Z6827,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3260,Z7560,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,(R Z7787 u118 118),(R u65 Z68 65)⟩,⟨Z996,(R Z5096 u78 78),Z996,Z996⟩,⟨(R Z1624 u87 87),Z6296,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2591 49),(R Z7012 u118 118),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z262,Z3735,Z262,Z262⟩,⟨Z1149,(R (R (R Z5342 u32 32) u84 84) u96 96),Z1149,Z1149⟩,⟨Z1943,Z6476,Z1943,Z1943⟩,⟨Z2849,Z7246,Z2849,Z2849⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4081 u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1313,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1313,Z1313⟩,⟨(R u43 Z2214 43),Z6713,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3121 45),Z7480,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4756 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1488,Z6000,Z1488,Z1488⟩,⟨(R u45 Z2335 45),Z6875,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3326,Z7587,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,Z7824,(R u65 Z127 65)⟩,⟨Z1067,(R (R Z5143 u78 78) u112 112),Z1067,Z1067⟩,⟨Z1775,Z6338,Z1775,Z1775⟩,⟨Z2651,Z7095,Z2651,Z2651⟩⟩,⟨⟨Z292,Z3794,Z292,Z292⟩,⟨Z1165,(R Z5391 u84 84),Z1165,Z1165⟩,⟨(R Z1994 u118 118),Z6530,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u113 Z2937 113),(R Z7287 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z478,(R (R Z4214 u32 32) u96 96),Z478,Z478⟩,⟨(R u92 Z1337 92),(R (R Z5709 u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2237 107),Z6759,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3173,Z7503,Z3173,Z3173⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4849 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1514,Z6070,Z1514,Z1514⟩,⟨(R Z2456 u40 40),Z6916,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3385,Z7638,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,Z7681,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5012 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1550,Z6140,Z1550,Z1550⟩,⟨(R u113 Z2516 113),Z6958,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,Z3639,Z185,Z185⟩,⟨Z1106,(R Z5196 u84 84),Z1106,Z1106⟩,⟨Z1853,(R Z6386 u118 118),Z1853,Z1853⟩,⟨Z2749,Z7195,Z2749,Z2749⟩⟩,⟨⟨(R Z347 u87 87),Z3848,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1224,(R (R (R Z5522 u32 32) u87 87) u96 96),Z1224,Z1224⟩,⟨(R u104 Z2088 104),Z6612,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2997,Z7421,Z2997,Z2997⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4516 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1377,(R (R Z5773 u32 32) u96 96),Z1377,Z1377⟩,⟨(R u45 Z2301 45),Z6804,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,Z7537,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R Z7723 u118 118),(R u1 Z40 1)⟩,⟨Z957,(R (R Z5076 u78 78) u84 84),Z957,Z957⟩,⟨Z1590,Z6198,Z1590,Z1590⟩,⟨(R u113 Z2550 113),Z6980,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,(R (R Z5269 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u104 Z1881 104),(R Z6434 u118 118),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2830,Z7226,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z370 16),Z3885,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1276,(R (R Z5573 u87 87) u120 120),Z1276,Z1276⟩,⟨Z2196,Z6686,Z2196,Z2196⟩,⟨(R u124 Z3090 124),Z7453,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4584 u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1442 92),Z5958,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2323 109),Z6837,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3266,Z7566,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z87,Z3550,(R Z7791 u118 118),Z87⟩,⟨Z1005,(R (R Z5109 u78 78) u87 87),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6304,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7027 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z268,Z3758,Z268,Z268⟩,⟨Z1153,(R (R Z5358 u84 84) u112 112),Z1153,Z1153⟩,⟨(R Z1964 u40 40),Z6486,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2858,(R Z7261 u118 118),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4135 u78 78) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,Z5641,Z1317,Z1317⟩,⟨(R u43 Z2224 43),Z6722,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3139 109),(R Z7485 u118 118),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4763 u78 78) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1494,(R Z6014 u118 118),Z1494,Z1494⟩,⟨(R u45 Z2339 45),(R Z6880 u118 118),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3339,Z7602,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3579,(R Z7829 u118 118),Z141⟩,⟨(R Z1089 u87 87),(R (R (R Z5151 u32 32) u78 78) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1779,Z6345,Z1779,Z1779⟩,⟨Z2681,Z7117,Z2681,Z2681⟩⟩,⟨⟨(R Z297 u78 78),Z3810,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1170,(R (R Z5414 u84 84) u120 120),Z1170,Z1170⟩,⟨(R Z2018 u40 40),Z6574,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2965,Z7292,Z2965,Z2965⟩⟩,⟨⟨Z484,(R (R (R Z4274 u32 32) u84 84) u96 96),Z484,Z484⟩,⟨Z1342,(R (R (R Z5713 u32 32) u96 96) u120 120),Z1342,Z1342⟩,⟨(R u107 Z2241 107),Z6782,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3181,(R Z7508 u118 118),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4862 u32 32) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1518,(R Z6086 u118 118),Z1518,Z1518⟩,⟨(R u49 Z2493 49),Z6935,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3415,Z7642,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,Z7687,(R u65 Z27 65)⟩,⟨Z898,(R (R (R Z5016 u32 32) u96 96) u112 112),Z898,Z898⟩,⟨(R (R Z1566 u78 78) u96 96),Z6158,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2521 113),Z6963,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3654,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1110,(R (R Z5212 u32 32) u96 96),Z1110,Z1110⟩,⟨(R Z1863 u40 40),Z6394,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2757,Z7201,Z2757,Z2757⟩⟩,⟨⟨(R Z351 u87 87),Z3868,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R Z5541 u87 87),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R (R (R u104 Z2100 104) u112 112) u120 120),Z6624,(R (R (R u104 Z2100 104) u112 112) u120 120),(R (R (R u104 Z2100 104) u112 112) u120 120)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7426,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4560 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1384 u28 28),(R (R Z5778 u32 32) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2311 45),Z6810,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3236,(R Z7542 u118 118),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z7769,(R u1 Z44 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5082 u78 78) u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1611,Z6214,Z1611,Z1611⟩,⟨(R u113 Z2557 113),(R Z6988 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3710,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1135,(R (R (R Z5273 u32 32) u96 96) u120 120),Z1135,Z1135⟩,⟨Z1890,Z6442,Z1890,Z1890⟩,⟨(R (R Z2837 u87 87) u120 120),Z7233,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u104 Z383 104),(R Z3980 u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1286,(R Z5586 u87 87),Z1286,Z1286⟩,⟨Z2202,(R Z6696 u118 118),Z2202,Z2202⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7459,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u45 Z622 45),Z4616,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z5974,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u109 Z2327 109),Z6851,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3291 124),Z7571,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3557,Z7796,(R u1 Z100 1)⟩,⟨(R Z1015 u28 28),(R (R Z5114 u78 78) u87 87),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1754,Z6316,Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z7035,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z272,Z3762,Z272,Z272⟩,⟨Z1157,(R (R (R Z5374 u32 32) u84 84) u96 96),Z1157,Z1157⟩,⟨Z1968,Z6498,Z1968,Z1968⟩,⟨(R Z2865 u40 40),Z7270,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z455,(R (R (R Z4151 u32 32) u78 78) u96 96),Z455,Z455⟩,⟨Z1327,(R (R Z5664 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u107 Z2228 107),Z6733,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3147 109),Z7490,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z724,(R (R Z4774 u32 32) u96 96),Z724,Z724⟩,⟨Z1498,Z6028,Z1498,Z1498⟩,⟨(R (R Z2381 u78 78) u112 112),Z6900,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3359,(R Z7614 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z162,Z3595,Z7848,Z162⟩,⟨(R Z1094 u87 87),(R (R (R Z5156 u32 32) u78 78) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1784,Z6350,Z1784,Z1784⟩,⟨(R u49 Z2693 49),(R Z7141 u118 118),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z310,Z3817,Z310,Z310⟩,⟨Z1202,(R (R Z5454 u32 32) u96 96),Z1202,Z1202⟩,⟨(R u104 Z2025 104),(R Z6586 u118 118),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R u124 Z2973 124),Z7403,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z500,(R Z4376 u87 87),Z500,Z500⟩,⟨(R u92 Z1346 92),(R (R Z5755 u32 32) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2246 43),(R Z6789 u118 118),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3188,Z7513,Z3188,Z3188⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4867 u32 32) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1526,Z6100,Z1526,Z1526⟩,⟨(R u49 Z2499 49),Z6941,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3433,(R Z7656 u118 118),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R Z7663 u118 118),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4942 u32 32) u84 84) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1537,Z6118,Z1537,Z1537⟩,⟨(R u113 Z2508 113),Z6947,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z167,Z3604,Z167,Z167⟩,⟨Z1099,(R Z5177 u78 78),Z1099,Z1099⟩,⟨(R u107 Z1819 107),Z6366,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2720 113),Z7166,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z323,Z3827,Z323,Z323⟩,⟨Z1211,(R (R (R Z5469 u32 32) u96 96) u120 120),Z1211,Z1211⟩,⟨Z2035,Z6596,Z2035,Z2035⟩,⟨(R u124 Z2984 124),Z7410,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4415 u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1351,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1351,Z1351⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6794,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3203,Z7520,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z7704,(R u65 Z32 65)⟩,⟨Z927,(R Z5024 u112 112),Z927,Z927⟩,⟨Z1583,Z6174,Z1583,Z1583⟩,⟨(R u49 Z2526 49),Z6970,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3672,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1115,(R Z5234 u87 87),Z1115,Z1115⟩,⟨Z1873,Z6406,Z1873,Z1873⟩,⟨Z2795,Z7210,Z2795,Z2795⟩⟩,⟨⟨Z356,Z3877,Z356,Z356⟩,⟨Z1254,(R (R (R (R Z5546 u32 32) u87 87) u96 96) u112 112),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6646,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3044 107),Z7433,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4569 u32 32) u96 96) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1390 92),(R (R (R Z5785 u32 32) u96 96) u120 120),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2316 109),Z6824,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3252,(R Z7557 u118 118),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3539,(R Z7778 u118 118),(R u65 Z65 65)⟩,⟨Z992,(R Z5089 u78 78),Z992,Z992⟩,⟨(R Z1621 u96 96),Z6230,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2579 49),(R Z7005 u118 118),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z3719,Z256,Z256⟩,⟨(R Z1145 u118 118),(R (R Z5333 u84 84) u87 87),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u109 Z1925 109),Z6464,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2844,Z7239,Z2844,Z2844⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4012 u32 32) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1306,(R (R Z5610 u32 32) u96 96),Z1306,Z1306⟩,⟨(R u43 Z2210 43),Z6708,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3108 45),Z7467,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4747 u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,Z5986,Z1477,Z1477⟩,⟨(R u45 Z2332 45),Z6858,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3322,Z7577,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,(R Z7814 u118 118),(R u65 Z118 65)⟩,⟨Z1063,(R (R (R Z5138 u32 32) u78 78) u96 96),Z1063,Z1063⟩,⟨Z1771,Z6332,Z1771,Z1771⟩,⟨Z2647,Z7086,Z2647,Z2647⟩⟩,⟨⟨Z285,Z3773,Z285,Z285⟩,⟨Z1162,(R (R (R Z5380 u32 32) u84 84) u96 96),Z1162,Z1162⟩,⟨(R u104 Z1980 104),(R Z6518 u118 118),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u113 Z2924 113),Z7284,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z472,(R (R Z4176 u78 78) u120 120),Z472,Z472⟩,⟨(R u92 Z1334 92),(R (R Z5670 u32 32) u96 96),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2234 107),Z6747,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3163,Z7499,Z3163,Z3163⟩⟩,⟨⟨Z767,(R (R Z4828 u32 32) u96 96),Z767,Z767⟩,⟨Z1509,Z6050,Z1509,Z1509⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6910,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3378,Z7632,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7672,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4981 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1541 u32 32),Z6134,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u113 Z2512 113),Z6954,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,Z3633,Z178,Z178⟩,⟨Z1103,(R (R Z5186 u78 78) u112 112),Z1103,Z1103⟩,⟨Z1833,Z6374,Z1833,Z1833⟩,⟨Z2736,Z7191,Z2736,Z2736⟩⟩,⟨⟨Z335,Z3831,Z335,Z335⟩,⟨Z1220,Z5482,Z1220,Z1220⟩,⟨(R u104 Z2076 104),Z6600,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u124 Z2988 124),Z7415,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4474 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1360,(R (R Z5768 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6801,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R Z3208 u118 118),Z7534,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3512,Z7711,(R u1 Z37 1)⟩,⟨(R Z933 u84 84),(R (R (R Z5063 u32 32) u78 78) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1587,Z6182,Z1587,Z1587⟩,⟨(R u49 Z2530 49),Z6977,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3682,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1123,(R (R Z5258 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1877,Z6420,Z1877,Z1877⟩,⟨Z2809,Z7215,Z2809,Z2809⟩⟩,⟨⟨(R u16 Z364 16),Z3882,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1266,(R Z5566 u87 87),Z1266,Z1266⟩,⟨Z2175,(R Z6676 u118 118),Z2175,Z2175⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7440 u118 118),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u92 Z599 92),(R (R (R Z4574 u32 32) u96 96) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1395 92),(R Z5859 u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2320 109),Z6828,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3262,(R Z7562 u118 118),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,Z7788,(R u65 Z69 65)⟩,⟨Z999,(R (R Z5104 u78 78) u87 87),Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6298,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2602 113),Z7015,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z263,Z3737,Z263,Z263⟩,⟨Z1150,(R Z5343 u84 84),Z1150,Z1150⟩,⟨Z1949,(R Z6478 u118 118),Z1949,Z1949⟩,⟨Z2851,Z7247,Z2851,Z2851⟩⟩,⟨⟨Z406,(R (R Z4082 u32 32) u96 96),Z406,Z406⟩,⟨Z1314,(R (R Z5615 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u43 Z2216 43),Z6717,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3125 45),Z7481,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u16 Z674 16),(R Z4757 u78 78),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1489,Z6002,Z1489,Z1489⟩,⟨(R u45 Z2336 45),Z6876,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3327,Z7597,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,Z7826,(R u65 Z128 65)⟩,⟨Z1076,(R (R (R Z5148 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨Z1776,Z6340,Z1776,Z1776⟩,⟨(R u124 Z2662 124),Z7098,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3795,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1166,(R (R Z5393 u84 84) u120 120),Z1166,Z1166⟩,⟨Z1996,Z6532,Z1996,Z1996⟩,⟨Z2942,(R Z7288 u118 118),Z2942,Z2942⟩⟩,⟨⟨Z480,(R (R Z4216 u32 32) u96 96),Z480,Z480⟩,⟨Z1338,(R (R Z5710 u32 32) u96 96),Z1338,Z1338⟩,⟨(R u107 Z2238 107),Z6763,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3176,Z7504,Z3176,Z3176⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4859 u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1515,Z6072,Z1515,Z1515⟩,⟨(R u49 Z2490 49),Z6932,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3388,(R Z7639 u118 118),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z7683 u118 118),(R u65 Z24 65)⟩,⟨Z883,(R (R Z5013 u32 32) u96 96),Z883,Z883⟩,⟨Z1552,Z6142,Z1552,Z1552⟩,⟨(R u113 Z2517 113),Z6959,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3641,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1107,(R Z5197 u84 84),Z1107,Z1107⟩,⟨(R Z1858 u40 40),(R Z6388 u118 118),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2750,Z7197,Z2750,Z2750⟩⟩,⟨⟨Z348,Z3854,Z348,Z348⟩,⟨(R Z1225 u32 32),(R Z5531 u87 87),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R (R (R u104 Z2096 104) u112 112) u120 120),(R Z6616 u118 118),(R (R (R u104 Z2096 104) u112 112) u120 120),(R (R (R u104 Z2096 104) u112 112) u120 120)⟩,⟨(R u43 Z3016 43),Z7422,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4554 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1381 u28 28),(R (R (R Z5774 u32 32) u96 96) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2306 45),Z6805,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3232,Z7538,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R Z7728 u118 118),(R u1 Z41 1)⟩,⟨Z959,(R (R Z5077 u78 78) u84 84),Z959,Z959⟩,⟨Z1591,Z6202,Z1591,Z1591⟩,⟨(R u113 Z2551 113),Z6981,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,(R (R Z5270 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u104 Z1882 104),(R Z6436 u118 118),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R Z2834 u120 120),Z7227,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z376 u40 40),Z3886,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1278,(R Z5576 u87 87),Z1278,Z1278⟩,⟨Z2198,Z6688,Z2198,Z2198⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7456,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4586 u32 32) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5962,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2324 109),Z6838,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3267,Z7567,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z88,Z3551,(R Z7792 u118 118),Z88⟩,⟨Z1008,(R (R (R Z5110 u78 78) u87 87) u112 112),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6306,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2612 113),Z7030,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z269,Z3759,Z269,Z269⟩,⟨Z1154,(R (R (R Z5363 u32 32) u84 84) u96 96),Z1154,Z1154⟩,⟨(R Z1965 u40 40),Z6490,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2861 u40 40),Z7263,(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4148 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1324,(R (R Z5653 u32 32) u96 96),Z1324,Z1324⟩,⟨(R u43 Z2225 43),Z6726,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3141 109),Z7487,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z4764 u78 78) u120 120),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1495,Z6018,Z1495,Z1495⟩,⟨(R u109 Z2360 109),Z6882,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,Z7604,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z149,Z3589,Z7832,Z149⟩,⟨(R Z1090 u87 87),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1780,Z6346,Z1780,Z1780⟩,⟨(R u49 Z2682 49),Z7119,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3811,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1173,(R (R (R Z5421 u32 32) u87 87) u96 96),Z1173,Z1173⟩,⟨(R Z2020 u40 40),Z6581,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2968 u60 60),Z7399,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z485,(R (R (R Z4276 u32 32) u84 84) u96 96),Z485,Z485⟩,⟨Z1343,(R (R Z5715 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2242,Z6784,Z2242,Z2242⟩,⟨Z3182,Z7509,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R Z4863 u32 32) u96 96) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1519,Z6092,Z1519,Z1519⟩,⟨(R u49 Z2495 49),Z6937,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3417,Z7652,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,Z7697,(R u65 Z28 65)⟩,⟨Z904,(R (R (R Z5017 u32 32) u96 96) u120 120),Z904,Z904⟩,⟨(R (R Z1568 u78 78) u96 96),Z6160,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨Z2522,Z6964,Z2522,Z2522⟩⟩,⟨⟨(R Z193 u84 84),Z3658,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1111,(R Z5223 u87 87),Z1111,Z1111⟩,⟨(R u104 Z1864 104),Z6396,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2759,Z7203,Z2759,Z2759⟩⟩,⟨⟨(R Z352 u87 87),Z3873,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z5542 u32 32) u87 87) u96 96),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R (R (R u104 Z2101 104) u112 112) u120 120),Z6628,(R (R (R u104 Z2101 104) u112 112) u120 120),(R (R (R u104 Z2101 104) u112 112) u120 120)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7427,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4562 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1385 u28 28),(R (R (R (R Z5779 u32 32) u96 96) u112 112) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2312 45),Z6813,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z7545,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,Z7771,(R u1 Z45 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5083 u78 78) u84 84) u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1614,(R Z6218 u118 118),Z1614,Z1614⟩,⟨(R u113 Z2558 113),Z6991,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3712,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1138,(R (R Z5275 u32 32) u96 96),Z1138,Z1138⟩,⟨(R u45 Z1892 45),Z6446,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7234 u118 118),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z385,Z3984,Z385,Z385⟩,⟨Z1301,(R (R Z5588 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2203,(R Z6698 u118 118),Z2203,Z2203⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7460,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4676 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1466,Z5976,Z1466,Z1466⟩,⟨(R u109 Z2328 109),(R Z6852 u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7573,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,(R Z7808 u118 118),(R u1 Z104 1)⟩,⟨Z1042,(R (R (R Z5117 u32 32) u78 78) u96 96),Z1042,Z1042⟩,⟨Z1755,Z6318,Z1755,Z1755⟩,⟨(R u113 Z2617 113),Z7036,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z273,Z3763,Z273,Z273⟩,⟨Z1158,(R (R (R Z5375 u32 32) u84 84) u96 96),Z1158,Z1158⟩,⟨(R Z1969 u40 40),Z6499,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R Z2866 u40 40),Z7271,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨Z459,(R (R (R Z4152 u32 32) u78 78) u96 96),Z459,Z459⟩,⟨(R Z1328 u28 28),(R (R Z5665 u32 32) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u107 Z2229 107),Z6734,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3150 109),Z7492,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R Z4789 u32 32) u84 84) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1500,Z6034,Z1500,Z1500⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6902,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3372,(R Z7623 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z163,Z3598,(R Z7849 u118 118),Z163⟩,⟨Z1095,(R Z5157 u78 78),Z1095,Z1095⟩,⟨(R u43 Z1789 43),Z6354,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),Z7142,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z319,Z3818,Z319,Z319⟩,⟨Z1204,(R (R Z5464 u32 32) u96 96),Z1204,Z1204⟩,⟨(R u104 Z2026 104),(R Z6588 u118 118),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨(R u124 Z2975 124),Z7406,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z501,(R (R (R Z4382 u32 32) u87 87) u96 96),Z501,Z501⟩,⟨(R u92 Z1347 92),(R (R (R Z5756 u32 32) u96 96) u112 112),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2247 43),Z6790,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3191,Z7514,Z3191,Z3191⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4905 u78 78) u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1527,Z6102,Z1527,Z1527⟩,⟨(R u49 Z2500 49),(R Z6942 u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3436,Z7657,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3454,Z7665,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4947 u84 84) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1538,Z6120,Z1538,Z1538⟩,⟨(R u113 Z2509 113),Z6948,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z1100,(R Z5181 u78 78),Z1100,Z1100⟩,⟨(R u107 Z1827 107),Z6368,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2725 113),Z7188,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z328,Z3828,Z328,Z328⟩,⟨Z1213,(R (R Z5471 u32 32) u96 96),Z1213,Z1213⟩,⟨Z2038,Z6597,Z2038,Z2038⟩,⟨(R u124 Z2985 124),Z7411,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z509,(R (R Z4430 u32 32) u96 96),Z509,Z509⟩,⟨Z1352,(R (R (R Z5764 u32 32) u96 96) u120 120),Z1352,Z1352⟩,⟨(R u107 Z2272 107),Z6795,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3205 u118 118),Z7521,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z7707,(R u65 Z34 65)⟩,⟨(R Z930 u84 84),Z5030,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1584,Z6176,Z1584,Z1584⟩,⟨(R u49 Z2527 49),Z6971,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3675,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1119,(R (R Z5237 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u104 Z1874 104),Z6414,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2796,(R Z7211 u118 118),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z358 16),Z3878,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1255,(R (R (R (R Z5547 u32 32) u87 87) u96 96) u120 120),Z1255,Z1255⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6650,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3045 107),Z7435,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R Z4570 u32 32) u96 96) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1391 92),(R (R Z5788 u32 32) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2317 109),(R Z6825 u118 118),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3255,Z7558,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,Z7780,(R u65 Z66 65)⟩,⟨Z993,(R (R (R Z5092 u32 32) u78 78) u96 96),Z993,Z993⟩,⟨(R (R Z1622 u87 87) u96 96),Z6232,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u49 Z2588 49),Z7007,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z257,Z3722,Z257,Z257⟩,⟨(R Z1146 u118 118),(R (R (R Z5336 u84 84) u87 87) u120 120),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u109 Z1931 109),Z6466,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2845,Z7240,Z2845,Z2845⟩⟩,⟨⟨(R u104 Z395 104),(R Z4068 u87 87),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1307,(R (R Z5611 u32 32) u96 96),Z1307,Z1307⟩,⟨(R u43 Z2212 43),Z6710,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3113 45),(R Z7470 u118 118),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4753 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1484,Z5994,Z1484,Z1484⟩,⟨(R u45 Z2333 45),(R Z6859 u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3323,Z7579,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,Z7817,(R u65 Z125 65)⟩,⟨Z1064,(R Z5140 u78 78),Z1064,Z1064⟩,⟨Z1772,(R Z6334 u118 118),Z1772,Z1772⟩,⟨(R Z2649 u60 60),Z7090,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z286,Z3774,Z286,Z286⟩,⟨Z1163,(R (R (R Z5381 u32 32) u84 84) u96 96),Z1163,Z1163⟩,⟨(R u104 Z1982 104),(R Z6520 u118 118),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u113 Z2928 113),Z7285,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z475,(R Z4183 u78 78),Z475,Z475⟩,⟨(R u92 Z1335 92),(R (R Z5671 u32 32) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2235 107),Z6750,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3169,Z7500,Z3169,Z3169⟩⟩,⟨⟨(R Z772 u80 80),(R Z4834 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1510,Z6058,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6912,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3380,Z7634,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z7678 u118 118),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4992 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1544,Z6136,Z1544,Z1544⟩,⟨(R u113 Z2513 113),(R Z6955 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z180,Z3635,Z180,Z180⟩,⟨Z1104,(R (R Z5188 u78 78) u120 120),Z1104,Z1104⟩,⟨Z1837,Z6382,Z1837,Z1837⟩,⟨Z2745,Z7193,Z2745,Z2745⟩⟩,⟨⟨Z341,Z3845,Z341,Z341⟩,⟨(R Z1222 u32 32),(R (R (R Z5511 u32 32) u87 87) u96 96),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u104 Z2079 104),Z6604,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2989,Z7416,Z2989,Z2989⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4476 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1371,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1371,Z1371⟩,⟨(R u45 Z2299 45),(R Z6802 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3209 u118 118),(R Z7535 u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3514,(R Z7714 u118 118),(R u1 Z38 1)⟩,⟨Z934,(R (R Z5068 u78 78) u112 112),Z934,Z934⟩,⟨Z1588,Z6186,Z1588,Z1588⟩,⟨(R u49 Z2531 49),(R Z6978 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,Z5267,Z1124,Z1124⟩,⟨Z1879,Z6422,Z1879,Z1879⟩,⟨Z2810,Z7218,Z2810,Z2810⟩⟩,⟨⟨Z365,Z3883,Z365,Z365⟩,⟨Z1267,(R Z5570 u87 87),Z1267,Z1267⟩,⟨Z2177,Z6678,Z2177,Z2177⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7442,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u92 Z605 92),(R (R (R Z4576 u32 32) u96 96) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1397,Z5954,Z1397,Z1397⟩,⟨(R u109 Z2321 109),Z6830,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,(R Z7563 u118 118),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,Z7789,(R u65 Z70 65)⟩,⟨Z1001,(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6300,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7018 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z264,Z3739,Z264,Z264⟩,⟨Z1151,(R (R Z5347 u84 84) u112 112),Z1151,Z1151⟩,⟨Z1953,(R Z6480 u118 118),Z1953,Z1953⟩,⟨Z2853,Z7258,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4083 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1315,(R (R Z5616 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u43 Z2222 43),Z6718,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3134 109),Z7482,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1490,Z6010,Z1490,Z1490⟩,⟨(R u45 Z2337 45),Z6877,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3328,Z7600,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3577,(R Z7827 u118 118),(R u65 Z130 65)⟩,⟨Z1077,(R (R (R Z5149 u32 32) u78 78) u96 96),Z1077,Z1077⟩,⟨Z1777,Z6342,Z1777,Z1777⟩,⟨(R u124 Z2668 124),Z7109,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z295 u78 78),Z3799,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1167,(R (R Z5399 u84 84) u120 120),Z1167,Z1167⟩,⟨Z2012,Z6570,Z2012,Z2012⟩,⟨Z2946,(R Z7289 u118 118),Z2946,Z2946⟩⟩,⟨⟨Z481,(R (R Z4259 u84 84) u87 87),Z481,Z481⟩,⟨Z1340,(R (R Z5711 u32 32) u96 96),Z1340,Z1340⟩,⟨(R u107 Z2239 107),Z6779,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3177,Z7505,Z3177,Z3177⟩⟩,⟨⟨Z776,(R (R Z4860 u32 32) u96 96),Z776,Z776⟩,⟨Z1516,Z6074,Z1516,Z1516⟩,⟨(R u49 Z2491 49),Z6933,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3395,Z7640,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z7684 u118 118),(R u65 Z25 65)⟩,⟨Z894,(R (R Z5014 u32 32) u96 96),Z894,Z894⟩,⟨Z1554,Z6150,Z1554,Z1554⟩,⟨(R u113 Z2518 113),Z6960,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3652,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,(R (R (R Z5198 u32 32) u84 84) u96 96),Z1108,Z1108⟩,⟨Z1861,Z6390,Z1861,Z1861⟩,⟨Z2754,(R Z7198 u118 118),Z2754,Z2754⟩⟩,⟨⟨(R Z349 u87 87),Z3861,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1227 u32 32),(R (R (R Z5532 u32 32) u87 87) u96 96),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R (R u104 Z2098 104) u120 120),Z6620,(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,⟨(R u43 Z3018 43),Z7423,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4556 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1382 u28 28),(R (R (R Z5775 u32 32) u96 96) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2309 45),Z6806,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3234,Z7539,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R Z7729 u118 118),(R u1 Z42 1)⟩,⟨Z960,(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),Z960,Z960⟩,⟨Z1592,Z6204,Z1592,Z1592⟩,⟨(R u113 Z2552 113),Z6984,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1132,(R (R Z5271 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1883,Z6438,Z1883,Z1883⟩,⟨(R (R Z2835 u87 87) u120 120),Z7229,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z380,Z3976,Z380,Z380⟩,⟨Z1279,(R (R (R Z5577 u87 87) u112 112) u120 120),Z1279,Z1279⟩,⟨Z2199,(R Z6690 u118 118),Z2199,Z2199⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7457 u118 118),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4588 u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5970,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2325 109),Z6848,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3272,Z7569,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3553,(R Z7793 u118 118),(R u1 Z89 1)⟩,⟨(R Z1011 u28 28),(R (R (R Z5111 u78 78) u87 87) u120 120),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1731,Z6308,Z1731,Z1731⟩,⟨(R u113 Z2613 113),(R Z7032 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,Z3760,Z270,Z270⟩,⟨Z1155,(R (R Z5368 u84 84) u112 112),Z1155,Z1155⟩,⟨(R Z1966 u40 40),Z6492,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R Z2863 u40 40),Z7264,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1325,Z5662,Z1325,Z1325⟩,⟨(R u107 Z2226 107),(R Z6727 u118 118),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),Z7488,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z688,(R Z4766 u78 78),Z688,Z688⟩,⟨Z1496,Z6022,Z1496,Z1496⟩,⟨(R u109 Z2361 109),Z6883,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3353,(R Z7608 u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z160,Z3591,(R Z7844 u118 118),Z160⟩,⟨(R Z1091 u87 87),(R (R (R (R Z5153 u32 32) u78 78) u96 96) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1781,Z6347,Z1781,Z1781⟩,⟨(R u49 Z2686 49),Z7137,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3813,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1174,(R (R Z5433 u32 32) u96 96),Z1174,Z1174⟩,⟨(R Z2021 u40 40),Z6582,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2970 u60 60),Z7400,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z488,(R (R Z4330 u32 32) u96 96),Z488,Z488⟩,⟨(R u92 Z1344 92),(R (R Z5716 u32 32) u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2243 43),Z6785,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3184,Z7510,Z3184,Z3184⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4864 u32 32) u96 96) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1524,Z6094,Z1524,Z1524⟩,⟨(R u49 Z2496 49),Z6938,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3418,Z7653,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,(R Z7701 u118 118),(R u65 Z29 65)⟩,⟨Z906,(R (R Z5019 u32 32) u96 96),Z906,Z906⟩,⟨(R (R Z1569 u78 78) u96 96),Z6162,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u49 Z2523 49),Z6966,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3665,Z194,Z194⟩,⟨Z1112,(R Z5224 u87 87),Z1112,Z1112⟩,⟨Z1866,Z6398,Z1866,Z1866⟩,⟨Z2760,Z7204,Z2760,Z2760⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z5543 u32 32) u87 87) u96 96),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6634,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7429,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4564 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1387 92),(R (R (R Z5781 u32 32) u96 96) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2313 109),(R Z6814 u118 118),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3238,Z7547,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R Z7772 u118 118),(R u65 Z62 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5084 u78 78) u84 84) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1617,Z6222,Z1617,Z1617⟩,⟨(R Z2574 u118 118),Z7001,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z244,Z3713,Z244,Z244⟩,⟨Z1142,(R (R Z5276 u32 32) u96 96),Z1142,Z1142⟩,⟨Z1913,Z6448,Z1913,Z1913⟩,⟨(R Z2839 u87 87),Z7235,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u104 Z386 104),Z4008,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1302,(R (R Z5598 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2204,(R Z6700 u118 118),Z2204,Z2204⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7463,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4704 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1467,Z5978,Z1467,Z1467⟩,⟨Z2329,Z6853,Z2329,Z2329⟩,⟨Z3317,(R Z7574 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3561,Z7810,(R u65 Z115 65)⟩,⟨Z1044,(R Z5127 u78 78),Z1044,Z1044⟩,⟨Z1756,Z6320,Z1756,Z1756⟩,⟨Z2628,Z7068,Z2628,Z2628⟩⟩,⟨⟨Z276,Z3764,Z276,Z276⟩,⟨Z1159,(R (R (R Z5376 u32 32) u84 84) u96 96),Z1159,Z1159⟩,⟨(R u104 Z1970 104),Z6504,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2893,(R Z7274 u118 118),Z2893,Z2893⟩⟩,⟨⟨Z465,(R Z4166 u78 78),Z465,Z465⟩,⟨(R Z1330 u28 28),(R (R Z5666 u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2230 107),Z6736,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3151 109),Z7493,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z750,(R (R Z4795 u84 84) u120 120),Z750,Z750⟩,⟨Z1503,Z6042,Z1503,Z1503⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6904,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3373,Z7626,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z164,Z3601,(R Z7850 u118 118),Z164⟩,⟨Z1096,(R (R Z5167 u78 78) u112 112),Z1096,Z1096⟩,⟨(R u43 Z1792 43),Z6356,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2700 49),Z7144,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z320,Z3823,Z320,Z320⟩,⟨Z1205,(R (R Z5466 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u104 Z2028 104),Z6590,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R u124 Z2976 124),(R Z7407 u118 118),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z505,(R (R (R Z4383 u32 32) u87 87) u96 96),Z505,Z505⟩,⟨(R u92 Z1348 92),(R (R (R Z5757 u32 32) u96 96) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2249 43),Z6791,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3196,Z7515,Z3196,Z3196⟩⟩,⟨⟨(R u16 Z792 16),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1528,Z6110,Z1528,Z1528⟩,⟨(R u49 Z2505 49),Z6944,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3437,Z7658,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33327 ok33327)
