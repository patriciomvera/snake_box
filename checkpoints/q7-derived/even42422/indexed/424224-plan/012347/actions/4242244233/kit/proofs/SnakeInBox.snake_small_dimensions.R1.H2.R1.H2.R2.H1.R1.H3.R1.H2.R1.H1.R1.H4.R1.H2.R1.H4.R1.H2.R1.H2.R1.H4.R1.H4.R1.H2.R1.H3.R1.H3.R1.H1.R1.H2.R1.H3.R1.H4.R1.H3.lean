import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s29879 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199555) (lf 3589) (lf 3589)) (node (lf 8104935117636742) (lf 19359873040) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 27567426181) (lf 8458432923343948) (lf 27567426181) (lf 27567426181)) (node (lf 62771943) (lf 9020281221839932) (lf 62771943) (lf 62771943))) (node (node (lf 22720877189) (lf 213327) (lf 22720877189) (lf 22720877189)) (node (lf 32123999887) (lf 12527362665496) (lf 32123999887) (lf 32123999887)) (node (lf 62233291) (lf 17620555857982) (lf 62233291) (lf 62233291)) (lf 16524545476812)) (node (node (lf 8719) (lf 12528860032016) (lf 8719) (lf 8719)) (node (lf 25414690453) (lf 28476211228) (lf 25414690453) (lf 25414690453)) (node (lf 32940337813) (lf 9020137608869902) (lf 32940337813) (lf 32940337813)) (lf 17624595028200)) (node (node (lf 41760395) (lf 23396646958) (lf 41760395) (lf 41760395)) (node (lf 65889963) (lf 8950596987555880) (lf 65889963) (lf 65889963)) (node (lf 128667) (lf 9023576535522340) (lf 128667) (lf 128667)) (lf 34559355625))) (node (node (node (lf 83595) (lf 204047) (lf 83595) (lf 83595)) (node (lf 7661177353) (lf 8737700825816080) (lf 7661177353) (lf 7661177353)) (node (lf 60661447) (lf 14522665423892) (lf 60661447) (lf 60661447)) (node (lf 6489412817325690920) (lf 8601229849581628) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 79499) (lf 213345) (lf 79499) (lf 79499)) (node (lf 29646377) (lf 13765120637980) (lf 29646377) (lf 29646377)) (node (lf 32132931215) (lf 7329637663262728) (lf 32132931215) (lf 32132931215)) (lf 6597710796859939886)) (node (node (lf 76309) (lf 26212366360) (lf 76309) (lf 76309)) (node (lf 8470687255) (lf 16520352668700) (lf 8470687255) (lf 8470687255)) (node (lf 111315) (lf 8175713477752852) (lf 111315) (lf 111315)) (lf 16808995429)) (node (node (lf 15901) (lf 26894700608) (lf 15901) (lf 15901)) (node (lf 97855) (lf 17478134038574) (lf 97855) (lf 97855)) (node (lf 114335) (lf 9020140830095398) (lf 114335) (lf 114335)) (lf 17346914925))) (node (node (node (lf 84613) (lf 207143) (lf 84613) (lf 84613)) (node (lf 10492233332311050) (lf 8953342545420304) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 31327621831) (lf 15349719791654) (lf 31327621831) (lf 31327621831)) (node (lf 33481396905) (lf 9023448223373416) (lf 33481396905) (lf 33481396905))) (node (node (lf 4165213703) (lf 203119) (lf 4165213703) (lf 4165213703)) (node (lf 10774258872239122) (lf 17065010286620) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 21273161) (lf 14311925772296) (lf 21273161) (lf 21273161)) (lf 8953355324476590)) (node (node (lf 14588969297028) (lf 26894700572) (lf 14588969297028) (lf 14588969297028)) (node (lf 7664855577) (lf 11566111019038) (lf 7664855577) (lf 7664855577)) (node (lf 23374409) (lf 12254093272100) (lf 23374409) (lf 23374409)) (lf 17075377129652)) (node (node (lf 26147) (lf 14045667956808) (lf 26147) (lf 26147)) (node (lf 50159263) (lf 14045636759616) (lf 50159263) (lf 50159263)) (node (lf 118435) (lf 9020691122784298) (lf 118435) (lf 118435)) (lf 34560929471))) (node (node (node (lf 52252295) (lf 197951) (lf 52252295) (lf 52252295)) (node (lf 29122091) (lf 10878095211544) (lf 29122091) (lf 29122091)) (node (lf 20748875) (lf 31733897272) (lf 20748875) (lf 20748875)) (lf 62772907)) (node (node (lf 23529856651) (lf 211325) (lf 23529856651) (lf 23529856651)) (node (lf 8201201173) (lf 14042952394780) (lf 8201201173) (lf 8201201173)) (node (lf 32401363601) (lf 8388192490790920) (lf 32401363601) (lf 32401363601)) (lf 29678161)) (node (node (lf 48049799) (lf 12391424747550) (lf 48049799) (lf 48049799)) (node (lf 16257413657) (lf 8456229068233768) (lf 16257413657) (lf 16257413657)) (node (lf 63059) (lf 8386821859342372) (lf 63059) (lf 63059)) (lf 66973367)) (node (node (lf 5298136284355380230) (lf 17488084270200) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 33341) (lf 17482429013056) (lf 33341) (lf 33341)) (node (lf 30722629) (lf 9023990731434034) (lf 30722629) (lf 30722629)) (lf 33881713)))) (node (node (node (node (lf 5639) (lf 205711) (lf 5639) (lf 5639)) (node (lf 7661178405) (lf 6133644954980368) (lf 7661178405) (lf 7661178405)) (node (lf 28642216581) (lf 8953905186140272) (lf 28642216581) (lf 28642216581)) (node (lf 62770887) (lf 8387374836385852) (lf 62770887) (lf 62770887))) (node (node (lf 22722978441) (lf 211285) (lf 22722978441) (lf 22722978441)) (node (lf 32128196239) (lf 14176633782296) (lf 32128196239) (lf 32128196239)) (node (lf 62235341) (lf 17623916806252) (lf 62235341) (lf 62235341)) (lf 122479)) (node (node (lf 41489) (lf 17068640497680) (lf 41489) (lf 41489)) (node (lf 32930883221) (lf 34124365852) (lf 32930883221) (lf 32930883221)) (node (lf 32939281045) (lf 6625951826855956) (lf 32939281045) (lf 32939281045)) (lf 17624594501840)) (node (node (lf 16005653) (lf 16518892544046) (lf 16005653) (lf 16005653)) (node (lf 17205419922586) (lf 16515255558184) (lf 17205419922586) (lf 17205419922586)) (node (lf 64093) (lf 12941557526566) (lf 64093) (lf 64093)) (lf 9024343486091480))) (node (node (node (lf 68101) (lf 206101) (lf 68101) (lf 68101)) (node (lf 27554345) (lf 12526288923664) (lf 27554345) (lf 27554345)) (node (lf 102985) (lf 15347303339044) (lf 102985) (lf 102985)) (node (lf 32407670473) (lf 8317830993846334) (lf 32407670473) (lf 32407670473))) (node (node (lf 44906123) (lf 220075) (lf 44906123) (lf 44906123)) (node (lf 33321) (lf 16513910193180) (lf 33321) (lf 33321)) (node (lf 8389164252632206) (lf 6626087655197704) (lf 8389164252632206) (lf 8389164252632206)) (lf 34288819943)) (node (node (lf 11422415381) (lf 22591328284) (lf 11422415381) (lf 11422415381)) (node (lf 5588619561984085014) (lf 16521157978140) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111255) (lf 8317825356701716) (lf 111255) (lf 111255)) (lf 16807930421)) (node (node (lf 7614993) (lf 27700010048) (lf 7614993) (lf 7614993)) (node (lf 17062723119) (lf 12531120761908) (lf 17062723119) (lf 17062723119)) (node (lf 52837) (lf 9023576803957798) (lf 52837) (lf 52837)) (lf 6849983639570143324))) (node (node (node (lf 51726981) (lf 201009) (lf 51726981) (lf 51726981)) (node (lf 22053) (lf 11977602119704) (lf 22053) (lf 22053)) (node (lf 28104297097) (lf 14525087119402) (lf 28104297097) (lf 28104297097)) (lf 8741766846058664)) (node (node (lf 4866635141830415366) (lf 218023) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 47539859) (lf 12530312829980) (lf 47539859) (lf 47539859)) (node (lf 21271057) (lf 6909074462504968) (lf 21271057) (lf 21271057)) (lf 8953285932850350)) (node (node (lf 14592728181380) (lf 27700010012) (lf 14592728181380) (lf 14592728181380)) (node (lf 16257413687) (lf 12528167971870) (lf 16257413687) (lf 16257413687)) (node (lf 45593) (lf 9019453366887460) (lf 45593) (lf 45593)) (lf 17075373451444)) (node (node (lf 91811) (lf 14183643782220) (lf 91811) (lf 91811)) (node (lf 34275683999) (lf 17069305270336) (lf 34275683999) (lf 34275683999)) (node (lf 124611) (lf 8319477576945706) (lf 124611) (lf 124611)) (lf 9024756340341950))) (node (node (node (lf 4757210232804084740) (lf 198981) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 16539151) (lf 6344752262828056) (lf 16539151) (lf 16539151)) (node (lf 53843595) (lf 14527776202812) (lf 53843595) (lf 53843595)) (lf 121453)) (node (node (lf 27824823943) (lf 219517) (lf 27824823943) (lf 27824823943)) (node (lf 8202250789) (lf 17478939338780) (lf 8202250789) (lf 8202250789)) (node (lf 16520780026000) (lf 6624851509913614) (lf 16520780026000) (lf 16520780026000)) (lf 6633810031209926736)) (node (node (lf 7656974857) (lf 26213908510) (lf 7656974857) (lf 7656974857)) (node (lf 5624718383880622104) (lf 12392071194664) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 113363) (lf 9020278000614436) (lf 113363) (lf 113363)) (lf 17345866345)) (node (node (lf 24607806119) (lf 5921439209238544) (lf 24607806119) (lf 24607806119)) (node (lf 66113) (lf 17483234322496) (lf 66113) (lf 66113)) (node (lf 64344805) (lf 15968178829368) (lf 64344805) (lf 64344805)) (lf 17346916929)))) (node (node (node (node (lf 71301) (lf 198921) (lf 71301) (lf 71301)) (node (lf 10767881) (lf 7259544870211600) (lf 10767881) (lf 10767881)) (node (lf 8036082504795268) (lf 14522662278152) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8671741968485542) (lf 8317830725410876) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 5921439234722948) (lf 218453) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 16380782793870) (lf 20433633304) (lf 16380782793870) (lf 16380782793870)) (node (lf 8318658068976836) (lf 7328125834763272) (lf 8318658068976836) (lf 8318658068976836)) (lf 17075330607)) (node (node (lf 54862473) (lf 13422886408216) (lf 54862473) (lf 54862473)) (node (lf 32930876053) (lf 16519547359260) (lf 32930876053) (lf 32930876053)) (node (lf 8599858840176788) (lf 9018626585676820) (lf 8599858840176788) (lf 8599858840176788)) (lf 65923827)) (node (node (lf 16530959) (lf 24470388790) (lf 16530959) (lf 16530959)) (node (lf 17070645) (lf 12392876501038) (lf 17070645) (lf 17070645)) (node (lf 24422941) (lf 17614499770406) (lf 24422941) (lf 24422941)) (lf 17625670865112))) (node (node (node (lf 9710085) (lf 199973) (lf 9710085) (lf 9710085)) (node (lf 31317118629) (lf 14175560040464) (lf 31317118629) (lf 31317118629)) (node (lf 14114132549) (lf 15352403632164) (lf 14114132549) (lf 14114132549)) (node (lf 33483510501) (lf 8319482677219408) (lf 33483510501) (lf 33483510501))) (node (node (lf 37819524) (lf 199017) (lf 37819524) (lf 37819524)) (node (lf 57921) (lf 11979749609500) (lf 57921) (lf 57921)) (node (lf 10892384841) (lf 6626362533106696) (lf 10892384841) (lf 10892384841)) (lf 34288819887)) (node (node (lf 24333593235) (lf 24201947164) (lf 24333593235) (lf 24333593235)) (node (lf 13081309170838) (lf 17074673999900) (lf 13081309170838) (lf 13081309170838)) (node (lf 114375) (lf 8174203796737060) (lf 114375) (lf 114375)) (lf 33484564181)) (node (node (lf 33309) (lf 32241649216) (lf 33309) (lf 33309)) (node (lf 17062194719) (lf 17478939344948) (lf 17062194719) (lf 17062194719)) (node (lf 118501) (lf 7331291494119466) (lf 118501) (lf 118501)) (lf 6849983638762731580))) (node (node (node (lf 37556871) (lf 199987) (lf 37556871) (lf 37556871)) (node (lf 28604971) (lf 13764315330584) (lf 28604971) (lf 28604971)) (node (lf 31329718921) (lf 14527771484202) (lf 31329718921) (lf 31329718921)) (lf 29153899)) (node (node (lf 23526186635) (lf 203659) (lf 23526186635) (lf 23526186635)) (node (lf 63794867) (lf 14179586563100) (lf 63794867) (lf 63794867)) (node (lf 32401366733) (lf 8386818101245960) (lf 32401366733) (lf 32401366733)) (lf 29679213)) (node (node (lf 40185491) (lf 32263430172) (lf 40185491) (lf 40185491)) (node (lf 8739121705) (lf 14589757521950) (lf 8739121705) (lf 8739121705)) (node (lf 65385173) (lf 16377276035108) (lf 65385173) (lf 65385173)) (lf 33353271)) (node (node (lf 30783394469) (lf 28505339988) (lf 30783394469) (lf 30783394469)) (node (lf 17071677) (lf 14595931543616) (lf 17071677) (lf 17071677)) (node (lf 117349) (lf 16241715605554) (lf 117349) (lf 117349)) (lf 131713))) (node (node (node (lf 4758337233298133508) (lf 209221) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14910510631) (lf 8737289582694424) (lf 14910510631) (lf 14910510631)) (node (lf 14651005509) (lf 16246165788732) (lf 14651005509) (lf 14651005509)) (lf 29678157)) (node (node (lf 7258857692533894) (lf 215423) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 15718443557) (lf 14180660309020) (lf 15718443557) (lf 15718443557)) (node (lf 108227) (lf 8314938333350926) (lf 108227) (lf 108227)) (lf 34557255401)) (node (node (lf 14863981684872) (lf 26213939230) (lf 14863981684872) (lf 14863981684872)) (node (lf 49637035) (lf 13766462832680) (lf 49637035) (lf 49637035)) (node (lf 114379) (lf 9020690317477924) (lf 114379) (lf 114379)) (lf 6777925770117435480)) (node (node (lf 31052354215) (lf 11976528377872) (lf 31052354215) (lf 31052354215)) (node (lf 104131) (lf 33318563904) (lf 104131) (lf 104131)) (node (lf 62245573) (lf 17617452562488) (lf 62245573) (lf 62245573)) (lf 33878641)))) (node (node (node (node (lf 71303) (lf 206089) (lf 71303) (lf 71303)) (node (lf 14103629321) (lf 6415532250651664) (lf 14103629321) (lf 14103629321)) (node (lf 20746823) (lf 14527762571272) (lf 20746823) (lf 20746823)) (node (lf 15194165801) (lf 8389848737566780) (lf 15194165801) (lf 15194165801))) (node (node (lf 7048439728771718) (lf 210267) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 24081) (lf 11978407427100) (lf 24081) (lf 24081)) (node (lf 11757088458443790) (lf 5992631513925640) (lf 11757088458443790) (lf 11757088458443790)) (lf 17074789935)) (node (node (lf 40708755) (lf 26212335640) (lf 40708755) (lf 40708755)) (node (lf 93751) (lf 14183613110300) (lf 93751) (lf 93751)) (node (lf 61017) (lf 6626913899537428) (lf 61017) (lf 61017)) (lf 125557)) (node (node (lf 15281266963598) (lf 14594749278262) (lf 15281266963598) (lf 15281266963598)) (node (lf 32799285) (lf 14591905005614) (lf 32799285) (lf 32799285)) (node (lf 58043085) (lf 8175715893671974) (lf 58043085) (lf 58043085)) (lf 66975467))) (node (node (node (lf 39129733) (lf 197927) (lf 39129733) (lf 39129733)) (node (lf 31182900388) (lf 19359891472) (lf 31182900388) (lf 31182900388)) (node (lf 14114132489) (lf 17620549042212) (lf 14114132489) (lf 14114132489)) (node (lf 33481411241) (lf 8601232533936208) (lf 33481411241) (lf 33481411241))) (node (node (lf 53548164) (lf 207209) (lf 53548164) (lf 53548164)) (node (lf 10703754298413072) (lf 14041341775900) (lf 10703754298413072) (lf 10703754298413072)) (node (lf 21274185) (lf 8315212405953544) (lf 21274185) (lf 21274185)) (lf 34288291535)) (node (node (lf 28628560517) (lf 42762268) (lf 28628560517) (lf 28628560517)) (node (lf 16930540702870) (lf 17488066179100) (lf 16930540702870) (lf 16930540702870)) (node (lf 102039) (lf 7330053738222628) (lf 102039) (lf 102039)) (lf 33484556981)) (node (node (lf 10137501241978896) (lf 42793024) (lf 10137501241978896) (lf 10137501241978896)) (node (lf 11197297584790558) (lf 14592978747446) (lf 11197297584790558) (lf 11197297584790558)) (node (lf 117411) (lf 8597928898754602) (lf 117411) (lf 117411)) (lf 13449243308649534))) (node (node (node (lf 39657095) (lf 214327) (lf 39657095) (lf 39657095)) (node (lf 89647) (lf 16513104885784) (lf 89647) (lf 89647)) (node (lf 8177644761352328) (lf 16795916888106) (lf 8177644761352328) (lf 8177644761352328)) (lf 62248651)) (node (node (lf 27821153927) (lf 215971) (lf 27821153927) (lf 27821153927)) (node (lf 7664330277) (lf 23386414108) (lf 7664330277) (lf 7664330277)) (node (lf 32401366673) (lf 7331836686534664) (lf 32401366673) (lf 32401366673)) (lf 29679185)) (node (node (lf 41758355) (lf 51181596) (lf 41758355) (lf 41758355)) (node (lf 16255314473) (lf 17475986554910) (lf 16255314473) (lf 16255314473)) (node (lf 65385113) (lf 6909078220601380) (lf 65385113) (lf 65385113)) (lf 65400503)) (node (node (lf 8034428933981316) (lf 32255047792) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 33343) (lf 14596199980096) (lf 33343) (lf 33343)) (node (lf 27576869) (lf 8316454993688626) (lf 27576869) (lf 27576869)) (lf 17347443265))) (node (node (node (lf 22722974343) (lf 212301) (lf 22722974343) (lf 22722974343)) (node (lf 23533014671) (lf 12389923711000) (lf 23533014671) (lf 23533014671)) (node (lf 11688645606021700) (lf 17617452574268) (lf 11688645606021700) (lf 11688645606021700)) (lf 32408721101)) (node (node (lf 7259959083209862) (lf 21915252752) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 15719492117) (lf 17479207775260) (lf 15719492117) (lf 15719492117)) (node (lf 15725791765) (lf 7331287736023054) (lf 15725791765) (lf 15725791765)) (lf 32408720081)) (node (node (lf 29031213192) (lf 13766486691880) (lf 29031213192) (lf 29031213192)) (node (lf 50161307) (lf 17065010298920) (lf 50161307) (lf 50161307)) (node (lf 128723) (lf 8319476771639332) (lf 128723) (lf 128723)) (lf 6777925769845846072)) (node (node (lf 31050256007) (lf 13763241588752) (lf 31050256007) (lf 31050256007)) (node (lf 5840188786643076100) (lf 8458294947518536) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 60132005) (lf 7331431348993084) (lf 60132005) (lf 60132005)) (lf 67501304))))) (node (node (node (node (node (lf 5637) (lf 201607) (lf 5637) (lf 5637)) (node (lf 8104935922943110) (lf 17474107488272) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 30791799493) (lf 17482160601164) (lf 30791799493) (lf 30791799493)) (node (lf 64869095) (lf 7331843665856572) (lf 64869095) (lf 64869095))) (node (node (lf 27015844485) (lf 215375) (lf 27015844485) (lf 27015844485)) (node (lf 25681546895) (lf 8738251655375896) (lf 25681546895) (lf 25681546895)) (node (lf 31864494789) (lf 17622166470718) (lf 31864494789) (lf 31864494789)) (lf 32274502860)) (node (node (lf 21242383) (lf 21915271184) (lf 21242383) (lf 21242383)) (node (lf 32932981427) (lf 32241647644) (lf 32932981427) (lf 32932981427)) (node (lf 32941386437) (lf 8390117441460238) (lf 32941386437) (lf 32941386437)) (lf 16593399697616)) (node (node (lf 81563) (lf 26218102830) (lf 81563) (lf 81563)) (node (lf 13081980261530) (lf 8458290652551208) (lf 13081980261530) (lf 13081980261530)) (node (lf 8811378329097370) (lf 9023988852385828) (lf 8811378329097370) (lf 8811378329097370)) (lf 34559355609))) (node (node (node (lf 99979) (lf 206095) (lf 99979) (lf 99979)) (node (lf 14107824677) (lf 11976548834320) (lf 14107824677) (lf 14107824677)) (node (lf 54365831) (lf 14525081352212) (lf 54365831) (lf 54365831)) (node (lf 6489413298765205544) (lf 9023442317793340) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 87691) (lf 215393) (lf 87691) (lf 87691)) (node (lf 17063441) (lf 14039999593500) (lf 17063441) (lf 17063441)) (node (lf 32132402831) (lf 8174062599686152) (lf 32132402831) (lf 32132402831)) (lf 34288819947)) (node (node (lf 7121154581) (lf 17480959458328) (lf 7121154581) (lf 7121154581)) (node (lf 15988453943) (lf 17070110579740) (lf 15988453943) (lf 15988453943)) (node (lf 114393) (lf 8316450967156756) (lf 114393) (lf 114393)) (lf 16808995413)) (node (node (lf 15897) (lf 27423184960) (lf 15897) (lf 15897)) (node (lf 8740695599) (lf 16516060864558) (lf 8740695599) (lf 8740695599)) (node (lf 45649) (lf 9020278269049894) (lf 45649) (lf 45649)) (lf 17346914877))) (node (node (node (lf 100997) (lf 208167) (lf 100997) (lf 100997)) (node (lf 45962891) (lf 17061790150672) (lf 45962891) (lf 45962891)) (node (lf 28104298121) (lf 14523744937002) (lf 28104298121) (lf 28104298121)) (node (lf 8742248285587656) (lf 9023997979191400) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 10615529999) (lf 205711) (lf 10615529999) (lf 10615529999)) (node (lf 48065203) (lf 22581104668) (lf 48065203) (lf 48065203)) (node (lf 29663821) (lf 15961199505416) (lf 29663821) (lf 29663821)) (lf 8460704723606702)) (node (node (lf 14592728181394) (lf 27423184924) (lf 14592728181394) (lf 14592728181394)) (node (lf 16255315509) (lf 11978412153886) (lf 16255315509) (lf 16255315509)) (node (lf 31765077) (lf 6626916047021092) (lf 31765077) (lf 31765077)) (lf 17075377121460)) (node (node (lf 84643) (lf 14183106911304) (lf 84643) (lf 84643)) (node (lf 66944687) (lf 14183076237376) (lf 66944687) (lf 66944687)) (node (lf 124651) (lf 8177090820087850) (lf 124651) (lf 124651)) (lf 34560925375))) (node (node (node (lf 6977933276680327) (lf 201023) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 16539175) (lf 7047752515075096) (lf 16539175) (lf 16539175)) (node (lf 28089931) (lf 34418262072) (lf 28089931) (lf 28089931)) (lf 65918635)) (node (node (lf 27824823947) (lf 212349) (lf 27824823947) (lf 27824823947)) (node (lf 15719492147) (lf 14180391872540) (lf 15719492147) (lf 15719492147)) (node (lf 16520780028104) (lf 8599298724896776) (lf 16520780028104) (lf 16520780028104)) (lf 33874537)) (node (node (lf 78361) (lf 21223196190) (lf 78361) (lf 78361)) (node (lf 16255308313) (lf 8737704047041576) (lf 16255308313) (lf 16255308313)) (node (lf 63051) (lf 8597928093448228) (lf 63051) (lf 63051)) (lf 64868023)) (node (node (lf 5299825684777029154) (lf 34142485628) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 33849917) (lf 16521157978176) (lf 33849917) (lf 33849917)) (node (lf 30722597) (lf 13081949796408) (lf 30722597) (lf 30722597)) (lf 33881665)))) (node (node (node (node (lf 9735) (lf 206083) (lf 9735) (lf 9735)) (node (lf 5513169417) (lf 6415119933788176) (lf 5513169417) (lf 5513169417)) (node (lf 30789700229) (lf 17486992439408) (lf 30789700229) (lf 30789700229)) (node (lf 62770855) (lf 8598481070491708) (lf 62770855) (lf 62770855))) (node (node (lf 27017945737) (lf 212309) (lf 27017945737) (lf 27017945737)) (node (lf 13080233331854) (lf 14588952215576) (lf 13080233331854) (lf 13080233331854)) (node (lf 58038981) (lf 17623919951980) (lf 58038981) (lf 58038981)) (lf 17075330667)) (node (node (lf 38084233) (lf 26210269200) (lf 38084233) (lf 38084233)) (node (lf 25414683285) (lf 14045636759580) (lf 25414683285) (lf 25414683285)) (node (lf 8600134121530564) (lf 8596276678510612) (lf 8600134121530564) (lf 8600134121530564)) (lf 124531)) (node (node (lf 81439) (lf 23396677678) (lf 81439) (lf 81439)) (node (lf 17205148865690) (lf 17065011376168) (lf 17205148865690) (lf 17205148865690)) (node (lf 47645) (lf 15965226037286) (lf 47645) (lf 47645)) (lf 17625670871272))) (node (node (node (lf 5509637) (lf 208149) (lf 5509637) (lf 5509637)) (node (lf 27546121) (lf 8738250581634064) (lf 27546121) (lf 27546121)) (node (lf 10890808901) (lf 29973573668) (lf 10890808901) (lf 10890808901)) (node (lf 32407670441) (lf 8317831799152708) (lf 32407670441) (lf 32407670441))) (node (node (lf 53302923) (lf 202083) (lf 53302923) (lf 53302923)) (node (lf 21009) (lf 17063668104220) (lf 21009) (lf 21009)) (node (lf 8389164252630158) (lf 7329775102217224) (lf 8389164252630158) (lf 8389164252630158)) (lf 32409243343)) (node (node (lf 4973805503337735172) (lf 26216517660) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 25683650215) (lf 17070915889180) (lf 25683650215) (lf 25683650215)) (node (lf 108231) (lf 5992772710976548) (lf 108231) (lf 108231)) (lf 6705727369736931380)) (node (node (lf 17054233) (lf 28505319488) (lf 17054233) (lf 17054233)) (node (lf 17062723103) (lf 8738255413472308) (lf 17062723103) (lf 17062723103)) (node (lf 54887) (lf 12942094397482) (lf 54887) (lf 54887)) (lf 6849983639570143292))) (node (node (node (lf 3936775) (lf 203057) (lf 3936775) (lf 3936775)) (node (lf 31275) (lf 12389920552984) (lf 31275) (lf 31275)) (node (lf 31325522569) (lf 15349720840234) (lf 31325522569) (lf 31325522569)) (lf 8742248285573288)) (node (node (lf 4866635143709728266) (lf 199029) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 63793843) (lf 23370685468) (lf 63793843) (lf 63793843)) (node (lf 29663761) (lf 7331286930716680) (lf 29663761) (lf 29663761)) (lf 123505)) (node (node (lf 77335) (lf 28496930844) (lf 77335) (lf 77335)) (node (lf 7664849433) (lf 13765120655390) (lf 7664849433) (lf 7664849433)) (node (lf 31765065) (lf 12941289091108) (lf 31765065) (lf 31765065)) (lf 126583)) (node (node (lf 84517) (lf 16520106008652) (lf 84517) (lf 84517)) (node (lf 34275679903) (lf 26876088384) (lf 34275679903) (lf 34275679903)) (node (lf 124579) (lf 8601227433662506) (lf 124579) (lf 124579)) (lf 9024756338244798))) (node (node (node (lf 4758337232222555140) (lf 200005) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 29130287) (lf 6415121007530008) (lf 29130287) (lf 29130287)) (node (lf 61710027) (lf 15352409923644) (lf 61710027) (lf 61710027)) (lf 16805844557)) (node (node (lf 27829018247) (lf 210303) (lf 27829018247) (lf 27829018247)) (node (lf 8202250773) (lf 24444431388) (lf 8202250773) (lf 8202250773)) (node (lf 16520779501712) (lf 6625951021549582) (lf 16520779501712) (lf 16520779501712)) (lf 32409246441)) (node (node (lf 14955017) (lf 14044987168798) (lf 14955017) (lf 14955017)) (node (lf 5624718865319612440) (lf 8738116363905064) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 113355) (lf 7331840444631076) (lf 113355) (lf 113355)) (lf 17345866297)) (node (node (lf 23532490375) (lf 10464704606224) (lf 23532490375) (lf 23532490375)) (node (lf 35395) (lf 17074673999936) (lf 35395) (lf 35395)) (node (lf 61196997) (lf 16243057784888) (lf 61196997) (lf 61196997)) (lf 33880689)))) (node (node (node (node (lf 75397) (lf 200969) (lf 75397) (lf 75397)) (node (lf 27546151) (lf 8455813530144784) (lf 27546151) (lf 27546151)) (node (lf 8036632260609156) (lf 29966233608) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 119401) (lf 8388199470112828) (lf 119401) (lf 119401))) (node (node (lf 7047339141565572) (lf 210263) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16380782791822) (lf 17475181248536) (lf 16380782791822) (lf 16380782791822)) (node (lf 106063) (lf 6624850704607240) (lf 106063) (lf 106063)) (lf 15195741743)) (node (node (lf 27955371144) (lf 13423691717656) (lf 27955371144) (lf 27955371144)) (node (lf 12943601780884) (lf 17069305270300) (lf 12943601780884) (lf 12943601780884)) (node (lf 8600133718083732) (lf 6626364143719444) (lf 8600133718083732) (lf 8600133718083732)) (lf 64349875)) (node (node (lf 25677346447) (lf 26220199990) (lf 25677346447) (lf 25677346447)) (node (lf 16794286645) (lf 12530315455534) (lf 16794286645) (lf 16794286645)) (node (lf 32815693) (lf 6697972254930982) (lf 32815693) (lf 32815693)) (lf 17625670340824))) (node (node (node (lf 18098693) (lf 204069) (lf 18098693) (lf 18098693)) (node (lf 31317118601) (lf 14587878473744) (lf 31317118601) (lf 31317118601)) (node (lf 10890807817) (lf 15972892200996) (lf 10890807817) (lf 10890807817)) (node (lf 32407669449) (lf 8389851421921360) (lf 32407669449) (lf 32407669449))) (node (node (lf 27418236036) (lf 201065) (lf 27418236036) (lf 27418236036)) (node (lf 57873) (lf 12392068042780) (lf 57873) (lf 57873)) (node (lf 21274189) (lf 6907837511914504) (lf 21274189) (lf 21274189)) (lf 32409231023)) (node (node (lf 28628560531) (lf 24470383644) (lf 28628560531) (lf 28628560531)) (node (lf 16930540709030) (lf 32244817948) (lf 16930540709030) (lf 16930540709030)) (node (lf 126687) (lf 9018628733160484) (lf 126687) (lf 126687)) (lf 33484564149)) (node (node (lf 12817) (lf 32263430208) (lf 12817) (lf 12817)) (node (lf 17062190623) (lf 8740316997789748) (lf 17062190623) (lf 17062190623)) (node (lf 120549) (lf 8175716430542890) (lf 120549) (lf 120549)) (lf 130687))) (node (node (node (lf 39654023) (lf 205107) (lf 39654023) (lf 39654023)) (node (lf 31269) (lf 14039194286104) (lf 31269) (lf 31269)) (node (lf 8177645701663940) (lf 15971283161130) (lf 8177645701663940) (lf 8177645701663940)) (lf 29152811)) (node (node (lf 27821153931) (lf 211321) (lf 27821153931) (lf 27821153931)) (node (lf 8527149196461202) (lf 14591904996380) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 28105874065) (lf 8597924335351816) (lf 28105874065) (lf 28105874065)) (lf 15195755089)) (node (node (lf 41759383) (lf 33328787484) (lf 41759383) (lf 41759383)) (node (lf 8739121689) (lf 16513910210590) (lf 8739121689) (lf 8739121689)) (node (lf 56994457) (lf 16789594468388) (lf 56994457) (lf 56994457)) (lf 65400563)) (node (node (lf 12392097727620) (lf 17483244043348) (lf 12392097727620) (lf 12392097727620)) (node (lf 17071677) (lf 16520084232256) (lf 17071677) (lf 17071677)) (node (lf 28627557) (lf 16379155083314) (lf 28627557) (lf 28627557)) (lf 17347443321))) (node (node (node (lf 20573393543) (lf 214345) (lf 20573393543) (lf 20573393543)) (node (lf 14910510607) (lf 11977606847512) (lf 14910510607) (lf 14910510607)) (node (lf 5984586550283113540) (lf 16247776401468) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 16805841485)) (node (node (lf 7259957204161670) (lf 217471) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 15718443541) (lf 14592978742300) (lf 15718443541) (lf 15718443541)) (node (lf 124627) (lf 6626363338413070) (lf 124627) (lf 124627)) (lf 32409244369)) (node (node (lf 29031214228) (lf 12529536101416) (lf 29031214228) (lf 29031214228)) (node (lf 49632923) (lf 14178781265960) (lf 49632923) (lf 49632923)) (node (lf 128735) (lf 8177090014781476) (lf 128735) (lf 128735)) (lf 6777925770117435448)) (node (node (lf 31048683143) (lf 12388846811152) (lf 31048683143) (lf 31048683143)) (node (lf 100933) (lf 17488066179136) (lf 100933) (lf 100933)) (node (lf 62245541) (lf 16243326221368) (lf 62245541) (lf 62245541)) (lf 33878593)))) (node (node (node (node (lf 75399) (lf 208137) (lf 75399) (lf 75399)) (node (lf 14963237) (lf 11976533105680) (lf 14963237) (lf 14963237)) (node (lf 54366919) (lf 15352396292104) (lf 54366919) (lf 54366919)) (node (lf 16267907625) (lf 8600954971672636) (lf 16267907625) (lf 16267907625))) (node (node (lf 7048439728771716) (lf 218459) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 57903) (lf 12390725860380) (lf 57903) (lf 57903)) (node (lf 11759150178276366) (lf 11288262494216) (lf 11759150178276366) (lf 11759150178276366)) (lf 6597710796861000750)) (node (node (lf 47000211) (lf 13770107686936) (lf 47000211) (lf 47000211)) (node (lf 8470687283) (lf 14595931543580) (lf 8470687283) (lf 8470687283)) (node (lf 45591) (lf 9019451219403796) (lf 45591) (lf 45591)) (lf 16808995443)) (node (node (lf 15281266961550) (lf 26220230710) (lf 15281266961550) (lf 15281266961550)) (node (lf 16793233949) (lf 16516057694254) (lf 16793233949) (lf 16793233949)) (node (lf 58042572) (lf 8316453383075878) (lf 58042572) (lf 58042572)) (lf 130811))) (node (node (node (lf 43324037) (lf 200999) (lf 43324037) (lf 43324037)) (node (lf 15965644998792) (lf 17474107506704) (lf 15965644998792) (lf 15965644998792)) (node (lf 14116229641) (lf 17622159654948) (lf 14116229641) (lf 14116229641)) (node (lf 33483510473) (lf 9023445002147920) (lf 33483510473) (lf 33483510473))) (node (node (lf 53551236) (lf 209257) (lf 53551236) (lf 53551236)) (node (lf 10770135703634962) (lf 14178781253660) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 15187877449) (lf 9018899852973064) (lf 15187877449) (lf 15187877449)) (lf 34288291503)) (node (node (lf 28635902613) (lf 17596444) (lf 28635902613) (lf 28635902613)) (node (lf 8668436843023510) (lf 34124396572) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126615) (lf 8174478674646052) (lf 126615) (lf 126615)) (lf 33484548789)) (node (node (lf 18979) (lf 51181632) (lf 18979) (lf 18979)) (node (lf 50163375) (lf 16517131436086) (lf 50163375) (lf 50163375)) (node (lf 120551) (lf 9020141366966314) (lf 120551) (lf 120551)) (lf 13449243308645438))) (node (node (node (lf 43851399) (lf 198969) (lf 43851399) (lf 43851399)) (node (lf 12342823) (lf 17062862796824) (lf 12342823) (lf 12342823)) (node (lf 8177645701663880) (lf 17620550615082) (lf 8177645701663880) (lf 8177645701663880)) (lf 62248619)) (node (node (lf 23529857679) (lf 219513) (lf 23529857679) (lf 23529857679)) (node (lf 7664330261) (lf 17478134029340) (lf 7664330261) (lf 7664330261)) (node (lf 32401365705) (lf 8316999112361992) (lf 32401365705) (lf 32401365705)) (lf 15195230801)) (node (node (lf 48049811) (lf 34134096924) (lf 48049811) (lf 48049811)) (node (lf 16255314457) (lf 8950870523287582) (lf 16255314457) (lf 16255314457)) (node (lf 17071611154584) (lf 7331290688813092) (lf 17071611154584) (lf 17071611154584)) (lf 66973427)) (node (node (lf 15692243223684) (lf 32263436400) (lf 15692243223684) (lf 15692243223684)) (node (lf 33849919) (lf 16520352668736) (lf 33849919) (lf 33849919)) (node (lf 30726757) (lf 8386823738390578) (lf 30726757) (lf 30726757)) (lf 17347441265))) (node (node (node (lf 27017941639) (lf 215373) (lf 27017941639) (lf 27017941639)) (node (lf 32123999911) (lf 7049264343574552) (lf 32123999911) (lf 32123999911)) (node (lf 54893259) (lf 17620555333692) (lf 54893259) (lf 54893259)) (lf 32408718029)) (node (node (lf 74257) (lf 26210220048) (lf 74257) (lf 74257)) (node (lf 15717386773) (lf 26862452764) (lf 15717386773) (lf 15717386773)) (node (lf 6128983214411523140) (lf 8175712672446478) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 34557254353)) (node (node (lf 7616019) (lf 22591371304) (lf 7616019) (lf 7616019)) (node (lf 50157211) (lf 22581116968) (lf 50157211) (lf 50157211)) (node (lf 108187) (lf 9023164218658852) (lf 108187) (lf 108187)) (lf 34559356661)) (node (node (lf 6415535501558918) (lf 14587878455312) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 5840189336398889988) (lf 8458432386473032) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29151847) (lf 8175856285416508) (lf 29151847) (lf 29151847)) (lf 67501296))))) (node (node (node (node (node (lf 9733) (lf 203659) (lf 9733) (lf 9733)) (node (lf 86569) (lf 10877021469712) (lf 86569) (lf 86569)) (node (lf 28641168005) (lf 17483234342996) (lf 28641168005) (lf 28641168005)) (node (lf 61198023) (lf 8176268602279996) (lf 61198023) (lf 61198023))) (node (node (lf 22722974341) (lf 216399) (lf 22722974341) (lf 22722974341)) (node (lf 32128196263) (lf 13764315349016) (lf 32128196263) (lf 32128196263)) (node (lf 54893253) (lf 17623383081064) (lf 54893253) (lf 54893253)) (lf 31871060172)) (node (node (lf 8713) (lf 26210238480) (lf 8713) (lf 8713)) (node (lf 24340417173) (lf 33317486620) (lf 24340417173) (lf 24340417173)) (node (lf 29718055573) (lf 6274108103346196) (lf 29718055573) (lf 29718055573)) (lf 17624595028176)) (node (node (lf 79507) (lf 13770113454126) (lf 79507) (lf 79507)) (node (lf 17205419926698) (lf 8458428091505704) (lf 17205419926698) (lf 17205419926698)) (node (lf 47701) (lf 6626366559638566) (lf 47701) (lf 47701)) (lf 33484559065))) (node (node (node (lf 99987) (lf 199957) (lf 99987) (lf 99987)) (node (lf 14103628297) (lf 8948807059921936) (lf 14103628297) (lf 14103628297)) (node (lf 60657287) (lf 15346766466084) (lf 60657287) (lf 60657287)) (node (lf 6489413298764681256) (lf 9023579756747836) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 104075) (lf 217441) (lf 104075) (lf 104075)) (node (lf 29655599) (lf 14177439071260) (lf 29655599) (lf 29655599)) (node (lf 8389164252632262) (lf 8314800089090056) (lf 8389164252632262) (lf 8389164252632262)) (lf 32409245391)) (node (node (lf 11416121877) (lf 21918923804) (lf 11416121877) (lf 11416121877)) (node (lf 8470160935) (lf 27681397788) (lf 8470160935) (lf 8470160935)) (node (lf 111303) (lf 8597925945964564) (lf 111303) (lf 111303)) (lf 16808995381)) (node (node (lf 15889) (lf 27431573568) (lf 15889) (lf 15889)) (node (lf 17062723127) (lf 17065816682542) (lf 17062723127) (lf 17062723127)) (node (lf 66129) (lf 8177090283216934) (lf 66129) (lf 66129)) (lf 17346910781))) (node (node (node (lf 43330181) (lf 199979) (lf 43330181) (lf 43330181)) (node (lf 61693611) (lf 10878086297624) (lf 61693611) (lf 61693611)) (node (lf 31325523593) (lf 28364533802) (lf 31325523593) (lf 31325523593)) (node (lf 8742248285587624) (lf 9023998516062316) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 10615537167) (lf 209263) (lf 10615537167) (lf 10615537167)) (node (lf 24609384083) (lf 17477328719900) (lf 24609384083) (lf 24609384083)) (node (lf 21273105) (lf 17610473238536) (lf 21273105) (lf 21273105)) (lf 8953355324464302)) (node (node (lf 7471476828873860) (lf 27431573532) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8739122729) (lf 12390729017374) (lf 8739122729) (lf 8739122729)) (node (lf 45641) (lf 8386134664569892) (lf 45641) (lf 45641)) (lf 8742593090398388)) (node (node (lf 85667) (lf 26894727240) (lf 85667) (lf 85667)) (node (lf 66944671) (lf 14595394670656) (lf 66944671) (lf 66944671)) (node (lf 120515) (lf 8317828309491754) (lf 120515) (lf 120515)) (lf 34290392767))) (node (node (node (lf 70153) (lf 205119) (lf 70153) (lf 70153)) (node (lf 12340751) (lf 7188490004479000) (lf 12340751) (lf 12340751)) (node (lf 54368971) (lf 14526165583932) (lf 54368971) (lf 54368971)) (lf 61707947)) (node (node (lf 27829018251) (lf 213919) (lf 27829018251) (lf 27829018251)) (node (lf 7126927893) (lf 14592710305820) (lf 7126927893) (lf 7126927893)) (node (lf 14390073069712) (lf 9021511193108488) (lf 14390073069712) (lf 14390073069712)) (lf 29676113)) (node (node (lf 6564361) (lf 21918941214) (lf 6564361) (lf 6564361)) (node (lf 5622748059043647512) (lf 11979770059816) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 12182188888462362) (lf 9020140561659940) (lf 12182188888462362) (lf 12182188888462362)) (lf 8953906156129462)) (node (node (lf 5299825134215644166) (lf 10464695169040) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 33337) (lf 17070915889216) (lf 33337) (lf 33337)) (node (lf 26511909) (lf 13494268229688) (lf 26511909) (lf 26511909)) (lf 17346916977)))) (node (node (node (node (lf 4650039322884967428) (lf 207763) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 14103629349) (lf 11564216242192) (lf 14103629349) (lf 14103629349)) (node (lf 30791797381) (lf 17488066181240) (lf 30791797381) (lf 30791797381)) (node (lf 64868007) (lf 9020693538703420) (lf 64868007) (lf 64868007))) (node (node (lf 27022140041) (lf 214357) (lf 27022140041) (lf 27022140041)) (node (lf 16380782793894) (lf 16513104904216) (lf 16380782793894) (lf 16380782793894)) (node (lf 62233285) (lf 17624993693812) (lf 62233285) (lf 62233285)) (lf 17075330663)) (node (node (lf 54862479) (lf 21917349912) (lf 54862479) (lf 54862479)) (node (lf 32932981413) (lf 14183076237340) (lf 32932981413) (lf 32932981413)) (node (lf 7755433910044820) (lf 9018489146722324) (lf 7755433910044820) (lf 7755433910044820)) (lf 30729779)) (node (node (lf 8140303) (lf 26218133550) (lf 8140303) (lf 8140303)) (node (lf 17205417301146) (lf 8953895522463784) (lf 17205417301146) (lf 17205417301146)) (node (lf 24422989) (lf 16240104992806) (lf 24422989) (lf 24422989)) (lf 17625670871256))) (node (node (node (lf 9703941) (lf 205089) (lf 9703941) (lf 9703941)) (node (lf 14107824649) (lf 13763241607184) (lf 14107824649) (lf 14107824649)) (node (lf 9816541705) (lf 14525085546532) (lf 9816541705) (lf 9816541705)) (node (lf 33481412297) (lf 9023443391535172) (lf 33481412297) (lf 33481412297))) (node (node (lf 53813899) (lf 207203) (lf 53813899) (lf 53813899)) (node (lf 57897) (lf 21238922268) (lf 57897) (lf 57897)) (node (lf 8389164117101710) (lf 8174200038640648) (lf 8389164117101710) (lf 8389164117101710)) (lf 32409243311)) (node (node (lf 4974933052512019460) (lf 23396637724) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25683644055) (lf 28486707228) (lf 25683644055) (lf 25683644055)) (node (lf 126675) (lf 11429459545124) (lf 126675) (lf 126675)) (lf 6705586425683814452)) (node (node (lf 14873) (lf 32241647651) (lf 14873) (lf 14873)) (node (lf 8470158879) (lf 17066620911668) (lf 8470158879) (lf 8470158879)) (node (lf 58983) (lf 16240641863722) (lf 58983) (lf 58983)) (lf 6849983639570135100))) (node (node (node (lf 10228231) (lf 207153) (lf 10228231) (lf 10228231)) (node (lf 55851) (lf 12527360030744) (lf 55851) (lf 55851)) (node (lf 31329723081) (lf 14525355555882) (lf 31329723081) (lf 31329723081)) (lf 8742248285049000)) (node (node (lf 4866635143709728262) (lf 200053) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 32662447763) (lf 13767268129820) (lf 32662447763) (lf 32662447763)) (node (lf 6056784125626454032) (lf 8175711867140104) (lf 6056784125626454032) (lf 6056784125626454032)) (lf 15195757161)) (node (node (lf 14430743) (lf 28505319452) (lf 14430743) (lf 14430743)) (node (lf 16255315497) (lf 14039999610910) (lf 16255315497) (lf 16255315497)) (node (lf 31765017) (lf 15964957601828) (lf 31765017) (lf 31765017)) (lf 33354359)) (node (node (lf 5263726380768838660) (lf 27431598156) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17480430476446) (lf 17481623703616) (lf 17480430476446) (lf 17480430476446)) (node (lf 100003) (lf 9023439901874218) (lf 100003) (lf 100003)) (lf 9024755801373886))) (node (node (node (lf 4758337233296296964) (lf 204101) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 29122063) (lf 11565289984024) (lf 29122063) (lf 29122063)) (node (lf 54367883) (lf 15972898492476) (lf 54367883) (lf 54367883)) (lf 16806894157)) (node (node (lf 27829026447) (lf 211867) (lf 27829026447) (lf 27829026447)) (node (lf 15719494197) (lf 13768341875740) (lf 15719494197) (lf 15719494197)) (node (lf 43603) (lf 9018488341415950) (lf 43603) (lf 43603)) (lf 34557255405)) (node (node (lf 20574972553) (lf 17068644167710) (lf 20574972553) (lf 20574972553)) (node (lf 50166451) (lf 12529510149160) (lf 50166451) (lf 50166451)) (node (lf 128733) (lf 8176265381054500) (lf 128733) (lf 128733)) (lf 16271069753)) (node (node (lf 31050257063) (lf 10877012555792) (lf 31050257063) (lf 31050257063)) (node (lf 101059) (lf 32244817984) (lf 101059) (lf 101059)) (node (lf 61196965) (lf 16380497262648) (lf 61196965) (lf 61196965)) (lf 17346912833)))) (node (node (node (node (lf 83589) (lf 201993) (lf 83589) (lf 83589)) (node (lf 7661178377) (lf 11564231970832) (lf 7661178377) (lf 7661178377)) (node (lf 8036632797480068) (lf 14525078206472) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 16270021193) (lf 9021518172430396) (lf 16270021193) (lf 16270021193))) (node (node (lf 7048438653193348) (lf 213335) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 24105) (lf 8740313239693336) (lf 24105) (lf 24105)) (node (lf 14919441935) (lf 7328538151626760) (lf 14919441935) (lf 14919441935)) (lf 17074804303)) (node (node (lf 13380115) (lf 13424765463576) (lf 13380115) (lf 13380115)) (node (lf 16792832795812) (lf 26876088348) (lf 16792832795812) (lf 16792832795812)) (node (lf 45651) (lf 8315214016566292) (lf 45651) (lf 45651)) (lf 65924851)) (node (node (lf 15277104901262) (lf 13770115551286) (lf 15277104901262) (lf 15277104901262)) (node (lf 32801341) (lf 14042147094574) (lf 32801341) (lf 32801341)) (node (lf 24418845) (lf 6909078489036838) (lf 24418845) (lf 24418845)) (lf 33356411))) (node (node (node (lf 18106885) (lf 207141) (lf 18106885) (lf 18106885)) (node (lf 31317117577) (lf 16512031162384) (lf 31317117577) (lf 31317117577)) (node (lf 11964549641) (lf 16246159497252) (lf 11964549641) (lf 11964549641)) (node (lf 32407669417) (lf 8600957656027216) (lf 32407669417) (lf 32407669417))) (node (node (lf 27418236036) (lf 202089) (lf 27418236036) (lf 27418236036)) (node (lf 29655593) (lf 12529507520540) (lf 29655593) (lf 29655593)) (node (lf 15187877453) (lf 7330049980126216) (lf 15187877453) (lf 15187877453)) (lf 34288293583)) (node (node (lf 28635900563) (lf 26220194844) (lf 28635900563) (lf 28635900563)) (node (lf 16930540709014) (lf 17486992433180) (lf 16930540709014) (lf 16930540709014)) (node (lf 114327) (lf 11704337454116) (lf 114327) (lf 114327)) (lf 32947153589)) (node (node (lf 33305) (lf 33328787520) (lf 33305) (lf 33305)) (node (lf 11193036840655902) (lf 14043220836406) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 124645) (lf 8316453919946794) (lf 124645) (lf 124645)) (lf 17347436095))) (node (node (node (lf 43848327) (lf 212277) (lf 43848327) (lf 43848327)) (node (lf 55845) (lf 14176633763864) (lf 55845) (lf 55845)) (node (lf 7614145052117128) (lf 16246161070122) (lf 7614145052117128) (lf 7614145052117128)) (lf 62773995)) (node (node (lf 21378702983) (lf 213369) (lf 21378702983) (lf 21378702983)) (node (lf 92725) (lf 16516057685020) (lf 92725) (lf 92725)) (node (lf 32401366729) (lf 9020136803563528) (lf 32401366729) (lf 32401366729)) (lf 29679209)) (node (node (lf 40185479) (lf 33337176092) (lf 40185479) (lf 40185479)) (node (lf 16257413685) (lf 17063668121630) (lf 16257413685) (lf 16257413685)) (node (lf 65385161) (lf 17614231334948) (lf 65385161) (lf 65385161)) (lf 66974455)) (node (node (lf 15692244011682) (lf 17483252431956) (lf 15692244011682) (lf 15692244011682)) (node (lf 17071673) (lf 27412961344) (lf 17071673) (lf 17071673)) (node (lf 30724709) (lf 16791473516594) (lf 30724709) (lf 30724709)) (lf 17347443313))) (node (node (node (lf 22720877191) (lf 216393) (lf 22720877191) (lf 22720877191)) (node (lf 14910508559) (lf 8456226920750104) (lf 14910508559) (lf 14910508559)) (node (lf 11687544482993220) (lf 16795921606716) (lf 11687544482993220) (lf 11687544482993220)) (lf 32823885)) (node (node (lf 7259959083474570) (lf 219519) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8201194005) (lf 16517131430940) (lf 8201194005) (lf 8201194005)) (node (lf 108179) (lf 17611278544910) (lf 108179) (lf 108179)) (lf 34557255377)) (node (node (lf 14863981684872) (lf 22591340584) (lf 14863981684872) (lf 14863981684872)) (node (lf 65895083) (lf 14591099699240) (lf 65895083) (lf 65895083)) (node (lf 114331) (lf 8317827504185380) (lf 114331) (lf 114331)) (lf 6777925770117427256)) (node (node (lf 24607805063) (lf 12526286288912) (lf 24607805063) (lf 24607805063)) (node (lf 11428729413) (lf 34124396608) (lf 11428729413) (lf 11428729413)) (node (lf 64342725) (lf 16799258171448) (lf 64342725) (lf 64342725)) (lf 33874497)))) (node (node (node (node (lf 99975) (lf 197903) (lf 99975) (lf 99975)) (node (lf 10766857) (lf 7259957187075088) (lf 10766857) (lf 10766857)) (node (lf 60658375) (lf 14522663851022) (lf 60658375) (lf 60658375)) (node (lf 6489413298765219880) (lf 9023167439884348) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 11279883) (lf 207763) (lf 11279883) (lf 11279883)) (node (lf 17063465) (lf 12528165338140) (lf 17063465) (lf 17063465)) (node (lf 11759150178274318) (lf 6625950216243208) (lf 11759150178274318) (lf 11759150178274318)) (lf 6597218146260130862)) (node (node (lf 47003283) (lf 14044985595928) (lf 47003283) (lf 47003283)) (node (lf 7664854567) (lf 17482160576540) (lf 7664854567) (lf 7664854567)) (node (lf 60999) (lf 12939141607444) (lf 60999) (lf 60999)) (lf 16807945813)) (node (node (lf 7824008685366414) (lf 17480967322678) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 32799261) (lf 17065815605294) (lf 32799261) (lf 32799261)) (node (lf 114383) (lf 8386822127777830) (lf 114383) (lf 114383)) (lf 128755))) (node (node (node (lf 51712645) (lf 202023) (lf 51712645) (lf 51712645)) (node (lf 31182900360) (lf 8742236311314448) (lf 31182900360) (lf 31182900360)) (node (lf 5912387943877872708) (lf 14522670142502) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33483510441) (lf 9023582441102416) (lf 33483510441) (lf 33483510441))) (node (node (lf 73231) (lf 200045) (lf 73231) (lf 73231)) (node (lf 10774259140945442) (lf 14591099686940) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 29663823) (lf 7330599735944200) (lf 29663823) (lf 29663823)) (lf 34288279215)) (node (node (lf 28635900549) (lf 51150876) (lf 28635900549) (lf 28635900549)) (node (lf 8739122741) (lf 6415121812836382) (lf 8739122741) (lf 8739122741)) (node (lf 8670640303869078) (lf 8315216164049956) (lf 8670640303869078) (lf 8670640303869078)) (lf 32943483573)) (node (node (lf 20003) (lf 34134096960) (lf 20003) (lf 20003)) (node (lf 50163359) (lf 17066889347126) (lf 50163359) (lf 50163359)) (node (lf 124647) (lf 7331841249937450) (lf 124647) (lf 124647)) (lf 13449243307596862))) (node (node (node (lf 52240007) (lf 205113) (lf 52240007) (lf 52240007)) (node (lf 16539179) (lf 20433614872) (lf 16539179) (lf 16539179)) (node (lf 8177645701662856) (lf 29979867192) (lf 8177645701662856) (lf 8177645701662856)) (lf 65920747)) (node (node (lf 27824824975) (lf 199555) (lf 27824824975) (lf 27824824975)) (node (lf 15718443571) (lf 12531118139420) (lf 15718443571) (lf 15718443571)) (node (lf 28105347729) (lf 8177086256685064) (lf 28105347729) (lf 28105347729)) (lf 29678185)) (node (node (lf 41758343) (lf 34142485532) (lf 41758343) (lf 41758343)) (node (lf 8739115545) (lf 11979754331176) (lf 8739115545) (lf 8739115545)) (node (lf 47691) (lf 8175715625236516) (lf 47691) (lf 47691)) (lf 64874167)) (node (node (lf 85543) (lf 17487010528368) (lf 85543) (lf 85543)) (node (lf 17070649) (lf 17070110579776) (lf 17070649) (lf 17070649)) (node (lf 28625477) (lf 8597929972496434) (lf 28625477) (lf 28625477)) (lf 33881721))) (node (node (node (lf 27022135943) (lf 216397) (lf 27022135943) (lf 27022135943)) (node (lf 25681548943) (lf 7471476811786264) (lf 25681548943) (lf 25681548943)) (node (lf 31863445189) (lf 17622165946428) (lf 31863445189) (lf 31863445189)) (lf 16524545476812)) (node (node (lf 4464137) (lf 13421542128656) (lf 4464137) (lf 4464137)) (node (lf 5552520258781464596) (lf 27400372252) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 6128138514200037396) (lf 8316450161850382) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34557252305)) (node (node (lf 7616011) (lf 17480963652648) (lf 7616011) (lf 7616011)) (node (lf 65896107) (lf 17477328732200) (lf 65896107) (lf 65896107)) (node (lf 128715) (lf 8601226628356132) (lf 128715) (lf 128715)) (lf 33485089513)) (node (node (lf 8104935923207842) (lf 16512031143952) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 5840189336935760900) (lf 17069306343496) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27577895) (lf 8316593774820412) (lf 27577895) (lf 27577895)) (lf 34560667888))))) (node (node (node (node (node (lf 17925) (lf 204035) (lf 17925) (lf 17925)) (node (lf 10767909) (lf 10877037198352) (lf 10767909) (lf 10767909)) (node (lf 30791801541) (lf 17074675052656) (lf 30791801541) (lf 30791801541)) (node (lf 61197991) (lf 8317006091683900) (lf 61197991) (lf 61197991))) (node (node (lf 27017941637) (lf 206161) (lf 27017941637) (lf 27017941637)) (node (lf 32123997839) (lf 14039194304536) (lf 32123997839) (lf 32123997839)) (node (lf 58041037) (lf 16799286225004) (lf 58041037) (lf 58041037)) (lf 32274499788)) (node (node (lf 21242377) (lf 14044983498768) (lf 21242377) (lf 21242377)) (node (lf 32930883237) (lf 32538652) (lf 32930883237) (lf 32930883237)) (node (lf 32941386389) (lf 11289873106964) (lf 32941386389) (lf 32941386389)) (lf 17624595026128)) (node (node (lf 79499) (lf 14044991363118) (lf 79499) (lf 79499)) (node (lf 17205419926682) (lf 8742239532539944) (lf 17205419926682) (lf 17205419926682)) (node (lf 47693) (lf 6626916315456550) (lf 47693) (lf 47693)) (lf 34559349465))) (node (node (node (lf 6836920372497540) (lf 205077) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14963209) (lf 12388849969168) (lf 14963209) (lf 14963209)) (node (lf 8106588688450694) (lf 14522669618212) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33483510503) (lf 9023992073611324) (lf 33483510503) (lf 33483510503))) (node (node (lf 44899979) (lf 218465) (lf 44899979) (lf 44899979)) (node (lf 29646353) (lf 14589757504540) (lf 29646353) (lf 29646353)) (node (lf 7825252091006094) (lf 9018487536109576) (lf 7825252091006094) (lf 7825252091006094)) (lf 32409245359)) (node (node (lf 11422413333) (lf 26213891100) (lf 11422413333) (lf 11422413333)) (node (lf 15988452903) (lf 17482429013020) (lf 15988452903) (lf 15988452903)) (node (lf 126681) (lf 9020138414176276) (lf 126681) (lf 126681)) (lf 16271059509)) (node (node (lf 33311) (lf 27691621440) (lf 33311) (lf 33311)) (node (lf 8740691487) (lf 17478134069294) (lf 8740691487) (lf 8740691487)) (node (lf 24206459842640) (lf 8390120662685734) (lf 24206459842640) (lf 24206459842640)) (lf 16807942717))) (node (node (node (lf 51718789) (lf 198961) (lf 51718789) (lf 51718789)) (node (lf 16103756350602) (lf 11565283686424) (lf 16103756350602) (lf 16103756350602)) (node (lf 31327621829) (lf 29975146538) (lf 31327621829) (lf 31327621829)) (node (lf 8460291869348008) (lf 9023998784497774) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 4865508142411944966) (lf 216433) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 32662973107) (lf 12392873352220) (lf 32662973107) (lf 32662973107)) (node (lf 29663817) (lf 6697968228399112) (lf 29663817) (lf 29663817)) (lf 8953355323415726)) (node (node (lf 14592727393412) (lf 27691621404) (lf 14592727393412) (lf 14592727393412)) (node (lf 8739122713) (lf 8456640042919966) (lf 8739122713) (lf 8739122713)) (node (lf 62041) (lf 8597240898675748) (lf 62041) (lf 62041)) (lf 16868812368052)) (node (node (lf 87715) (lf 17481641819208) (lf 87715) (lf 87715)) (node (lf 34275684015) (lf 16519547359296) (lf 34275684015) (lf 34275684015)) (node (lf 120483) (lf 9021515756511274) (lf 120483) (lf 120483)) (lf 9024756340350174))) (node (node (node (lf 9808650761) (lf 209815) (lf 9808650761) (lf 9808650761)) (node (lf 29122087) (lf 10878110940184) (lf 29122087) (lf 29122087)) (node (lf 61709003) (lf 15350799304764) (lf 61709003) (lf 61709003)) (lf 8812479994762410)) (node (node (lf 23529856647) (lf 215421) (lf 23529856647) (lf 23529856647)) (node (lf 15717393957) (lf 16516862994460) (lf 15717393957) (lf 15717393957)) (node (lf 16520780028048) (lf 9023435338471432) (lf 16520780028048) (lf 16520780028048)) (lf 33874513)) (node (node (lf 14955029) (lf 21223997470) (lf 14955029) (lf 14955029)) (node (lf 5624718865320142888) (lf 8948810281147432) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 114397) (lf 8316590553594916) (lf 114397) (lf 114397)) (lf 127609)) (node (node (lf 5299825683971458054) (lf 5569595485728784) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33849913) (lf 28486707264) (lf 33849913) (lf 33849913)) (node (lf 62247653) (lf 14318905096248) (lf 62247653) (lf 62247653)) (lf 33880697)))) (node (node (node (node (lf 69253) (lf 209815) (lf 69253) (lf 69253)) (node (lf 14963239) (lf 7048438636105744) (lf 14963239) (lf 14963239)) (node (lf 7473132551373956) (lf 15346490689544) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 60657319) (lf 8177093236006972) (lf 60657319) (lf 60657319))) (node (node (lf 27022144137) (lf 217429) (lf 27022144137) (lf 27022144137)) (node (lf 16378768215182) (lf 17062862815256) (lf 16378768215182) (lf 16378768215182)) (node (lf 62241485) (lf 6624438387743752) (lf 62241485) (lf 62241485)) (lf 17075330639)) (node (node (lf 28089589385) (lf 26212317208) (lf 28089589385) (lf 28089589385)) (node (lf 32932981397) (lf 14595394670620) (lf 32932981397) (lf 32932981397)) (node (lf 8600134121530516) (lf 6626089265810452) (lf 8600134121530516) (lf 8600134121530516)) (lf 64875251)) (node (node (lf 16530967) (lf 17480965225518) (lf 16530967) (lf 16530967)) (node (lf 96829) (lf 17477328762920) (lf 96829) (lf 96829)) (node (lf 32815701) (lf 16377544470566) (lf 32815701) (lf 32815701)) (lf 17144231350488))) (node (node (node (lf 18092549) (lf 198949) (lf 18092549) (lf 18092549)) (node (lf 22726658697) (lf 14038120562704) (lf 22726658697) (lf 22726658697)) (node (lf 14112034313) (lf 15349719267364) (lf 14112034313) (lf 14112034313)) (node (lf 33481412265) (lf 9023993147353156) (lf 33481412265) (lf 33481412265))) (node (node (lf 53813893) (lf 209251) (lf 53813893) (lf 53813893)) (node (lf 33297) (lf 17475986537500) (lf 33297) (lf 33297)) (node (lf 107089) (lf 9018624975064072) (lf 107089) (lf 107089)) (lf 34288819919)) (node (node (lf 4974933053049678340) (lf 26218093596) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 33201942183) (lf 17483234322460) (lf 33201942183) (lf 33201942183)) (node (lf 108183) (lf 6626091413294116) (lf 108183) (lf 108183)) (lf 6705727369733253172)) (node (node (lf 14865) (lf 32255041600) (lf 14865) (lf 14865)) (node (lf 17062194735) (lf 24191729716) (lf 17062194735) (lf 17062194735)) (node (lf 6381115388755739682) (lf 6909079025907754) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 6849983639568037948))) (node (node (node (lf 10231303) (lf 197939) (lf 10231303) (lf 10231303)) (node (lf 16012837) (lf 20417886232) (lf 16012837) (lf 16012837)) (node (lf 31327621769) (lf 14526160865322) (lf 31327621769) (lf 31327621769)) (lf 120427)) (node (node (lf 21378702987) (lf 205173) (lf 21378702987) (lf 21378702987)) (node (lf 48064147) (lf 14042147085340) (lf 48064147) (lf 48064147)) (node (lf 28105874121) (lf 8316449356544008) (lf 28105874121) (lf 28105874121)) (lf 15195757137)) (node (node (lf 14433815) (lf 32255041564) (lf 14433815) (lf 14433815)) (node (lf 16255315481) (lf 14177439088670) (lf 16255315481) (lf 16255315481)) (node (lf 56994505) (lf 16239836557348) (lf 56994505) (lf 56994505)) (lf 31780407)) (node (node (lf 24337795717) (lf 17482178690124) (lf 24337795717) (lf 24337795717)) (node (lf 8740698681) (lf 14183613110336) (lf 8740698681) (lf 8740698681)) (node (lf 8530729332999330) (lf 12943168139314) (lf 8530729332999330) (lf 8530729332999330)) (lf 8989227831901374))) (node (node (node (lf 4758337233298133510) (lf 206149) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 6319525391) (lf 7048439709847576) (lf 6319525391) (lf 6319525391)) (node (lf 105037) (lf 16243057796668) (lf 105037) (lf 105037)) (lf 32825965)) (node (node (lf 6132957785691270) (lf 213375) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 7664323093) (lf 14043220831260) (lf 7664323093) (lf 7664323093)) (node (lf 109267) (lf 6626088460504078) (lf 109267) (lf 109267)) (lf 32409246417)) (node (node (lf 20574709896) (lf 21918971934) (lf 20574709896) (lf 20574709896)) (node (lf 50166443) (lf 8738253802859560) (lf 50166443) (lf 50166443)) (node (lf 113307) (lf 8317002870458404) (lf 113307) (lf 113307)) (lf 17345860153)) (node (node (lf 24606232199) (lf 11564209944592) (lf 24606232199) (lf 24606232199)) (node (lf 102083) (lf 17486992433216) (lf 102083) (lf 102083)) (node (lf 64346853) (lf 16792815695928) (lf 64346853) (lf 64346853)) (lf 33880641)))) (node (node (node (node (lf 99973) (lf 204041) (lf 99973) (lf 99973)) (node (lf 14107824679) (lf 8948394743058448) (lf 14107824679) (lf 14107824679)) (node (lf 101959) (lf 15349711927304) (lf 101959) (lf 101959)) (node (lf 16270021161) (lf 8319479992864828) (lf 16270021161) (lf 16270021161))) (node (node (lf 7048439726935172) (lf 214359) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 33327) (lf 11566088993820) (lf 33327) (lf 33327)) (node (lf 11759150178276422) (lf 5851894024521736) (lf 11759150178276422) (lf 11759150178276422)) (lf 17074802255)) (node (node (lf 39660179) (lf 21917368344) (lf 39660179) (lf 39660179)) (node (lf 16792832788628) (lf 17481623703580) (lf 16792832788628) (lf 16792832788628)) (node (lf 45639) (lf 12251945788436) (lf 45639) (lf 45639)) (lf 8813030826419378)) (node (node (lf 15281266963606) (lf 14044993460278) (lf 15281266963606) (lf 15281266963606)) (node (lf 16017949) (lf 14179586572334) (lf 16017949) (lf 16017949)) (node (lf 32815645) (lf 7331290957248550) (lf 32815645) (lf 32815645)) (lf 66975475))) (node (node (node (lf 70277) (lf 208165) (lf 70277) (lf 70277)) (node (lf 22726396040) (lf 17061789073424) (lf 22726396040) (lf 22726396040)) (node (lf 14112033289) (lf 16247770109988) (lf 14112033289) (lf 14112033289)) (node (lf 33481411273) (lf 8390126299830352) (lf 33481411273) (lf 33481411273))) (node (node (lf 53551242) (lf 204137) (lf 53551242) (lf 53551242)) (node (lf 29655569) (lf 22565376028) (lf 29655569) (lf 29655569)) (node (lf 10892384785) (lf 8174474916549640) (lf 10892384785) (lf 10892384785)) (lf 34288293551)) (node (node (lf 24333593221) (lf 16795164) (lf 24333593221) (lf 24333593221)) (node (lf 16929599868054) (lf 33318563868) (lf 16929599868054) (lf 16929599868054)) (node (lf 126663) (lf 6626366291203108) (lf 126663) (lf 126663)) (lf 33484557013)) (node (node (lf 33297) (lf 33337176128) (lf 33297) (lf 33297)) (node (lf 11197297584794670) (lf 14180660314166) (lf 11197297584794670) (lf 11197297584794670)) (node (lf 117443) (lf 8386822664648746) (lf 117443) (lf 117443)) (lf 13449243308649582))) (node (node (node (lf 52236935) (lf 210231) (lf 52236935) (lf 52236935)) (node (lf 55869) (lf 14588952197144) (lf 55869) (lf 55869)) (node (lf 8177095005538440) (lf 16383600024618) (lf 8177095005538440) (lf 8177095005538440)) (lf 65919723)) (node (node (lf 23526186631) (lf 214393) (lf 23526186631) (lf 23526186631)) (node (lf 8202250803) (lf 17065815596060) (lf 8202250803) (lf 8202250803)) (node (lf 28105872017) (lf 7331424369671176) (lf 28105872017) (lf 28105872017)) (lf 33874543)) (node (node (lf 48050839) (lf 42792988) (lf 48050839) (lf 48050839)) (node (lf 7664325145) (lf 21238939678) (lf 7664325145) (lf 7664325145)) (node (lf 56988313) (lf 6697971986495524) (lf 56988313) (lf 56988313)) (lf 65400551)) (node (node (lf 15690632610948) (lf 17074693664880) (lf 15690632610948) (lf 15690632610948)) (node (lf 17071673) (lf 17482160576576) (lf 17071673) (lf 17071673)) (node (lf 27576901) (lf 8175717504284722) (lf 27576901) (lf 27576901)) (lf 33881725))) (node (node (node (lf 27015844487) (lf 211277) (lf 27015844487) (lf 27015844487)) (node (lf 25681548967) (lf 6415945641256984) (lf 25681548967) (lf 25681548967)) (node (lf 11688645606021706) (lf 16797532219452) (lf 11688645606021706) (lf 11688645606021706)) (lf 6561611630829422668)) (node (node (lf 7259959083474566) (lf 13420736819216) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 15719492133) (lf 17066889341980) (lf 15719492133) (lf 15719492133)) (node (lf 109141) (lf 6909075267811342) (lf 109141) (lf 109141)) (lf 34557254377)) (node (node (lf 29031214216) (lf 26216529960) (lf 29031214216) (lf 29031214216)) (node (lf 50161323) (lf 16515252387880) (lf 50161323) (lf 50161323)) (node (lf 108235) (lf 9021514951204900) (lf 108235) (lf 108235)) (lf 6777925770114281528)) (node (node (lf 31052357287) (lf 19344144400) (lf 31052357287) (lf 31052357287)) (node (lf 10353936901) (lf 7262026287585352) (lf 10353936901) (lf 10353936901)) (node (lf 64342693) (lf 6909218880781372) (lf 64342693) (lf 64342693)) (lf 34560930545)))) (node (node (node (node (lf 75403) (lf 203023) (lf 75403) (lf 75403)) (node (lf 27546149) (lf 8456225847008272) (lf 27546149) (lf 27546149)) (node (lf 52792967) (lf 14525079779342) (lf 52792967) (lf 52792967)) (node (lf 6489131342348980264) (lf 8390123615475772) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 73355) (lf 211297) (lf 73355) (lf 73355)) (node (lf 12341777) (lf 21223193628) (lf 12341777) (lf 12341777)) (node (lf 32132931275) (lf 6907425195051016) (lf 32132931275) (lf 32132931275)) (lf 6597710796860988462)) (node (node (lf 7400970914441363) (lf 16518886776856) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8470687271) (lf 14596199980060) (lf 8470687271) (lf 8470687271)) (node (lf 12041175985327126) (lf 16787446984724) (lf 12041175985327126) (lf 12041175985327126)) (lf 16807945781)) (node (node (lf 8141337) (lf 26886312000) (lf 8141337) (lf 8141337)) (node (lf 96948) (lf 23386423342) (lf 96948) (lf 96948)) (node (lf 130783) (lf 8597928361883686) (lf 130783) (lf 130783)) (lf 128747))) (node (node (node (lf 76421) (lf 204071) (lf 76421) (lf 76421)) (node (lf 31182899336) (lf 16512034332688) (lf 31182899336) (lf 31182899336)) (node (lf 5912387943877872648) (lf 29974097958) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32407655081) (lf 8390129521055848) (lf 32407655081) (lf 32407655081))) (node (node (lf 4165213707) (lf 197999) (lf 4165213707) (lf 4165213707)) (node (lf 5516420680164066322) (lf 16515252375580) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 21274129) (lf 12937530994696) (lf 21274129) (lf 21274129)) (lf 8953355324476622)) (node (node (lf 12389946041476) (lf 26886311964) (lf 12389946041476) (lf 12389946041476)) (node (lf 7664855593) (lf 11566095290398) (lf 7664855593) (lf 7664855593)) (node (lf 45653) (lf 9018903611069476) (lf 45653) (lf 45653)) (lf 17075377129684)) (node (node (lf 22051) (lf 34142485568) (lf 22051) (lf 22051)) (node (lf 66944695) (lf 17479207780406) (lf 66944695) (lf 66944695)) (node (lf 118467) (lf 8176266186360874) (lf 118467) (lf 118467)) (lf 34560931567))) (node (node (node (lf 43855495) (lf 207161) (lf 43855495) (lf 43855495)) (node (lf 12342799) (lf 17475181230104) (lf 12342799) (lf 12342799)) (node (lf 104011) (lf 31197024312) (lf 104011) (lf 104011)) (lf 62772939)) (node (node (lf 27829019279) (lf 201607) (lf 27829019279) (lf 27829019279)) (node (lf 8201201189) (lf 24175994908) (lf 8201201189) (lf 8201201189)) (node (lf 32401365649) (lf 8317823746088968) (lf 32401365649) (lf 32401365649)) (lf 33874541)) (node (node (lf 48053911) (lf 11979107884062) (lf 48053911) (lf 48053911)) (node (lf 16257413673) (lf 7259960408300584) (lf 16257413673) (lf 16257413673)) (node (lf 63069) (lf 8316453114640420) (lf 63069) (lf 63069)) (lf 66973415)) (node (node (lf 7394316839) (lf 33337178232) (lf 7394316839) (lf 7394316839)) (node (lf 17070649) (lf 27681397824) (lf 17070649) (lf 17070649)) (node (lf 28625445) (lf 9020142440708146) (lf 28625445) (lf 28625445)) (lf 17347441217))) (node (node (node (lf 20573393541) (lf 210255) (lf 20573393541) (lf 20573393541)) (node (lf 32128196267) (lf 8738114216421400) (lf 32128196267) (lf 32128196267)) (node (lf 53843653) (lf 14526166108222) (lf 53843653) (lf 53843653)) (lf 32274502884)) (node (node (lf 4464137) (lf 11566787350544) (lf 4464137) (lf 4464137)) (node (lf 25414690469) (lf 27669331996) (lf 25414690469) (lf 25414690469)) (node (lf 6128983214411523092) (lf 8386818906552334) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 9023792654438608)) (node (node (lf 41760403) (lf 13424771230766) (lf 41760403) (lf 41760403)) (node (lf 47011483) (lf 8458015774642216) (lf 47011483) (lf 47011483)) (node (lf 104091) (lf 9023439096567844) (lf 104091) (lf 104091)) (lf 34559356649)) (node (node (lf 8104385361822854) (lf 17061789054992) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 28642218693) (lf 17481623730248) (lf 28642218693) (lf 28642218693)) (node (lf 29150759) (lf 8598068753628220) (lf 29150759) (lf 29150759)) (lf 67498224))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5d99c5743d83660c800e65084aa66f849265a84a66658cb61b986ea4298ba23425d0b01f8171738c14605859cb01f9c9605859c32f38c89460cbce340507b41e8f6a468918234d4f170038f1665046e30039942670996a1b884a666559833039981670c00e124994105dcbde342416f05b802205d59bb2aa8a7966ccab20ba59af3058cc27498405660c0b610159570d7949d648c35e523519b0d693dd45acaaa3208f1d437cb0672588fe05c50d344e90dd431dd5641750a7240891e2c150a320e88b5404c23601f827d403c9162c150073018b9d400c83e01347f71f589f21fd4f272a78a793c5c4366604e5703084011dac08e73846373c58a4e3c9457b42585774689169137ccaa33f42f30c3830a013425b13c80b61238b7610141830c2870d05fcbe633f400f660800e2f999be12b9996126996a2d9838605186de66b9d1a65e848e2fb99c62f699ba75a840a7508eda15e87aa18d9d35003dd6a1029d420e1825a665849612b996a66f80820518cb60ed848e12c82f266c800e1f584de6718622183992a660997a1ee838208a8e56655846213b84f213d99ba66b9922670863636a857642790a24299002401901242390c640385721da817e0608019395c38212c9d6a1029d4218e8576428900641d8e560f199ae2ff84fe67044df096999612b99be125996a66098320518cb60e1848e02083b675a840a7509836137900241c909e15e997a1c086fe16486ee66b8e5665583d601387e22c1891e3424e5712c837a18f83c60f08bfe02799c21409921343cdaa30e457b0e08e1a3438579137c7ba0518cb60e1808212384b275a840a423816207d85723658cfd003dd6a1029d42000800a003806664a862218299c665e99822f08e1a160909e4289002401916246590761378e563b699ba118995618e83c1137cf4633f99ca3658dda37b99c266e8eda74242f3020891a05c425b75b992a096805201999b213799be12682f265a44df246817607d84dd0bcd83260d81460bc8171343c63618e99ae13b9955096dd6e64a838634399be126996a02081460ed825a05c4bb73318b05096c5fe65e861a671998260c983609689f2434425b23799be2ed9d4260c98360969d72434d9b20bcc91623f82f1343dd6e64a9d420e180820ed861a17f99c665e998275d90d213788de24699b22f0825a75c44df75b992a02083860ed861a6719d7605c814604f996a6488d0e365861a67185fe65e8e1a6609d6a1029d423438d0a32a99c213799ba11e8baa3b68e5a743919a46f9165137c4be75a840a1188dee65599ca2ff87ce1379d477538571434c38602083b666085fe65e861a6719d6e64a81f615990d2237816a04f820264850d30209d7608a8e1a0e09d6a75090d2751900266e909e118857e18e995575dc9ee27c99b220ac7da2468829751ceda2ea8e1a75a840a750825a3969d7246699b2401891a4599d45434d0d275c99b2246817575cc7d62f089f21fe5d6f0e1808a18583b575ac38675a80820eb5d6b74899b21f59d422e88be62fb99be671849a12b996a6658082757814618585fe64a997a660817227c8066237825a1fe5d6746e909d758c7da20a519f0308a79436cc02323504f4369186467425b08a8e1a0e090d24369002404909e413919e15f8e5a1a78259757c38602083a5756c0b60ff5d5746e9071457c3860248bf20ec500b4029079407cb5e407915d750dd4265e9d56660505b4619059755c5aa0e185b616e992a671808a2fb83b5251c7de02e8946304884d750c5aa0e19d4264a808a0ed8be666f9d1b12684ae7469969754ccae32c8b05753d07246e908d752c3862fb8e260ed80261695d4774c88523115d4366085e667185aa74fc3862fb80820ed508b46f908974ec22a15d5d371b3909e46e90b574cc7da0248bf220850531f680922fc8825406d01a4145d2f32d8d0174ad1be4285d2700c848d748c3860248bf20eb5d1f0208161746c6e2665515740291562d75d170539d13330848d743c46218699ba6718daa2ea9d0b2fd8c39341cd062d98d0d137c37e02784de0f25d073008c8507bcbd632141eb07a803207b5d031af86921b094d573fc69a1b1950173ec09a2fe83c973dc47a11b8bda32150eb3058caa3644c9b46490e9325cc9a2d88c9572ecb3a72e5cf33308d8573bccc61235ceb3cf8f3a2e75ce772a833a22ec30201348af22e8a4a22b5ce31f68a122fa8829737ccbe32e8b05736caae0ba5cd72ab82ed734d142312d1ca4454c473128b523115ccf4729141732c8c223a5cc72368959730c2760ba5cbf2ce8836232899e2535cbb20d895572dcf363e55cb3232892172bc7825394d8f2cf8ec23cd8f9e1408711362cd8e2dd8d891c2cab20bb42f31b986ea2c142df0bc8a520b747071c28b021c15cab0ac82fe0ce5ca71438405728cbd23215c9f0c1832d2a6ca9a1a78ee9726cda63679c2d5d5dc9a5d5977a1a09759726d51e541867a53f57571a9868e5d55c97050814a2c15c9308d85a5) (ReplayFast.packedGroup 6 0xe09d39454c43273e49ff2a99cc10f0c37a0f0457f0e29ca5120c38215f43cb0de83c90f1c37a0f1437f0df84811fcc7d61fc47fb1f587f927dc9da27f439b27689f50ddc3760e64acb4548ac940ad1a240a50d746f90d5412d1be412506346f9061456d1be45e50fb46490f928fd1b228f513b46c91ad43cd1ca43c50ab47290a944bd1da44b50cf433918944dd0ce45d50e343390e1443d13a443504744e904540cd13a40c50cb46190c942ed18642e513346e917d430d1ba430503b46e90392d7d15a2d74acb44d8ac944bd1322b24a3f44b8a3d44ad12a28f5f3f2fe83cf0de83cd285ca9e2cc8a152a6ce9e2a65ec72ac9ec575cc06675c59830e29981756c38a75658330e39831752c60e7525cef0e39ced72dcb3e72d5cc72ce9cc50edc3860ed43b30e183b1209c7da2094e2f2798e2d08fc9ea08f43ab0e183a90ebc3860eb43a70e183a5100c38a10044070e284050ffc38a0ff43fb0e283f90fdc38a0fd4a272778a25286c9de2864a232778a21207c7da20748231f68821253cb3a253484f1f7884d123c38e12349532ce8951252cb3a25249572ce8955256cb3a2564f9f2cf8f9d3e3cb3e3e34f972cf8f95169c3921695c930e49c917cec2ae1c243372d083350cacb420ca432f2d0832d3e4cb3e3e44f9b2cf8f9979dc77a79d5de73ad9de572acb4272a5f370a882e17cccaaa31d8f1d0cecb420ce5f2f20e8a7971dc9863369c757cac83626b88b5239c8c22395f2706d9f230c187820cccb420cc5f1f78e8ee97c6c06e0485f1726e88a97c4ca760b95f0f3e88f663ca8ff63d68c7638c8f1d7c2c5e617d9a957c1cf1a3c88e627505f030b982ee0999e4d76bcb4276b5eff1f988a97bec88a29e51cf39491cd7bdc1160a99cd5473c9da2cb8736473512344891d17bccbda32351cf3d682524735eef3aa8f1a3c88e667505eeb06781aa0135ee727081160b89ee329c88b57b7c69a3a78ee97b6ce9a3e98f2a2cb873639291c63d65ed746a8ee179ac27679a5ed325c9eb177dc38677d50e746c90e57b3ceee46991d747691d63dc5ecb7468eed7b1ceb23c85ec30a98b4206d82260ca80e603f82fe22e5ebf1a68e9e3bb5ebb79382ed1b9cb421e486e57adc15e01349fb27689f97acc83221f50173aa8f19006c01a44e9015744c77e7445eaf2f38b9d7aac11627082251bacb3e1ba5ea72ab8116089813e05c808601f9ea322a9e9f29c82e1448d15244850ff47690fd7a6cc0235f5e9701b8161769c38e7694a371d79e81194ca3628c86517a4c9da2a182523938b2227f4a172778a1560dc9de60d518f464918d7a3ca5229d8f19744c5867444d8f3b08d8e778597b1e28b3e65e5e8b2d09979727cb427275e870a98b420ca82ee0b9819e0989e4d7a0c3be1945d1726a9cb9287c9de28751c73ba866719991c5363cf361df830679d87123639d1579fde523ba5e7b09e826a0135e772d082be0c1833979ccd623ff48872218a79199d1ca46a46631988a761995e6f77f8ee179ac2ae799caa60b95e632768e4627f5e5f06b82251bac77e1ba41eb25081e9796c77e7655e570459cd5794cc4a46a5e4f03f80e60135d7b2d09d79792ce9a7435e473ca9d8d790c06e05a50af47690ad78fcd6e78d5e3b76791a5449d1da4498a3d78dceb63af8b9d78cd1e6442d1924425e2f3928ee978aca862cb89da3918f5a0c489fd789cb421e29c9d287c2762875e2330a8eed783dcea7835e1f1d99db5786ca8a2638b4d785c1ba72f5e132798b05783c7761c387121689d89782cc0e3235e07725804d780c9b22555dff28e887d77eceb23c65df72f683a977cc5ee6a450b346c90b177bceae3a98b9d77acf323cb8b9d779c9e63cb8e2d778cb3e3cd878a3e75ddf2778b322875ddb2778a1d285c7fe2855dd72f38cfd774c9de285514f454914d773ccaa375918104dcb3e1e58d623e6413304c801e04d5d433189d4135dcd6e35d8b9d772ce6639c8b9d771c5861c15dc3161870d76fcd463548b9d76ecab20b95db73488f7576ccab274d5daf0c0819e0ca5d6b2aa8c763c8511775a911576ac2aa0135da732d848d768d13e767d1da4755d9b3ac82be765c58619a5d933a8874a3dc5d8f3a887623dc5d8b1228b9d19dc3ee19d5d873a8874a7435d8320d88b575fd1ca47151cf4739d7e27f511b4468f5a46c91cd753cab27535d7f46c911975ec77a0af9c9d743cf2a3ec9d0e3dc9d774719d6b47291dd753c2a60b95ccf73391c5750ceaa2cf8c4e2e78f323518f8d74dc2ae0b95d272778e6e7378b9d746d14e45491b5744c2ae3b08669743cfb2671cf2a3d6597b0a99c9d650ce7664acaa23c658372cc87fe286583305184f6744509f035907341c91ba4084f173078c1a29e4e573308d811bacf361b9cec23e446e32ea8ed230e45830e28c1e39541772e38b7602a83fd003c6e265e800e650837660c983612484aa129996a66f999632d81461b986ea4299d0a64a8062172822a3c59d0e0e6905e46e909e1608e1a)) (q (ReplayFast.packedGroup 6 0x2d362172a980fe09c82e1884ca8a2638291883cc723c7620b01e8bd62258821881ccb6880cbe634061ff020817187ed2a230a9281656d95a6a69a6210a9945656e1fa104844265661fb66184166c561f72148c8521ec98221e592f10f8426115992d69dda766d984926ae5a7712584a669d60bb330a0b987cc07204b61ef37599c16b3c04600b81716abe1ee6b384ae6ab61ef12984aa6fe61eb01da1e72f983ad83ac4f60fe43ab2fb83a93bbe0ea3bb61e303c804d877dc9685d8161876cbe60ea61d701f828d15fcc1615f61d3023804d873cf963e68ebe77a60e331fa0e1872cb0e2d361c72c389862d361c32c389822d361bf0219fc186ece3228561b7051816586cc08a0248a1986bcb7e2e28d8586acb6636161a71018ebe3058f9d040c1020208475856c9a285661a32a7a0e1867cc563568e0d866cd7a72d60c7831870d864ddd28649dd9865ddda7748236864c08e09f618f2708c7e22d5e3b3e98f2a3ba9e3a3db618b72aa1860ce91922bf8846253618729c82ba253a183236804d60dca9e60d617f2a788b585ec48e3308cb6382617701f80862865eeb8509ee985ccbce11d5eeb7ba88bb85083360cc82ba22e616f78d8f9985ac1a206b804d859c10203a804d858c08283d615f04f81e5856cd5e2328e0e2528c5631a8a6e829607777a9e3f3e49e3e3e550f726a8ed33578e0d21ec7ea20c8b0a81d9cca43d90f2439914221e8ed22d361572be8921854c3060cc614f2948a7222c614b26e88ad851c84606c894d845c11a84561430bf82b20cb613f0139e230bf9e2184eceea1998f6184dcc3e035a13340c91717d9c9c27d9612f0bf8b0584ac942273612723089357d5c2ba7d561233a78e9a57c611f01b9fa523ccb1a1fa88f1846ccea3d7611731f89c222b611312484aa1299b69843c08a842cbee0ed610706f8225840cf7a78e8eed83fcf7a83edda22d34883226888229e5df33028c0629e5bc32c289f56c1db066f09df26ef5bc317185ce6b25b076c19bc271342930a48b4d83dcbe60ed591b06e8329645d9163d3991983cc7ea27e512344899c57c7cf2a7c78f7183bceea83add1a2d35bc316f9bc1839ca863918b1e7f260e320d89aa22d60df0ab9cd5475cd623e64293475913d0a1c2920098285836dfea24e60d72aa8c7622960d33038405833c14e013425b0538259832c1da25660c70539ced830cf2a47360bf33084f6123417f32d817d82ec14612360b735989a225460b33589cb582bcd5e25260ab3009de9829ddea3e360a3053848d827c0820ed609b0f5846d825cbde32a8b9d824cf361c3608f1438d85822cf2a3a68f523b88d9a3db60873208f21820c48a1c4607f303801e100607b2f888210c0c302071832943ec84e29e48f30e690fa23c60772c69cca43e839981cc39a7948ee181bc29e7918ea228f91e181acb7a3a060673888e81818c2aa04a605f04f8161816c6863ba60573cd8f9d814ca6e22d604f20d8949812c2ae0bb604776b91ad74ecb327778a1a38c87e674e60432b188ed73cc50273c603f04582dd44bc8c244b603b021881d80dcab27c4a02580cc08680bcbea209602b20c9d25809cab2808cc7a3c8601f044847d7d6cb0a29f89821fa9f59806c1b2013601731e8635073c33a070c1c2073804d15fc0b615f601330d9ebd72cc9a272c600f3fb8eaa3c8600b04482dd801ceaa3e35e6f79b824203282dd800c1120bb5fff1688e2d7a7ca4a7a75ffb3a89f4d7fdcc722e75e6f439913a79b5ff32fc9d617fbca760bb5feb44291497f9c2a60bb5fe33098ee17f7ccaa3405fdb02a84717f5ca6e2565fd31e4832d7f3c7e623a5fcb79f89f57f1c0862085fc304f81697efca760cb5fbb3b087923e75fa702881253f2cfca3ca8e9a7e95fb71e29fb33cd8f917ebc91205a5fab3ca8f6d7e9cd1e3db5fa329b8f217e7c07e058458f3ae858e38b5f9b2b18f6d7e5c4861c44d4b20288a9235c8d635289497e4cf2a3a68f6d7e3c7022c1512b27688b622b882e1f9912a31283997e2c03e09f5f872f49ca27e0cb7a39f5f7f01b816a00c81257dec8362535f7720c89317dcc07a2075e6f3918c2a79b5f6f2f78cfd7dac8ce2c15f670468c7e08988ae0219f6304f81710adc2c20ad5cd30218171447dcd20e650fb43e911d7d7c93a78c8f757d6c9fa31291422d35f570ac804d7d4ce9a7d3cf2a3dc5f4b0c183297d1c8ca2524e9320c89393a1ce922da8e857d0c8c224c5f0b2c28fce3918b4e7c0dcd227d5e230ac823d2d7cfe2788401b0068b5d7bbcbd62085ee7051817174edd3a3b85e033368dd1750c0922fc83b574eca3a21e5d27230892d73fc5861985cfb232894d739ceb21015cc3348875e3de5ca732088ad66bc3a20e79d61476ceb23c751cb38c8f5146fc0ae29e51bb2039dd10adc2b601351b33989d2546bcaa67c051a32ac9eed464cb42739518b2ab9ee528dcea228d51873fb9d4117cc5f27c2517f2ce9e01096c38e096517b0e399ad45dc6be73f4383) (ReplayFast.packedGroup 6 0x3f3911b44689f58e3d1de75f8f518ded1de75f99c58dcc8a622a811a322630b26ea3098d9c7da2e48b6e2a98a1a77482763a05c677188da2719635f36089598d4cd26347931d8d2c9c28c263338539cd5899c34247d46f71bd8b054e4cec2899538767b84be6d753834e0896626093854e0d39225c93818c2c7da1f781162ab88a98bac9b28b753c38ba8fe63f193c18bad36e3ee937d8b7c7e21f7a0ad835c7da1f7a0d57fdcfc23fa8b9e3f89ff58afcab227887de3aca2670ab8a797fdd36e4df9bb62cf89e23aa87de2ac8a7a0a9a34d6edd2320d692796e9c2be19c5aa32aaa0856a2da8a6e99aa216f9bd96e9c5b216b9ac16a2da8a6e985d26ed43e319883de0f882f273a870d7ecc1a6236894d7c2cfee8015dc37f78cfa32b8f8d656ca7e2d3592f64b9959284ca122095da33ec9d91625c7867ec4f633179ff53d5cf562af8f6161bca8e7c245030538cc214058672d39da23dd585361998961299851619c4968e3584b00c8161607c01e00c81693d2e37a12984ae61b46071819dc23d2981e619a32a612581f1818f4a6074607181a26520ac0862f88829770cf4a8af985e12584ae6149dc261b62bf3d284a6124a37a6259dc30519da61dd9dc1635c34a4f5587761d84a663e58636359861642cd5a3538b9d3d2cf4a181a332181a2ea8d9834a8b74f4b1818a6a2918f4a8d283ad3d2ca662918be62fb8bda8af8f1a3d296f68c299098d2c08a8d262935a98342581531b8a496b14c5d3164c68b9d8cec60a1c362eb29a8a4680062db59f834653662d30b594d9643e2ea5c758c760398133eb9811181c6068ce58570519da51b7c3920e38715181c6061f498c5181c6062cf8ff22998a461b78f1e8e1a2d22998a6a612981e643a32a161877619a46df1818b3e3fc861a3c098668b446072cf8ff22918a668dc8f1e18686063fd847211fa3528b686de61562db2ba8ae61c698328b6822238163538dc8b3e3fc8a462998f1e186847211f80aa01b838a187a35229a8aea181823e39c8e763fd8a6237d882a22981268e7815a01383628d7639f2cf8ff22918a668dc8f1e39c8d0a32d9855454c37a454639b0f580c58e5c0aa04858d712998d58e4c222058638f124985d8e2c02a05c637b63984aa61758c3020a1e5623cb660eb58571f2988e124849a615a37a63058c71f298c58e1cbda8e0c0820eb637f031804d8dec61a2998b3e2918ff23fd8dee3c7637730383f9642d8c611499098dccb3e3fca36f31e8ff521eca9621e636b2f6846a8da62bf2998b3e291a2bd8dac0760eb632b119a3298d9cb4250283424fb63633f1981560bd82e10e985d8d7cb424878346493635b3058401609cdee670581f609844e10d981d609d85610e98258d5c89e04a635329a8a460b9634f4b4834249e634b0b9a3338cc83428d1c34652763432df83f2013633f30384018cec7c21f298b98cdc0aa028851d8cccb4254fa32f0d694c161fd6a21fa9695612e32e612843661f632f107840e615632b303a32702a84018c8c3425a1631f5aba31b0d0960d8c5d60e8c4c35a548630b2cfa30a3f9a30f3f198198c2cb3e5fa8fba5f8630730583f98c0c0b60fd62ff1658e2d770caea2b99dc18becfae5d05883617840e62062cb303a2c9643d8668be98661029856107844e612990e60762fb102840e10d843a61f990e60962f702a83fd8bcc0aa0fd59171838715643c0aa63bcc0e0ff4f4b3d298ee63e8f426394f4b6458f4a3d1990d8bbc60a1c562eb3eb8fba5c5571b3eb97198b9c85227150c7431a2a18b8ca8a5e2626729a8a46899a2de0d083460d2949e80093ed8b7ca6a2d08a4654f835a0d794c280094098b6c3620d38b428b5c36e4f662d32d0a2cf0d3a2c58b2c3fe00e8b9d8b1c36254b62c3026a2958afcf1e3fc62bb30583fd8adc63e0f162b302683cd8abcb3a2d0813e8ab627f13da27d8abc21689a62ab36aa2a72fd8c3d8a8c09e13aa2958a7cfae5f6629b0b580d18a5cbfe0f262930d096118a3cd967f7628b59f834a506433f502833e4fb62870d0967d8a0c22211f627f2ce8b3e3308c16364627b40a909589dc3ca89ccc3e89bd136421626b02881e1523d52e0d1948d899cb42898d67e0d0956d62fcc16756586761998be10f9855897cab23c8625b17585de6b1586710d845261962572aa8ab204b625305384f2123624f03080b6253608f32a8c1637789428234503140848d892d0e240d5a2f8929a2e17a9a81892c5c216f9a0d891cd323dd493320c897224c58033a68fb63db57f701b82167f057f35fd97f225c9801728cbd23008cc27288e622e757ef261897a26397ed5fdc96626097f571dcfd671d42db02982da87c4d57355884225262432cc88ca2688cf620389217d4cfa67d4623f2258bd601e882588eca7222282e123cca8223c62372f38bde3c462332a289722d3622f2a2a22b2c48b4d889d50a285950d888c0b6869621f25e8d1e8868f6e28c8a3a2d39fea24b621b47991ea442914e24b8a2e))) (q (q (ReplayFast.packedGroup 6 0xd38ece2a383422c4a34657e95be3928a0a3ff96062618b4e44f91424519d9e75f913a822a05a58486ea5754a0b3928aa649e92722c48a8e28295d63a7a05a1a1a0ee46989822599d9e57d95fe791811672e9611282d27a49c8b122a382ae8858a0a46d914e2d3895e260896657d95fe7aa811620d9fb206c8eeb7cd804d282caa64b8956e1ac82ae8858e4a49e92722778ee63baa4fe3098e9a57d961227081164628b3e22d88ae7cd883a40088062829dea7254c2f0d0a53a0d1834e52795fa5818a8e2c480e279a898655b95d62d38c2e3a7869a7b2653b0d0a5397a0c29e1d69e8194fc9c27a9653b0d1834e52795fa49c927a2a38b122a99e6a7af95d646991b6767914e7918b4e584898225995f657f811672edf3672e65372f88bde7746533392a0597afc0e279a827655b95d67af84e6309918a57d63ef01f82811fbcf2a3a6a3ed006c7ee006647729b8a4e31fa47573ec9a673e5fcf2309fcd8d1c34e8d1652f0d095f57a8cb7633f5e7f2ab8b122a3a0e679fa0ee09087e62579ea194ac9da3928b122a3a52993fc6b293f652b3a786860a7a05a83b9e7e469a5272159125798c9825e251177d491167986523453a231947cb8e33f59af0468c7e66ba115804d1d24539e192a5c0a201344e72a5a0110dfc4e60df63d30c2a3d1946c10a945c26e0b7603b242a039623c082051988e123480f39e880e289651339a8e2d943ca720bb650b154855e1589425941c0b6077650314e957d80ac96280a64ab35da4a91efc7be7435e632c79e6193fcc363b9614b1ff811685264fb1ff8a9e40080ee22a64f71ff88ad93cc8ca91c64ef0bc8b05939cb9e33c88ce1228ccd819ce862be8ada819880e93964eb2be8ada28587fe819a4e72f78921938cb1283bca8e83b64df358a4a9936cd7a92a64d72708e1172ec9c23579cba20d81a606c88aa202804d53bc6921aa86c253b5f432599f41934cd5e93264bb1aca4b9933c11e83864cb3b0877e81564c73a7a139800c83626ba001930de4e0b764bf0479cd981cca8681c64bb30b8ee592ddcea2c160b31e1a0b1400c7de40057531ad869e5d464b30f4a3f192bcbe22f388a592acec21e38f9d929cec21e391d5928c3d211b649f3598e05926cce223b64973b08f8d924cc7e381648f1249ac9922ce9e1a48ee9921cd6214764833918f5991fc3d611d647b2128c2171cc9ae72e418b25a818a71c647704688b591ccd5e906646f2e58e8181acb6281a646b6f785ea6a95a2f68b9a966e785ca68e64673058479918cf161004ecb2df8b923b2a3e1917cb6e2df8c85916c46e660847d8d7cb7e1f78b8a1f8a35d7f2ca867f25ff30249ff1915c13e07764532f3847d0fdc3f60fe80be3c5644f71084a66be5aff1299afd826c0ea8265eef2239eed798ca867984cb32f88cb233e644b2938a5219a43df2948a4e19ba3ba0f764472d98b863a06443028812190bcf2a90b643f2d98b8639f643b0fa867190dcbea758c08675864333b08f9990be38e7d463fb389a3f990ac8c22598d32909e21a3de6423259a1c9806c1a6806515f45788ad907cbee0ec641b26c8951905cbde39f5a7f6dd84a669f641335981be25443df0f7804d075c1d60135fdb7f6847d8e7c2ce8e75fdb7f68125903ce4644763e78f99b91902c9665ed64073ca8291900c8367ec605b3a7a0598ffc0aa04a511f26087ea4478b4d8fecbee3a063f70e18625849c7263928f5971ccd268495a5371c9a5227c9c55810cabe81063f31dd9cfd8fbcee21998f518facc5631a9de98f9db5a3b69b958f8c7de2788a798f7c98225996198f6c34e4935f372a982667cd59af66b847d8f5c34e49262d70d3a2d58f4c5928f163cf2908a5e0b863cb2d98b7632463c70a8823d8f0ca4229782e57c4ca4e7c4639b0aa80c520fc83e8e663bf858847d8eec3920e2866d8edc7ca1f09be16f1c7ca1ec87c26f1600322d88aa2f59d6179cc0a201b8129625c7866259e7281552674a5929a0134ef349a926601340e309da009037c0de00080e13b9cee628c8ef178ccf7a78ca1254b8c2ae80052df4b792e201363b30aa80f60b863431e09c9d7dec1be26b9f7983ccafe0ca4b1b2c6a0f14f3c34e0db93cd8b2c38a8b2621f3f0a21d78ece9a78e4b5f2a28b5d468cfee46857f30e2a3415fbd7ee5fc5cc33a89cc18ebc2b20ca625b179a25988eca4a88e63732cfa371656cb0a6564a132fa8a11768cf2a76861ef300a1ed83acc1683a61ff051a1fd7f4c2be7f4517b13d9179843c62284361831659de53dcce9a3dc4ebf2558952211a1810f8c5860e8839e0f84eb73af8eb677a9dbe3e54f272778f2579fce4679f83998eac97220c892d796cec279651c73a691c667163a70a982ee76b9e4d8e8c8c224c53bf4ef8fde3f3936d4efd3763f993bd8dcc9e21f78ab23aa8a796fac7da1f78b7e2db8a9e8dc5b8b6e284967085a9f6faa3a217685ee6a763a36f59c421789abd6fadbea6be85d2710511b39491198e7ca7e2c78e46) (ReplayFast.packedGroup 6 0x6ea5aa76a99ac616c9bdd6a9c5ae16f9aa597fdbd618e9bb197ec1b679d65f743f9d9e97365f3252895221181dd97bc0320ff65eb2ac8f19979c09e13283c9978da9a1099a59977cf1643e54ef53b975544bcb0e44b65db3a88fc60a465d708c827d3a3c9de2798e8d974c2a67d265cf24e893628e9f99972cd6695165c73cd8f8d970d5be0d0968996fc86e1fc5a3f07da551683da3a68f85ee6835e877a182fe8e95d0f3aa8fee809511b2c78e524468a327434ccb332848d828ccb682865bb5cf8fd65cd64ab0ab8eb28ee647777aa4a98f4cc6e3169de9602e3d23f18fde60263d35f38fae5f457ff5ff8fae3f797998c3e3d23f7a30d46ece6e2a891b920fc0fa20f5bc329f9bc18f1c30a8f15fff270a47532cceba7ff48fb23e8cb12c6ca822c65e730859e718eccaae8ec63af0bfa3ad822cfa682243e30e183e1877c9de87762133f0a211728c38e72861870aca18596dc60e3898e8d7e8ca4a7e8548396d8fc63fa948196dd4763f0946920ecc5a20e88a55ffd7963f197fd8c3e30e5f865b31e1a05596bcd627c256e734796e596ac3da11e65a732d8cfd968cbde3a3659f3ca8f5d966cc7a11f659727a89e61695e0b2f6846278265933fb86e9963cf2a3dd658b5f88fd65f5629f8a797ea3f597dd8a7cfc28a765873eb95218f4d7e63eb97e1606d47a3f5948528dc69628d58136068fd6604581b6038fc260646c78f486c65e363d3263a3d1960cf6211f657f3378f5d7c3dd6a2aa9f0d777caa2777657b31d88ad95dc76689165732f58e055d4d75253c86865405e0f1dda4f2783640326ba40195bc08286d64df3cda4dd95accea23b6567344a3a9958d45a5e1c97e5e16553954945a265978d957cc2a374655b710849a6dc655726489725186553264898e51a654f2c499c58f1c59e8f1654b3578ffd8fdc3928fd654706f89a6950c8ca2545e2f393a0591b7c6de1c4a05635da0b91aac6aa78b64732778b3a23289a2355a47194ac8122865cb32ce88ca2688d5672c8cf633c9e1182dc8ca82d41d70f68471072c1ca075652729b80c593cc3ee14964eb30f87f292ed0d6459499f232899e81364b71e19e3d91ce24292d5e132e79cea78460af23289a282b646f26ca0ad90ac836298640f31488ad7a4c30e2c15e533939e927948ee51b1c98e1b15e837a0a2318f4c97a5e161770d09271781ca5e0aa9e05852c84229e60df2c3a42981cc9869025fef0d095d57e5c2f27e5804d7bfc2a209882e17b3cd1e57f46771dd86757afdc9605c5e8328f91453adceb63e4578326389865e046c725c97b51adc6b653686b253c46b71ad86c65b45e7f0168bbe0dd4a130238a1153ac56214b94e9526c6921b0949979bca4e7fb5d3b433908571ace9a7b351a71aa86be1b094d145fc2628f4512b2aba17542bc4228b04e970e4838e1c14c9b05e8225298c1be359917d282cc9a452431f0d3a31a0d08a0a7b28a622a18b1e0d3831e5818e9657d898e786986e79b91453a5ca863918b1e26e81162aba0de575829e3a7912a3099e5681c8a727bf431f2829eca2988e4627b834e3b390ae57d9d3a3a195be94a95d60c78c3655b8112802824261b873e21c8732669431f26f8a863918b1e3a59e7e3b891a646d9d9e453a2320c795fe7d4a4d25844e973a58e9a5848f361df86ea3e78d5e37895fe25c9c6974ec9be49e92723918b1e74e95d60a78e9e79f8c2630d956e044a00a089847a946826205680b60135e7f2a189da3b8a07246991b6449914e2158b4d74eca863918b1e2769d3a74496123a68ee281c91a646d9d9e4539f522d3831e9495d3b49e8c2630d956e044a51a80292e211f8262056860a0f750af28289be7b2834e298811642b9cba57550af2ab8a863918b1e79f4a630d39eca29883425804a630d08ece2828a6242b8aa60d396062a38b127a0914644e90e67af95d63a795f630a898e2d79d3a1a1827656f4a6326e8a617afcaa679a92e256f956e392a4b97a0cb4e786895e29895f542bc3423b38a0a26f8a6293a8b328d989de0d392725758a8e2c48e9e57d90ae56f8e4a1a1a05a83b91a625c9d9e57fa40e2ce88ca3578f362c1a4727d1830e0c280ba29ca21601350af5758e9e2c48a8e0389ebe55b91a646d869a42b9d9e4539e82903a23256595fe06fa4f1298d83609c8276285a14a2988bd291b64eb0d082ae8858aa64b89e6a28289be3b38b328d989de0d3927256f956e2c48e4a29895f693f91b6453a23257f8b3a232a2423559cea2c1a1460bc4a632a98b3227798361ff811693a826622a8a62725900194ed1de3129d7e78a640f5759e4658463471ac9ed972ec2ae7954a0b0d3a53a0d18a0a9039cba0d38342580a3465818116261986e09082dd903ca0a0d39eca903a53a0d08b122a396028d195d639189c20458aae79fc29e3a7912a79f8c7e1a6956d903deca282834e903a53b0d095f9903c2ae0d39e560d0a3472c48a8e580a40e57d5ecb0d19cbb0d383425274c2f02d8401282cc2e)) (q (ReplayFast.packedGroup 6 0x9e1c36e4fd67832c592b19dfc3624ae677b0d8921d8dcc2a68dc60d7270a0d504dceaa3fb81359ddc3624a6535339da73d4a4d3520d892919dccaa6286673f2a9a73d981c46a98163e33ac8b420afa3e19dbcaf22b98a797b4ca8a7b4676b32da251350c3425ac4d3f5f08d265d04b5734f8b5635067670d794759d8e30e3f98fce5fa5ee37358aae7b865b72fba5b59d7c08a0eb675b09d98359d5c2026475e6709d9e657c7cfa67c75a3b044a0d1649e75668e82d664967570b382ca65f60d311ba0d211f67530a9a085836e23220ca0d99d3cd1e9a5674b25e8d1e99f674731e8e1199dc75e83760233aca021363de760c1a4ca3cd8d8e140a6761cf67432bf89219cfc276288657f01c859e95f5ddf09d9ddd9cec2a68d067370769f21931ca86391a4c59c2c79290c5f739c29f720b761b386ca109977c38a0e18471467d19e97767330d793f584bc9ea84b672f3ac8a799cacea697a67272c78a81184ce2618467230aa82ed9c7ceae3138f219c6ceae3a9a097384a0963834a370a68a359c5dd8a148667b1228719874c116795a67a0b782a287465bf017a5bd6c5c43e6c54a832a089f59c4da8265460ab3aaa66a82a8f919c3c50a8c1670b023881d91ccb3291c670726aa04d9c0cb7a32466ff2578e0d9becbce3758cfd2f1c5ba2f166f75b28fde5ae66df9b7975d7bbc90a7bb50df02190dd982cbd67f1627310c8bfa21b805e2eea2224548ce289c47f701987f508ac22a982519775591959bcc09a2fe84320f362771068bfa027a2759bbcbfa6de407b01ea0799bae4ba31166e7186a109821c1121c251132aa8eb28214b1b4448b197eedfd22c09fb99b8df5629e4653440910631290b219489f57d7cd327d7667f99f99599b7cfae3f797619b6cea27e666d73ee8a8e25ca6d624c90fe442913e4798b4e2af8f719b5ca8e3a68ac62ae82919b4ce9a7e65f1f3918e9a7c7611b2cb873a8465f9b88c8d3244f90fe7679f9a8ea511344490fe80a5f8f1bf9f8d9b3ceaa7ed5ddf39d9ddd9b2c7820cd5ddb79e9dd95ddcab27a1410b04282e957ad7760d895e968dc2a676b9a3679366c73f1875283766932aa8f21975cb0e259a69193ec15e26e983644a8232975815a93e9e799b0ca6e22a66bf2aa88b586fc90a86f66bb0e4838a19865bf2eba5bd840c3063cd878a1c45b7b0f2a26e30e596b6de886e65a4fbf1d48d323ef8e9a8404dff9a08dfd0cec7960768f9e2be8b022568a720ce4e4f3939fc9792cb1e3919e498dbd92a8db8f1d9adcfae51d66b30a8826276e658b9628fce3f897d99abc47e11e839e0f59f959aac3920e387199a9c2a60ca650b942a6a65bb856650666a7155855a51a53932cf93919a8c2aa46f646b2d89ea1781c38a0e3851d766c2a27815c9b1de9d9966ecc8e3228eb266e5b9f6e79c9a7078d9a7085b9f7099c3236d9c3d69be1126af849a69b4ed76e78ede3b59c356e7dc4e3b69c396a0c44210a9a5d683c91205b45f368385f291a45ef17b9a81171c5c66a345cf17385ba1789a85173da961739b9d457c9c231d915e64b669f379a6819a6c4ce34e669743f9d9e7498a3a3db5d1b3f08e9a746657f3ac86696d1c0f20f5a39a1498c1273d54672cb873a95f53f74fd946501cddb27ce80720a3590364083f66d15db73ca9db59a4cd32230a21a891668f1b98b027f4668b3d884717dadf6a2e75d973ac9d959a1c0c20ff66834618f2e7c253f70d893f599fe5f644f667b0aa80f67356677161871999cccf62e7666f2f3863544bc966872912e44f666b3aa8f99999cf861448d89998c4f23039d59413cbd62094e5b23888661fc4d9f27c87f64138e59266cd9e24a8999758cbd6758665f303a063160840202f8a79225c896818574b5d28fde3f397395d2d74a3f9973d431d0c60dd543b081892a50e665b7d28799995c162994c1420ca664f3f98eed992e64a0d383420d293ed992e64a0d8835e502664b8b5953d2f1ce1a12045f72f185f60188375991c0220eb66432ec8375982c63a982663f104837598ecb020ce66373eca59d98ccd5e78da0a5818cbd632450032ab900201380f622a5a93028a15d68dc21e686c2fe0ca58d70aa81aa0ca512b0458aae2cc87fe60d89ba44a88aa099815a40053cf0b9a0620b745eb0d785cb0d893d5095c22a09545c34f398d653045bf17285be68685c26a445bf17a85be68d45cb6b29a4e1729bbd98bd9aa21b9c1998acbea7f146131849c91989caaa275662309ba169987cb0a2c38b1658d570f5c38fe23f397115c3d70e3f59715986cfce3ee9675938cfce93866170e1838a11b661389e80dd3bbca8e3bb64e3392a4e1983c47e11c80aa101660b7559d668ac8b5a120624b2eb886e037a24a1fc5d1b2a38c2a7869d1a3b8660701da6032f683b18cec9ea277828d8adcba62fe887236d8c3d888cbae454a1a71fc90d641d5bdf0c18f3677885021c45bbb185a3396eae1a688882ba0ce4a1f2a98a1d6a9c41e8ad5a8f6a99a8e6ee85d2) (ReplayFast.packedGroup 6 0x2fe98b22148eda3104c3b277882a62a80862fe8db630f8c3a2148eda80b98b12efc9de2efa63e01a989e20a989b12a98a92efc9de0f3405327780520f3cbca2ef989e20a98a9014c3ce41f90ba41d90622968a5e0ee8672685989a18f841227789ea98f805201898421eb86ca0b182810f3ca5a29783ba19c9a16626863e10489de6819d664179a4a7cf83ce6298b5298f806a016989e88f9821692c4122778002026a63e99098222f298a688f989d685c5aa16ca5966215a07626863e1049a0613183c5681d89a18f84122d69a0662184820059a15681d89a18f84120e49a06685c4c60f05a07027809a60e98222a5c06e27889ea04f8a95678cbfe8a897fb74e8d395b5c92a8a89082411819159ec6be1a496793a3cbde3a34f8b1ae96d53a2cece3eea76117ccfde5fe45ef2ab811e76045e329b8f8a25245db3f1a761173c5f2176a25a68485e269245c717185ce6a345c717185ed1becbd23a245db17ca25a17485da68546f71be86f5401ceba40159bf08d828117ac36a17a836e4f259230c1a0914c1cb122a3a0fa4ee525f4c1836249758bf21b99bd522c13e086894202da79550ecf3692d542f13694394f4c05e88853c7017a249396cbba396511f2c3911d4f0ccaa9be47f72f087f54eecfa67e44ccb8d781e5055c15633251bb2cc91b94e7e2de079539b8ba81e54e5c4f27568b7689446df3cd86dd4e2de067834fd32c9a5691aacfd21aa53833e9a42d4d5cfd2849533b2a19e2d4cdcfae953532f046a18d469c0ea79746773b186751add1a61ad531f3ab8c0e897531301ba05d32ccf3a32c530f01b81468e4530b021882a246a17e81e52ff14398bd4becb3294a464b6e8864a6f952934a4840e107a5e14a4d29210d9b154a4da5a1149a61043caae04382e1466d19a0d99921466d19a4f452474919b4e13699e1491c4ce1329a0548fd42e3eb942948ed6ae48dd6a239196a948adeca48a953e0da948948ac3628cb4fdb3f6875276d433b35e8339489ca7e47341e74898342079522749e834e079521f0c7a6493bcce4678e4ecb1f287b26f943572b19e290a5ddd21888a19079d3c60a58b423b381e60d58ef23b29bb53bcc3560798b420a58ece9de8ecb0a98aa675e8ec90d5c2960d58b923b38b6e39f81e63fc8ef2487927a4d5937639192264c1835a9ce9231487c2962e48ece2db8e7e0cca7763bc829639192260d8836a497a73a48743570798355489d2922e28b7e12c8d323649c8d488cd321d48f790d5e77e4df43330d892b1079c3060a58ece2e2804600e878a3cd9d7a65e9e260cc8a767ed9de26258ffe15f81e6378848e6f782161c6873e17f847664b92ee495835648851271e283067ef989528eca3a7784ef30a58ece3e893c22b0dfb628eca76789429b1d49e490a5d36e47e92420a58ac20a6a7ba9df429b28e8ac24a48b8a2df93ba35f8ef29ce82993bce3524c78b7e00e9d7a4ce84060da92469d492fa1a283be6c74ac34df8a3b7c993350a6e79249142974db8ef247e924248e92920a58f669ef42972598b0e230930e4bf8ea29098ea24c38a3a2598b0e34782962a4829a2d3829244f8ac244988327c992290a5d30e28e92362a288322598b0e2d3829244f91462b090fe8e88a3e05e829697483361e0922548dd30a9ce923e83592354c2d2264c4a34a4c252ff28e9d7a7c992fd4c3c74228e89662c39f268549e8a489817a2a48b4e44f90fe97da3a2347922b86b930928ec9662c38d328868f2a28ca0de7e687421d7a15205ea5f644f938a9088aaa2a4a3e27a2922928cc9662c38a3228e8b4e7fa9d2548ed2924e09d7a7c9932e4cd930e4e78d321d78ea24e5a6963de91e647a910a4538b4e28b8a9224e923a05ea5d14e5cfae4e653834a4897a4e0a0d64e566972af8b129eb5cdb0459cd97acc0ca3099eb1899ceaa3fba5c5886cb0e230a21a9a58f6e44f8a322d351fb9b691f9887caaa22c51fb482836247d51ef2c388c23caa21d3bcd36e9b68ef247ba26647e51ef3bc804600ea7b647b66db0d7836e49e630b3478ea23db61af83593113bccef2490d2424f1d24e0d892d1490c3420d392793bcd2927c993369ef9d7a3bc93267c98ef249e937e4c18ea29e09f9a0d692328c293413bcdd7a7c9a78200b804a011803a49083629e392ba3bc925e1d28ea23ca9f9a97692822a4a30a48753373aaa7ba86b9de1490e7822e28b922df8b6e4ac93364c5835a490a3728c293c69b693899efe7be3f18fde4f167bf4dd8fae4df67bb3aa8fee7ed536f4aa83624db67b7974a73a07967b34ea8e464f167af4e6a5d64f15a736d884a669c53932ab9391484c36e484677b0daa7799eae1c67faa0299e9c1b69a967a30d3836e47e679f6dd849a71163672cca3654b6c34e4b65ed73d69d7e7b5679b1e486e60afa6399e5c50e079511f29f911d9e4c35a4ae678f25c897a4a0a0d64a8667f25ca67d47bd1ee0d691f517bda8e9e385ee173678f6a385da17367832c4a7819e2c43a1139aa9)))) (q (q (q (ReplayFast.packedGroup 6 0x7e250b70d096a942bd21e54f424f0939601424c35e503506f2f58bd2774506b0d39535419c09e2fe84ca6de505f2fb9de9415c34e54e501b79382e13d1c08a9804e8f2f9a1713a2c34e5564e1b0db9401367c77676541cf1e081cd343cc7a07e422b1338229310ccb6342425f133825d278c38e27989e232d9ead2efc4261be44c71319aa51eeccaa7db46cb2508dea99945f721487f50f1cbf62ea84523b68d0d0a0c45e8bd425f107863a08acbfe0f14123107863a0f140530d895dd005c016613822a8da8016613822a0e18a9660e80520808281014c016613822a01d81229b998b2097989e62989de2968a4201498426228f1e27c85e63b697650a0c016613822a01d81229b998b2629825e6278bae27785aa18585fe62298426218eda27c806638693f6367822221898a1097d8a6005984e08a807604883862778a5a2978a424148bf222498a22a5a09e0eba6e660e85fe117811a62c8f1e081988a621866e61e8eda18e945508ad88a6088122005984e2978a4209798420ba82d208a98a617d808230e82829b994f617998b117dc22a6299822005984e048825e61082d22908a5e0ba89de296861a62c8f1e3b6952a27c989e30e9051097c9de27a8a5e290808a1858bbd08ac0166138bda608844e04880828e183b675b846216a85fe610987a62180560b4822a026863a40890b6034855e1b24123005984e3a3905e624906617d80166138e8e6108af62bc988a04898a68da98220b4825e41a412362289de624801661387ba12b98aa20a989e10283862958a423098bae3108a96117983a61e8bfa1be908644d812221488a630f8912397cd9634141231ee840a005984e0e18a9660e845e61e86fa41f90ba41d90d627798923a384ae62a882a62785aa397886262882222449f7e34182c637d8121397c9de62480166138e8e12b98aa20a989e6108af62bc87f641a4c43309988a61080166138a5e29098220ba8c3a0b4828254247bb17d80166138e8e6248af62bc98c262a8f4e41a45f76248e8a005984e3a385f61838c4117dd89262287ba277882a627801661398c26108a5e29098b241b89f22f095160ba840a3a385aa005984e0e18a968da845e60e98a661e8eda1be9196397425f005984e6248f4e62a89de20a989e27c85f601998c21028f4662d8e8e16a825e415901a43890be75c86d62378eda3418dee629506f0b3988941ad91662c50671ee9889417caf62bca2ed3a3d892005984e8588e8b12b98a9396ca5e29082ed30ec9de2958a4222c88b62429ff12efc2ee0a246fb2fea5e517dc312624441b2ec841a2fe8c3d0f3c4ce42b401700598890a0c9de17d41fb3a2a30d036c86e4f4401700580d9048c1fa62d406321b9791005c7ca10d89de2958a5e290806260882ee0b5820a04884aa62a882a005989e62988b221b94dd048d82210d839611f989a005c01661e8c0e01683ce277882a2f3989e2f28376419906a42e90321b580de3b388522198c8637c98a1018c01661e838a2a5983a0808af6297832a27880aa01b87ca10d80620f389e627784aa62a882a627806a2f28376419906a41890ba43490922ef87f2237812230384662f386fa0ff8b9e22784b232a98a215c8db262b41231f298a60a081220b1a3c21b5861e3b698b1048c06e2958a4204b812208888a50a0cc3a0a08db7046816d0a0c06e27789ea0a098420b394c60d094a130ec11205b4bbf277882a627806e21486fa62988626288b5b0889a0d1bec0aa30384668ca8bce04b8c9218c8c3917dc85221b8872627a03a628448302581fe035406301498420b380528f0806107ecede1f386d5018c3ce005987a018982210d94d211981fa3a39899018c05261083ce2778a5e29080ca11082d20ba94fa01898b217d89f241a989e40c81fa27780864139eee21498a208380dd07ed8b22968a426298f1e3b694fd018c3ce290805229780ca0ba98420b484425348062005987a0e58e8e62a9e7e41a90d240c848260e809607e80d1120d8aa032838a2bc8aee27889ea02d813e01380866278e5a628948a33389e627889de11fa5821be43cf16a85de610805301fa339005c05200585d216c98921b69885005c9de0f3801507ac9122754017014801618e98861b680db1299891005cbbe036989e01a906a40c905e7599d5601484120ee839636d906e0059822026a2b20f08bfe62b81ea132983907ad82262784826088af611b8b5a07a89423798d8a7f4820a5054b5b608989e2958a4262888aa219820e507448307d821a0358866628401741b801613292020859839005c3c60f08b5a005809e120983a62183922a552032968a5e13284ce60e98ae0288a9685789428ee98a2084920141bc4b20f183c22ff809e62b851260e4db70ee8a5a29798a62fe9f3e8ac809e608983a2a5a3ba11c92e5310caf22bd871530ec2c63b386d1036d06e44d906a40c8412277808631098a230e98a688f904e6088852016809a0b580d9310c0862779eee24298a690d881e) (ReplayFast.packedGroup 6 0x2028a218cbc1b671c630f7ff91698bbceb22a8a36d535dfb25354a3334c8a329b162eb92aa2be46b5b1b25381e5192c64a6c65cab31da4f50aec1b61e09b220cd9caa0ae9e5e145c38a0e385158b7ceb2650483b26e8839896dd5233f624b079a169686da1a535623f2aba4cd888c116270a6bd86cc11278e8709832db1e1f8a0ca07954331d4874a50c61af311a132037618f34ca67d85fc1ba97440730a98b422aca3a601c82fe64661730aa80e60bb616f7c99229367c2ae36752e729e8f169a145c3076929901cc2a62ac8eb24b99db201c9ef627a82361705ba70ef9b51628dd7a48a512344889f51e4cfea3f7a3610f7c2ae3b0a3ba1e49ba60cd98a206e81e60f761373579d15849dc021ea9be1844c26e0425e5b0af9e59824e6461235ba73b087926e95a631e5833a85081e6698433b1e5833a076a091835e0d677860fb1e29cb583ccf9a3e58a7698e60df1e585217eddfb6835c78a824ca760cd471b1e283061c6607b23d890e2c150fb00d82a243e60772cfa4aa8af91a135dcd7a0798d7580bddea80141c31e581c1800ce3262b5cfb2bd83295f2cc9619b57c706e9cf93edcd7a96c43030c081d2013465719583625f1465719583625f246570d88fb50f7d2e2292a00a04482ae76ba51a0989eea0f7804e19581aa031529b0a9a6c93ede0025f48fb61d18a8e871913e767929a0d097325a89f8a75e97714a6d7a29ce9299800d7a265e92997f5c78a8545fd3755915172fc1da72f565f2ab8116800565b04f8225595dcea99e8b9d58dc9b290455cb3aa957b88d9dc152bcea299d53ab0459ee14e9dbd612a9a954b9cb4292aa2be5dd41c385081c20cd529b0d892970d096a13efd3aa4e9804d200c06e04946e71e492e61b947477e0963652b8746580a73a200474756996021d1854a59447471d18fbe75e954d3efc34e580474756996025798746597997a200c34e55347470db8fc63a887464a5929a4fd89be55e96562a386920d3954e0c182a676ba5d2635817a06e963e488a6d63ef91e25878c2644e811622b8802013917e572a532596557b0d3954e9d4853a55e5fbf26f9ec17eedaaa4a45f8b3f09cc17e0d4ae0d09f8a7e05f9333ca6717e2c3629ce96a17e0df820d89d7a5a85f837e083625cc96a27e2997a5f45f8b2c5a7325f28fba5dc8e9e97481ba5ec9f9a7bd97897e0c3625cc96a27e0a7315b0c52e5b05f839d4852a5ba5f7f2f68bee3c75f3f6159a7d7b6c95a0795ecb0ab9d9695f5eb72328d7a7f5a5b17abc9b69245e9334c93b979fceaa3e75e5f0569eb578eca762948c7a3c7584329c833552bd4ae5e8984178bc15e7ba58430da96015e8c35a52bd4ae0d8951558dd7a20d896355d6c11661054ff94891e94bcc506756519f196865e46751ff47f89924bc424f2898ab5091c246093949d538d4e23e254d706e9b2226c975a53f86a701b82251a0db22859822519ec6821a9867a53546835b686825365e0f9619525780cfae5be5dfb85188ca75b54e31ad86a61a894e15d6c1ba5d68a726a388ca0105d030da92195d6c1ba7d254ff06e804e861a0f28514f8b1ad94fe3e29759735c40e6de5a733a78eed127da72740849e7355d037409ab5774c1467425db775ba33d760cb6a9c05d7310986fb1329d461be5d6f007803205c5d270268bfa84d5b4f6db84da6795b231f89b4d15ec57a15c5aab6aa9d268ca84361039b216aadaaa113841e653a32a6995d677499aaa113994d749c43a10d9989740c49669c5cd71249b6169fda7e125a48d723c7de1f8894a0795a7b69ba11212584ae69e5be716481816e8c7de1f881e626c9ba16f7cd5a3148e0d6a9c1466a95ba3252850235981562535a6b69a9a961249b5569ac4961299a69695da561259a5d6dec4a61249b096d3c7de6a381e508add4608a5b1f35981e66424043010a3896c5c03e00981716a9c06e05c5a9b1329b096a3c9b22535a6307088b9696cfc28715a4b06ea419685c06e4c4a655681ca8e2d359bf01da36a8428635648c07611783a5645e1b277458b73c59df24a458b301d83a562bcab277e58ab2d89f81322cbda3224c97303a2f632558a73aaa691325c2ae7ce9cd632558a37ee92fe0cd589f09d82dd626cf2e3878f9d3dccf2a8de8f715a0c34a5a0589316183ea198588b2cc8aa27745887113843a6a6587b1a19ed9613c34e55b4eb73cd8eb5610caae7ca583b2619e01608c74a97656c315885525b045c3467866d0cfc5c20d9833d5d9c28666f86295d1c48e0559e915b7d56a1af95ed541d4f67409505577dc9674255071ae868a541433f170836a0cf552b1e2992153ec60e90754f753d94da74094e153dd4f65b6869e5bc54f71a39d025b7507303490728b054df57e836a52954d394b9695531caa220954572a88a79505e5ea48a540f96e8fde3fa9745500c1e6361a07635f53d311892fd3cccf2e3cc8d7685b52e73cb8f3276fa16d4b0e05e007a15d480c3424b051970d09691091c252091951542fc022)) (q (ReplayFast.packedGroup 6 0x711814a66aa79e0de9c2a01ea0ba60c84b213f9b420959c3a454a26e8ad42577009b422f6a09e6f8a12673f863e575407b66a837a70a820e370804223798f663e9c4a723825624588fe7489d42102807a70e8ba621c8d9a4589172755910e0f3899a6d09a0209686f60f8407b102820e63d98fa1189b420f384ce755908e01e85710dec38666a8042237890a70682567128cc282e983214084b213f9b426809c0203681fe70e8bda3798c0282794026f89cfe84989a618f9451095dc1a2ee99aa01088de0959c3a115a62e96fa4ba36642573288da20178bba1f580422378bda8e1a09e1189be216a9b420de83ce2ff84ce41d9086407915a41290d64338cee1fc87fa34d8e3a21a89ee2c79c4e448a5b60b482566ef414b66a80429a69aca10e805a23789122469c2a706820e2f288661fc9a7e438903612080d6680809a9da9b4101ec6f684940434d58956010814a9ab98c236d80794d5c14a088816d255c0428da8149010dace70a9aca052806e0109c3a10f807a05b8172046a40255c407b70a9c3a372814a5fd9a029ab807a706886258596228f78e0e35998564d59599010c14a5fd9ace70a9aca9ab816e010888a55d9dce6809c2a712895636ca63d55dc14a0469a029ab8dd67459c4a24aa66655d4043052a6ae6b39c2a2f397f601ba42a5fb80427f7a6476c58ebd90ac14a5fd9a0201b9ace70aa6ae3759c4a24a80426c58ebe8f796316b3e69205256370d39551052dace66aa6ae87f80826309b767d89a020529c2a58da10632a8e0e34161072f98d0958dddce1189c4a6d08db2329892a74e414b052a6ae05b89c2341414b6b3a1fe6dda6ae0209f6268084be05c814a05b99aa8419c2a991961656689868f79636588610774c9a02630840a2f9a67e712a68670e8df23415acf66a816e841a6726b388ae0219ee669f5acf99c9c2a6b2843a9ab8bce69f80426c59d6e6b381466158cb60138d02021a11690a957355c896655d6673214a6ae6b2843a016821a68084824089036755913699c9c3a2ec8bbe8aaa67669f610799e9c2a66aa646585a3de05ba6ae69fa106615667b05ba6ae995821a680a67299e9c399aecde67bc66af9a6a1fe9e7669b71184aa6b2669737286f99a4c06e088a1b669f59e324a99e19a1d9aa706a62e84c667f3779fdd84cc05e2eb848284ca2a999edaca2ec99aa10e805a98b8482408903669f9d5644d8bbe8aaa6776d0983271266732f38df23408cb669f635701b82228d563c76f8a3b60b595198a9c082126a1b66dd5d3b0f39d3a8f14d9b366a2a5999c4366f85ef3300846a7bc66572f89fc5991c8722199c3a9829c1998fc92a590663b1139be14d5c4be6dd46671999355989de4a4fd5cf32509cf183cc796358a0f197dccd2967644301ba4417b3dece58465e398b9c39976e5da565856e4f865db153854a4fb65bb2ac95c9965d60a391960155eceaa9899579961cb2696765830c794c161fd87e5a6657f59f869a5a4656b5458e46547654f01b9fd994de5465a6652f94da25994ac4226996523085846d93dc1561bd64f31d79ff9939dabe16c9bb1933c5de6f564c708da1d578cde323378ce25ea5e335f68cea5e9521f0c5921d347dd9a22a496f25b8d22347972d25bd7b634c9735061cd3225b818678c4f731d78e4f2cb8f711a1c68639364b723289a68519e5d924c4623814ccb07981ba6c88cc9923c2621629e213bae2163ba642f4c4813e747846d877c16e2cca1dd909cb32287641b3ca9465220c88232164133ff8ac248a5fcb0909fc98fec7ae79263f31d09e898f8df922484e4f2c8825239341db23281d9886c9668864dff3fb8dfd8f1cbfe9a64ebf7238ebd7b0ddbe7b0620f39ca20d4c1cfce4c15f1f2a19f1d8f0c7928a762b710ca2b58eec3628f55dbf1f79dbd1c6cf361c662ff3cea2fd4c4c2164c447bb37687b98e9c60e8fe634b2a9a3a57bbc0867bb62773548d4635781e62e75907985a6ad258c9627324d8f1de8d8d640d906640515f102915d7e5ce967e561d3985a581852cb1e9315d9b1f6a1d137fdc8e37f4a6b29a9d99832ca8a9ea60472eca275806db1e93ca3b9642dcea642a4e57c4c92a13a99e178fc2a679941cf7d581cd4bec27a4be5837099a3c53b1cb3a3b1a149234c8d260d87fe26d8266400501b0a99dae4065dbf2db8b9283258930a9a045595c7de1f89ed93cccf3278f4e6f3fb8eaa39b8e6276fa2650fbc7769ae8cb21dda3f262483ee0bc965546ec2f246e5f078069c71595c5868fc87760e29655777ceaa3fb9f054d4cab239d827677793520b79f128d24f1307989b27234e6f2a88e6e3188f118eedb1e9c5636339da361888cc7688863a709c92f98e4e20e8e263637a3a3618e2e1828decd7696c636f772a015610c4f636441db1e081da610894d776caa239d9dd9073c3061e0a6aa073636339d82764d49dde66ca20a18d635f3fa8fde51f63533579f098d2e20a3c751bb27791ba2cc9f6b73a9f6972ac9b672a633b) (ReplayFast.packedGroup 6 0x6658206647584311c8c16983581721b8481603ccc23059841601e54e11f4f6b601853a3da580734e853e1f557af01da3955c4d6ee3f797114edd3663f793b55eae58a3f98fde60352475eb97a91f5cf6a5bd8fce5bc41df1f580024918e0a38081de0e189a207996169a09355296ca5a2bc8f8d510d4423f394455fec78e90c4d9b0538d994d5d3565fbcfde3f196755ebcfde3f198055ead7aa3eb97ad5c5e61a59c8fae59b561700094871f4960a3f3960d51fc7d251ed49e0d993ed4e2c12a04c8ab29a852474918e021f5524705b81de87f87d60778e0a08692468e153575838fae58452471308002118851e459c7d2565515b3289f1121ed7e25f397965ef887a5ea510711584226cc50cb4329952433c41e65f50cb108844e6c44fbb6318fce3ee981541ed47e3f394793dacfe63f7971527cd8ea63289f26114ed73f78fe65214d3b51c8fce51b4d376678f426694d2b8be973d33bccee666844e6f44cef115845265f4c9f082a7552eddbfe3d09bf927bdbd6231c49a6d544c36d384c212f99fd21adb661269c2d059c14605941df0778002231886a0de840e27b82222d29ab527bc06e7389a6d21ac00207788c621a8552491904a1029a6e4e58c9e08889ee382a5422ed9642675892a6ad4c9f01b9ce12edc43e28fc4aa70b49ef0888e0a8ca8c0e8bd84ee6aba4323da97dd231c1de231993a1139a95231c1de10e843665f486b01b9ee669b485b0849c211f5c002412876f1ed8001077c00241281de38287b5077c1de69b876e4c399391dbda6e12a930e667416701b8222059464f64e84aa66741df000904a0778e0a4e280020778e0a41284aa4d580010a7c7de7b641df000904a077890e23d890a23792460a7876e6af9ab26758ca22ee81fe136864e6978bfe0f390764219d5645690ce4238cee34d8fb215c464f67584da19389be4e2476f00084aa27b81fe136876e6cd8ed60f3476f000876e26f87b71f496051dbc4da07f864f0009a6e4f884ee6ab87b64fb429f4918f4a412895e69b8146086829e6169abe1b88ca2697907a32789264b0429f4918f4a4129a6e051805a12a98e26379c0e2f286e26cd83ce327907624990d61fc885a21a92c20f3907e43284ce05e84fa41e9aae2318d2a1ed9f7644187721db829e1938a3d1b8e25236683062ed41df0009a6e07786e26e780ca49191666af9aba6ad8ca22e98bf621ca2aa4589d5644c83ce0de87d667584da24a8d39459c0ca01684aa7089c2e08388722eca2aa74991720de903212089ee1f5c47e4e546e369b814641292461b89aba1f599d655d9cd26ac46e369b84aa70b8bb22fd916667e81fe136957670387d215c909615da2aa1b8885298a9c4155dc86e84c51672ec84aa016821a86d807e0219a46703886e8aa9166418a4ce9904d9b13ca505077c0020778d9a0268e0a41292460f3908240c961612a8ca26ad9f1255d99d5585dc226af820e01680d621488669829c0d55dc4ce0009a6e328907a56a4d9b00081de3829a6e412837a55d80ca69b8d9a021822686d557713c95aa14b960555cc20e07f99f14d5d3566f5538b0009a964d5c7ce58141df077800241287d6434524770f84aa6b0507b2ff84b213ea2c241e9aad454cbfe5fea2c1443c38e73a50d30ee90d267e924670f81fe3b5a2a1434c4aa6b099d60f384ce07f8ed7755908e1f48571327da6e3b59c3e0f384ce74e908632790ce1238b5613e8f6a6ab4ed712a9ac23289d39077c0020de9eee69b81de366d04a3b59ab26b099d66a5805e36641df051821a02d81dd0dec37a69741df13c825a75e81dd412cdbe36b9c3d407d3fa56a85465814d9b02581fe3664ed727b809601681fe12a9bd670f8d9b1f384da01ec07a15c49ef12a99f91f5c21a05b437b12a9b3501ed09640aa299010cbca01a84160268866869a295000c042237807a27b87d670a8d9a40780762f98ed670e83ae102845e6d080022469c19000cbfa3728bae2188c3e458916675590d62ef87f2680800214083790f2d1624599d5643583ca00087f1407cd9a1f59c2a27b80426b28ed670e8dca69f9832140891a6159b426809c1a12c88628114ed727b93c2366c7d670a89ee01e80427129c8e36c8ed601d8be68da83ae383840a1179b42133817e6dd8ca63664ed771288de63d98fa6b29a7e2469c1a01a8bca38e9c3a10f88621fca4ba8aa4e3b24789021bd985636093121494d832f3838e61580aa8ca8d8201b82f24e247d71f589ed360c46699849ef71189ee70e8dba3608e128ed9605366d9e24c49a01360cb5201e4bc32fb9b1d2d4d30e9e749ef9a6a36a01e499b227a6b9255c6ea360414b02a84668d5407b01099aa052807a1f59c2a1fec20e237891a6309c1a10288661fe9c3a372a5be4f190d245c8c466f88ed60b4a10e69347fb017840a1189be26d0809a03590224099d5643587f22d48bc28ac9c4e18c863a7529bbd1f5c91201043e314294010dec3ca12d9b75095cc16330894215f86ea364407b))) (q (q (ReplayFast.packedGroup 6 0xdec46a0de5d47433847a5b390ce11b84b66cda63e126a17a6c2541729da525434c4ce3e4dd460f349d70b49a45274c146747493f8fa8f8d12dd0d21db90ce99d84b63e4904a5129b9e11a8c5e31c8c8208889d269b89d62ce893e330890e7fd89e62e4a3c21bda0a93e4c4b643481de0d890ce9a481129ae44b799d90d21db90ce9ad84b6412944a6e78c0231ca6ae086a58a77989a682781e68f09dea3e4a126678940e35b87967729415779d0ce5128c824129b9e271a1fe678a3c235e940d12de6b699d90d207783621db90ce4d9846e11e80823178c729ab9e32056a09e8f0a02e77a8f924058502144a41e2d2821a12d9b61405e02e99c8b9e7729de64059e8e1668a4a8df66733308d6e99c5e3399d90ce434847a320846e9ada1fe78c89c608699e2907851e35ea3c19aec35a5465e3307783625e98c825e3898278c9c219ade67643481de0d890ce9a4904a5129b9e32089d22508c9e9a866af3aaa3c19a8cfd651c6693434a67b90c81dd99dd0d25b36673678a41d96fc4fe82e64330d797196e8c3620d693d5434e4324348e12088a665434d0d290c90ce31e9ba285ec14685ea1fd6e8d0d24338c7a020a4326e8817226f8e0a98684b62d29b61921d9e29865ba34338c7a04fa485434e43243390d25858e11434e43269b9ba2051876e4338c7a85e9b1696fa16610290d219365bf8f7a0b985ec9be85e8e0990ce5be99080823808e121db90ce05b816281789b600c804605199e2999812690c8d4e356a61a8db99bd999c47a433664311c90cd976dfb699265bf433a5da96f663f433a5db020a5d9986c1fa3589749976cc7a90b8162051a48707e99e2921974996fda6e0519e96962c46e43352c369b814631e8c6a1db816e058802e34e81fa3ada15a32784fa4b0654f21ba6ea96f650718d96cd940cb4a70764cf0db835e58164bb2d29bcd90ccd2a74397494f8d4360d893e1907d5aa0d897355c6d3fa0d89469433d0ce6d0971a9079c3a10981de0d89c4636e96ed907d0ce907412f04ba2a702991bd5c6e41e3848b529079c3a1099c462e98e1236599aa9a6a2a607da4d626f9d32706a62e5c662a7907a69a66a8e120209c3a711a2a68179a018a9e2a613288de242a42b0369c19907dc46643c4aa8e19ac9433d0ce07783625c7835a0d094da65e967d5c6c05e74954236438fce5c6541f507923e25c8d5e5085efb0829419434cd96382821a434538b3be8f0a7be93898b0c4261089999433d0ce8b09b321149b118b0d0ca433a36a8b0617b85ea3df35881f9433d0ce10384261079bd28da9a958e5c35a78362fb0d79471433c42243362c369784366c4624f2b7a741773c42a6f55bbf2a88aaa4145b4f0d894b1604c2de48a57132cf80766d3938955fd6ee0d8957d4ece24e4ec4feb3fa97115eaddce0d896ee3f096f95b3dbbe5ea4fbb6048fb95b2d6ca3eb96cd0d4c3627838352693500f23f900d4c5cb962e393163f7930166ec0be66e4feb3fa8fd65bd62b71baa0e904ccf222aa8131436cbda436626f3aaa5c5604cfe2604581b3f89819138db2e6d884e2709624f3fa8fd64dc5a83105a7126c4441789384166a09a95893d93a104997d4ecd3b23f7935d869d71e99a87d5780c8ca89345f326485f25e15a87658a26e668505f0e1905d68ce1a68ad9bd21049ab917ccfe617c5a136849c0a21c9991684c86221999995c7d71e3f79e0116dc5b26a185b668445b316c85de68c62b7109a1a5112c44a6ae993a1169a95112c44a110844666662b31ad94e21ab951d112dbd2112997d8a5ca4e9b056c75b18fce5b2505f3aaa00618d9fa2308905d5d3e71e101571f5c78fc65bd4d2b34a8fde3f1974d89bc4e265454572779455887de7226a9a91869db3269784466c46133256a21e27261273308c022f6916636147b71ed8fd63fa960d811d60e7bcc36a52e511355b8fde5614f6b3da911261059d367484ca6875dcf55b8fc65625617088847527bc86a3b789ed1dbc3860e39a6d077c0020778dbe6f587ce1db547f56aa502581476f3f5960d077c1de1db516735e81e60e384fe82a501f976901d077c1de4598d624d58001459d47e459961607780024d59dce7bc939a3548d467ddc3aa18d5ef30e1939a354918635183aa8609df57b6ce6264a5dcf077a0ba69b547f0009166585a7464d59d0e0869fb648a516751f81de00093563589166773854614e93dd51fd6160009356743947e0005dcf565956e14f93ed74ee5965834bc30e18bc1228c0760e188a218d9dca90748a301d83869809ef22289dca4055d176d884b66cb5bff8d794696efcfea9625b9f36f8dce708544b36f8dc670b54475128fae5115b4f3aa9d696c7d7fe1fa98092c6d7fe6028b1a5f08fae5ef43ab0e19dca0ea5acf2d0a6e16b0c7d2693853234a5a9b1f49a4f9ad94713dad8067b198413b5cf6a5d24d3b3b58d3945ec6ea45e59e367899e612d99dd678c4be6a659a764784be65858c73008bda3244e2b38aa76d55cd572) (ReplayFast.packedGroup 6 0xb381de60c801e0b282ce0ea846270e9c4a7118ca20778e022e98dba00083622269a0213c97361359c020008362096877a0ec489b00083624d693624d9846270e9c4a2fd845e66a840a0e284da07fa68690785722fc83da42591563859d890eac01e0b281de0b3983200083627119c4a36883aa5bb93969429a02643852a70ea41e115a1fe66aa5462d497b624a9c290eadc466438e010b2c01e9a642572f699ba8dd41df007a79d018c8de953401f018801e0b3838a077904a5129b9e09584624f48bda5b390da26ba3c2079a0aa142a70e325876d095c2ce07783aa41241df0b2801e07783620b3825689b9cf27ed83b30d096a50b2c01e8f040630b282ce018846251283b1018c0620ea82cd21acc1613d8e55163cc0e306931e6a898050ecc01e99e42cb0b380624bf801e0b2a306405a3c10b2c0620b384f669b801e0e282ca5129b9e5b38bda77d90da9ab889a8f08f1a3998d750b2c2ce13d9a6e1428c1600781de0d8838a5bb9366095a3c235b8f322288bda33b425700796cd052e4ce51a4063007904a99e401f0078e1209589be018a1fe0ec801e384a28209540630078e1209589be935814a0b28d5e0798d460ec82ce30581de0d8838a69b845e0209d3252280628dba10a8054063986938621a89ee01899a5095c14a0b28d620078e120b3858e095a5d9163c14a0b283b20078e120b381de69b845e5228c9e34e9d0e6e842cb0ec801e38482ce0528c1607783620b2858e26ca4d626f980e69b845e0209d3252281fa34a924680593866c78e762a8a0223c8840679b8036783827e649458f0b283b2007814a16381fa2748f69163c3b20078e1205281de0d882ce69b845e5228bb50b2c3b20078e120528d1207783620b3838a13d8d4e3599a6e079845e163a4d626f9d3207e92468058bee2f08e6277b9b1e2c6a02666482ca783458f0b383b205284f669b845e1438c910ecc2ce05283b23058d621ba83f90ecc01e38482ce0528c160ec84f660383fe26889b260743b30b3814a4bf801e3848c1669b808222789b293589be74c858e0fe8d922d983b207e8d2a491a2de6c7938534dc3225ab458f0528d4e0b392fe2279b22007858e69b489f69b82ce05292fe0078e1230581de0d8889e8bd83fe6079d466698d29324c1de0d88bb73279a4d227c14a35981e635382ce007858f3059f7607e401f052801e0b384620ead83269b401f0b3814a4bf8de6305838a2278d62351939e63ba3768ad801e030a79a69ba6022f69dea89d858e27983aa4e298c5227c14a0b39e8e22784f689f8cc283a98ee8b280be32c89e63ae92e63c281f9227e38669b487b118889e193c0768ff414b0b38e02382838a0529e321938f1226fa1fe324887a31aa3ea3ada49613b9d6e834487b3248e020b3887a1baa37521ec64e3c48e0238282ce0e28c929a789c21f59e324b08bd226fa1fe08689b205281de0d884ee83c8f9a3e58a4e2b6906e21e8d362ed9db63d0923a0c899f976dc43a6b14c933808d0e3808e0a19389be0b38c9275b98ed324c2ce3808e0a7a38c0e19389c2324814a76da5fa4e45db70b38e02382864e26f9db5193de320b38e02382814a274864e82f9ff613c86ea9165ff70b38e0282f8e0a0528c7a7fd60bf1939e320b38e02382814a0e2a662595a69e7fdcc9e34e52c39989656303838a77a8eb692584ee8dd464f78c89d20b38e02382814a4b0864d7a3cc6207e464f78c82ce07783623808e0a193816e751c9b65c79d46693464f274814a1935e330b38e0269b9de7118a385751c0ce5ff5cf31ba857d66ecc0e63b80c266e5be38ad8e5504cdec604c584b305a5ee82f53937ce9229275c9d66f5445b1169bd54e2d39248a51678958f21454c4466f550cf4e298ad405e79a992500b7b1931e1014bbb00798491dbe79a48a44b734ea6826a6437b086a42d0b3c2ce0de9c3a7118dba00083626d090ce102876e12da79e274931207d86fa680476f999837b0b39c460de8dc270a8da271290ce1db8c723178c7a12da79e274a1fe330a0ba269916635f437b0b3837a43347f325c91511dbc2ce71190ce102837a3658da23709c4a70a8c027bb9c1a12d846a66a9cf6214876e6809cf29e7476f0178bba12090264358ce21fc44b70b3a6990dec0020d89b42711837a680a69a0e1808211a8bda66a84b64d9a79e274a09e1409c4a8f1a00a133826285aa41d12ddc460de9a029e789d2140821a382437b0008362102809e13284aa6b2846a66a9be212681fe6dd8572425900a0f383c2712863e82e84fe70042cf12d9b3636f81de0d890ce0de876e4059b12941847277989d2843811268782ce54650171db837a12d9b36384822299089d2779476f999837b12d90ce0de84b643381de7519b3636f876e405821a2d29b2d405cc7a90c476f43381de7518c7a12d9b3636f846e02083624d98c72317876e779814682790168f05de71269b09751d6ce75184b607783627799b3238482226c48ede0d7946d779dd4612d90ce)) (q (ReplayFast.packedGroup 6 0x49a3c205a96565b380ae05a801e630a0063aa8fea310844a02a806e4594c430e28c0e2f3a3d2323416b5b380ae0078caa0b381692c6cb7634249ef0c19229272ccee5c748f332d8be6824488705aa3c108fcc1613d9be1049c12608f80ae23c846622148f3049823e00789ca383847e26f8be6310801e02b838a08f9b2204989ca11f8e0e25789be270a16223c84c207e974a8378f363e39e6e48a48f32f98cd28058e763428e322dd83e249197fe23c9809272c23e007897f37c82251dbd9621249939049c23e0078dd625f847e0448126358876e6104127007823e3778dd602b8c1632a9b220e289ca43a81fa8dba0160b39dee7e88f22897a1628258e263989a8e7ec8a5211f8afe049a165272c01e08f8dd602b8c1632a9b220e284b20f5850a986a36e0b39dee3c8a25e294a16211f806e464922925fc23e00780ae377845e089423f08f89ee8f043e30b3a02d08fc01e32a89ca5b3416b305838a35e83e104dc4c250341270a1823d02eca4a29ba23502bc12602b8d4e3578d6225f8c220078dde375813685780ba4c288ae380816a68c98569bd9d16084941d25fc0ae0078d4e375816a68c8126358985604d8d5e37799e22c694125af897e1274b1b0078d4e02b8b1a05ac12602b8d4e358801e6158dde4e78d523578caa0e198c28588e028db8c22921413704980ae3538d620078dd604d816a63098560859a32678a6f505ac13604980ae3538d620078dde375816a615a6f62d29d1504dc12602b8d4e358801e377985604d801e02b8d4e0498d626158e020858dde4e78d5232a8386858a36e9214e033758479379c3628a14dcf0d89419144cd7a144940136bdbfe8d7a6a135dd3c20074d4f5b3801e02b8caa2724d0f5f583625984c971c29229324d0b65824c230859a912f0d51e2edc35a5824ba70b38cf9049c1268f0436717a83666554b53707999621b9c05092cdce3719c1d049c24a0498b520859ac12d4c0ae0078dd605a847a5c7424b049931202b8d660798d5a0078dd632a816a09283862d4a3de02b424b00780ae375816a11d971d049c01e0498be60e180ae377893e32a81fa77b8ba634a99e2123a092008a02683da016650a10e60293560d89e0e09299d12e9c1fa00781262f9838602b8dde24f8caa3568ba601da0f68db83ad2e9c0ae0078dd607e81260e18caa377893e356816a2d4d71e8dba1612c6cdd611c4a5b3eb937124fc7de1f89b19049c01e02b8dd611c80ae0078dd624f40af02b812627be26e5b340af00780ae049814682c9da5049c1268f049cb0b38cfd049c12638380ae00789ca2f98cb62448d09272c12611c812624fda325c7412702b801e049817e0078d0e630429f2f38d09049e3c207e812602b829e007988232d8bce37c9c8e31389e238e8d09226c14679041270499a8211b97a9049c1266a0829f31e971d049c46e6a0942102bc12600780ae2f9829e8f08b3e296a0062b68b02896429f02b889a049838624f829e3c4a682417429f8018afa3aa8a5a01d971211a9d0e41798a67e9829d24fc0ae2268126007893e272821e8da8e0d272e1ea01d80a204a8636843a0360d4499f04f9fad04acc7a31d8129226c89a04988a389ba3c1226c12602b889a05a847a228493f678851e34a43530d49355228d71e44483624bb905d226c12600780ae2f9838631e8df23139c8e80b90ca5c74843020a05d178cdae3719c3105ae2c205a453f6069079049c1265b3416b4419951049c0ae0e181fa0078be605a8f12049853e020821a04f8e0e24f8cf205c416b049853e07e801e02b8be60e1808204f93be05a8cf2244893e383453f02b98c200742cb0209f61077c94a178884282940af07780ae14f82ca31e961638348870888e0d0b2e5220b2453f02b8126078c21a04dcb4a1274127678851e5d240af22688a28018f2e0078cae02b81de0b293b20498912723a689049ceaa572a5ba7708aaa8478e8d02bc89a077801e2288c7a7c29d0e3838476244806e04d80ae7e990f66a440af2be8eaa2968b3e00799e2595853e02b8aaa22140af04989ca02b895904dc06e14781368cd813e7e990f607848a3228974a14c8d39228c8a2077493f78d893d228e42e147489f373889d226c89a8f0489f36b9c25226c1de07e854731e847114fceaa2948a7288d8c224c59de9105c91255e43ab616849200542cf2f7a66d077c1de3fa81de0b29a82085a5090b2d9e2147940d077c1de0b382ca3c4a6f65c787d66789f0a0868f2e38383aa46142cb9bd971e1f599e20b284e28879a867be85463f794290b3c1de0079a8268c8bce37c9c8e10582ce08599e1105c01e68c8df27238bce07782ce14e8ed614f9a4e481a6810b3cd2a5d28c4e4c5a681077c51e07782ce3c4821a383971e1f5a6820ead2f63f792e90b3c1de146971e1e5a28a3f7968250a42cb7c28f2e2578e0e7238c7647f9185077c51e6a08216147851a077813e0289e7201b816a26d899e38381e231d879607e41df1059cd6697401f) (ReplayFast.packedGroup 6 0x120805e70640cf244a20102bc0ae04780b600781264bf80ce04c9d5a63b81762d88cfe383821e887413303380ae047812602d838a141a2ae0858a969109e722ab81325b381fa92991d629da46104cc216910838a2a5806e8ab81320ab90ce7b14133085a4424c78c2d033c0ae047812602d80ce63b9d5a2df8b628c0838a04c81e21b98cee05a87d5078c0ae047812602d80ce63b89c904cc12602b811e02d80ce63b8cee3fa40cf02b811e04992fe0e2801e13c850663081325fe81fa869a3c29ef844a31d97fe078876e03384b5078c1fa06d939104cc01e04998c202b811e14180b60e28c2e8cf8b622df844a3cc971d049c0ae047838a049813207896ce30881fa4efa15a5fd41e304c812602b811e02d81f20b381e2915a15e07e8d5e9c2a0d1078c1f204780ae007a76a07841f304c812602b811e02d801e118808209281f2267a15e3b481f907cc13e02d821a383857e07ea68e35781f1092c11e04f80ae1188132747811e086824a1f497d69408ede92e42cf5b3813304980ae04780b604c8c7a0b3845e40283522aa821660142cf0b3813231e847e210811d0b3c13231e847e805801e0b3811e02b838a086a1623838e66305a2769efa0950d4e0225d3433f6848b5107adba24fb413304980ae00783fe049811e04ca45a8f09f3a9a3922904cc0ae00784628f081320b39ea104cc01e0b380ae0e284de17893b60f8412704780ae007850e141812604c846601b813e0cf81ea5b3433f99aa3c207adfae383413304780ae143850604c96ce0e2801e07a847e2f38df27238f3207e41eb5b380ae0e2801e2f981fa4ef8eb504cc0ae0478506143a66a049801e04c847e3208c7a07a94826f19a3e082999504cc12604780ae143801e11881323838082267413302b811e143850699aa3c1049c0ae047821606f81e6141838a00781263cc8be69144127047821607e80ae0478506143a66a06d812611f86368f0a10e80d9229049c1b606f83d2141850e3208c7a086889e6f195ea5f796a61b187626fc411f0ea835202b811e8bc81261ba81f9049c0ae0ea8352047a2f630680aa63ba2f20498131047c3aa0d480ae047833e07e86ea119845e9838c1a971433f10583aa02b8352049845e11980aa1639ce6310411f10583aa02b845e1198352049801e6108dde1308d3a5d281fa357a79a615833e04785f26d884be67c44c302b83aa119835211781263da44175b3801e02b83520ea83ff228845e1198caa305895661043ab10583aa0ff83520078802221957261598c237c84c211296c5221c1261058d39200c4165b3453f2d88b19105c3aa10580ae00781260d483fe899853e55c985637c84c220096c914fd6560e2923e51184c232d88f260b844a3038bce63ba3768b289e240180be4b98f0a32c43ab0ff812600783aa87b8886200970d0eac0ae0d483fe8c1812600784163759ec60eaa79a0cf43ff0d48126007985614f84c20ff8c9e51043ff0d4801e615853e130965604980ae0e2897e8018cae3cb8f6217883fe3838912841847d0ffc3fe50f497f0d4801e615853e1308d2914fc01e0498caa25f853e221cdde221453f14f9572244a106460847d25fc0ae305801e32a838a1058dd6377893e8dba3bd0fac3625fb43ab0d481266b043530d496ce82c81f90d4c3aa02b83ea25f8d4e0d480aa7b18ab29c784010d4c0ae04983aa0fa897e2e98351353c0ae04983aa0fa897e8f08ba702a8eaa8979f1925fc3aa007897e1058e0e244812605b480363084490fac3aa04980ae0078ba60fa88026838e0d310e02675a9805200c6360f5838a377893e9c6a02675a88010fac0ae00783da0e283ea59583e28f043eb0b383e92e9c0ae0f683aa049838a007841625f8e0e2448c423278ba5310d65696ba02e2be8be202ea1312e9c1266a6497f10581260078dde35895726a64417049801e8f08dae0ffc41655c43ab04980ae00783aa3758df20ff8d3a55ca32a5fe81f90ffc3aa02b81260ff80aa01b81290ffc1260ea801e37c9572375965602b838a12d43ab00783aa02b8c0e6708bce0e283fe595a02e8f043ab04980ae00784660ea8df231e888755c8d390eac8865b3965602b84660078bce30381260e28c8280b83aa520488702b801e0ffcbce0faccaa22143ab07a957104dc36a5b84127007812663081360ff83aa61584c20fa8e0e088844a9bd43eb04983aa02b81360078df23038ba50eac3fe04d801e04998c20ea83ea383822211287d50fac13602b801e37c83ea9298c410fac1fa0eac13682c83fe04d801e04998c20ea8e0e088844a5c743ab0ff81366c8801e04998c202b838a37c8c7635383ea25f8d8201ba25614898520ea919e972a645353cdf2310e32a08943ff04d801e04980ae3058dde0ff8ba78bd82250ffc13612ca61a02b8136358801e3758126630971e11280aa8d6a5fa05adec648a4137007816a615813605a801e04998c202b838a32a8c16361a2f60ff803600ea4b64f0844a5c38caa2e9416b))))) (q (q (ReplayFast.packedGroup 4 0x5d84629da81f105dc01e2f380ae0789c2a033840a66a80020d89b4205ac17605a9c49078c0ce02b80020d8801e078a08e712824a70e8daa51a83420d696a654681b606e82a625b9e265f7424b02b80ce00781e28239c4a63e98f62f38c0e09284f266082ce1359c02197865a1de8c9622042cf02b80020d89d7a8c8424b078846207cc0ae69f41e30de80cd04cccaa30089423618d7e144821a48140cf02b99aa000836200781e270e80ce70a8dca21c978e22b891a4c297a620da409033c0ae0789c3a66a9a0207f809610280020d8801e0339c4a36a84da9a185722f88906423903a07c9b7604e834206340cf04c824a0078caa033413302b81e270e99aa68081fe10280020d8801e6d08e8e13286fa9a58daa70a9c4a04c9fdd078c0ae680840a00083620078bce35d9c4a047846269f8cb60499c2a36c892a5eda542340412700780ae69f8cb62f38912340411f02b9a0271284da00799aa07f809600083626d0a2a2049908270a9032411811e0788cb677541e302b801e6dd813a24481e1092d17a21a41f374b801d033c0ae00780ce69f41e30648926271417708384ce049416b02b801e1409fde1fe9a7d04cc8de241a429049cdb23e4411f214888e) (ReplayFast.packedGroup 3 0x47801e2f3812605a9c29049c01e2f380ae000836250681327128342133967e06d96b9047c0ce02b99aa0008362007811e0499c3a11596ee36a9c4a08f98c269f412702b99aa98e80ae0499c2a03380020d8801e5bb8db24f09c49049c0ce00798c2049411f02b99aa680809603380020d8801e6d084225bb811e70e8bbe3728daa4209c2a712903224498c27f79aca2f8805a98b80d5047c0ae66a9b421088d7604740cf02b99aa08280ce07880ae70a9c3a37280020d899aa21c978e22b801e05d97b6259891a5e9417770a9c3a37280020d888725e385ee8f140cf033801e)) (q (ReplayFast.packedGroup 2 0x2a191c5000c0ae66a820a03380ae66a80020d8811e0079b424bf9c4a0499c3a1158daa5bb412702b811e033801e6d092fe71280b666a80020d8a33e63b97fa98e96ee50696fa06f96e5007c11e03380ae66a80020d884225bb941a0079c3a372821a70a401f02b80020d880ce66a8422) (ReplayFast.packedGroup 0 0x33c36258b962658a829a587401f2c78e46))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,17624447651900),(3,27952979976),(5,55399466),(6,72387552950988692995958288946182),(7,2310320030666225720),(16,1025256141130255059465),(20,14043220836918),(24,3697181529786830857),(28,2300445528026483864209),(30,529496370333706055060484),(43,34409087548),(46,17625668504263),(51,2347211541031923513391),(54,3699591022661129),(55,9293627408785417),(56,14661586334353),(64,15965644989061),(66,7611458537465989),(67,13833189533829),(72,10351222444547111),(74,4494080693535837316),(75,1163753641890677153403524),(77,13766462820377),(82,32250060864),(85,53304491),(89,28105070217),(91,104592),(95,32274470565),(96,17205419926675),(97,1182883606523211701777),(98,11759356201950751),(112,4600509435796597892),(114,3735818307338051204),(115,2309343970943583196292),(117,15973968859812),(118,14321488060063),(119,620176422372982130066685602),(121,105667),(122,20438876176),(123,8742248285573317),(126,66711681),(138,1035019521879137340944),(145,14588946967061),(147,2291799533877179003028),(149,2217814469082947341989),(150,24472538767),(151,20218439296551),(160,15828877396617),(161,28501422229),(164,1182883749942779748414),(165,7755433906367141),(167,31871062732),(173,6838365632402564),(174,16588954484369),(178,53561999),(182,13766483585673),(183,40183944),(188,13353362459780),(192,1912738515754624294532),(199,19495186975),(202,21381065870),(203,25543128214),(204,51181633),(205,25543126158),(206,34279874207),(207,4186672297880359484),(213,3511010781703863309853),(217,39919633),(221,10280715587439108),(223,10492584982748682),(224,21035421296149),(230,11970670340647492),(233,24203315844),(235,30645766788),(236,16513910210589),(237,30648912516),(240,10347922430381574),(241,24754744250937),(242,1705716888382521411653671),(243,39489129993),(247,8984614882062993),(250,66650689),(251,4403548629337726596),(253,4006810749039628455),(254,15829952975015),(256,15829951401606),(257,15829952974470),(262,12674084645129765),(274,8175715633625129),(278,4258020146002547209),(288,9293627406422532),(291,31452649098),(295,14318928742480),(305,20217232912935),(311,32275028708),(312,2198916166027973785647),(313,13238136257932841),(320,62740111),(325,25547327118),(335,62246604),(337,17143540567204),(349,203625),(350,12709263507476496),(351,32125832847),(352,26757124263),(361,16654588274322),(364,3392979916565015077),(365,3392981027888591413),(367,4618312934497517621),(368,27829026457),(369,16792832002101),(370,10464695431184),(371,16792828323893),(374,34156380737),(378,39919681),(381,22292118931989),(385,58554549),(388,32931145365),(397,34425137384),(402,4258095333309968439),(403,7048441747546249),(404,1583064343237208938662932),(405,17074698102813),(408,25549431974),(409,6795834684626469429),(413,15898807721622),(414,6415121008323112),(416,2226585613083045338250),(417,2310108438557649437),(425,27955371141),(426,6777820216993808949),(429,12392094298681),(433,16520375738944),(434,17693038444175),(439,2356399941743474735258),(440,1050398291187872923983498),(442,67239607),(445,7826077127376555),(449,25550742698),(450,33460399240),(454,34272269471),(465,55617612),(474,32936921749),(484,34154283585),(493,62980636),(494,34558303981),(495,1173624208233972661305),(501,33330102824),(507,605636534121103834003544),(508,529930752758689994657289),(509,22280832846357),(515,8072368135432852),(519,14595962014340),(520,15695473642116),(521,15696547383940),(522,62236869),(526,4493727689787934865),(527,7084107420474503),(528,43327631),(531,15833181032070),(534,8317830725400593),(542,8212343525023881),(549,8741766837915785),(550,27425317001),(555,15970888681608),(558,6838846670838916),(561,12942107244600),(564,1140058600723395237196420),(565,16592989691590),(569,5984586550283639364),(574,32274486981),(588,22962927866382),(591,54625934),(593,32130567823),(594,16383207118022),(595,14321487285390),(596,16383207117966),(598,16383071587470),(600,11687544348774980),(603,8458428900761152),(614,16455282543241),(628,44911248),(629,4258022895184261641),(635,79512),(636,4402950633113561660),(637,11970670340647444),(638,11969020535539732),(639,14661582138504),(642,181065),(644,32935873173),(645,32805067465),(646,15147331848340),(647,16797136153241),(648,16796599290004),(649,16797136160916),(652,4512337624334895),(653,10915890115400217),(654,66968735),(655,8319479991793701),(662,21911371328),(664,16589228957329),(666,4511353542591983236),(672,11970670339854868),(677,28362481289),(678,13238136269205017),(688,67239583),(690,15102491771835418),(725,12886153900104750),(726,62235273),(727,13237654829437496),(749,33317486617),(750,73863),(751,39487557135),(752,33325903936),(753,10774465702553106),(782,15971291318920),(785,12674635349135400),(786,213845),(802,8742248285556901),(804,33327476800),(806,27955367951),(807,12938356226065),(812,64087735),(818,17480965242513),(827,15968187217961),(833,63036108),(835,33348972656),(839,1021953249555268367619208),(842,34136982062),(845,10874337132047),(847,4582917176188788288),(848,17475986554909),(850,3898618669983928453),(853,16592452820682),(866,17487022103726),(867,34273576095),(870,11773486375055),(871,17135759089305),(877,27433194121),(883,11564209945104),(889,22590017565),(895,4602449121967710370),(902,19359891996),(906,17281260293270),(907,17212950832818),(915,1182883855705268844573),(918,55390856),(919,62232689),(923,4602449397242234018),(929,33350330548),(930,21238940188),(931,16317296233608),(932,11759150178275854),(933,49903779),(943,4294759441364491396),(945,8142461599575702),(946,31725246529),(953,13238136269230136),(954,1007656318752479142023302),(955,2310108441117499448),(956,2292234987059063352),(964,32408962705),(965,8142874722520726),(969,8670639898856598),(972,4620673727438872226),(977,16035841395349),(978,31733938340),(981,13378874294458428),(984,4494115958587740834),(988,605636534121097378684445),(994,8738116372296244),(995,17626477227246),(999,17557085609150),(1005,34290114223),(1006,34156437633),(1007,2346560696264755838036),(1010,13449174320472655),(1012,22831664503370),(1014,13449174318350895),(1024,984109663875323186975876),(1027,8811376985606810),(1028,24206192789),(1030,1995748864086720455825),(1031,32257941532),(1034,203529),(1036,207625),(1038,199439),(1043,16040144767620),(1044,28506688165),(1045,12528168234012),(1046,204577),(1048,201509),(1049,2165675699789123087),(1050,12390729279516),(1052,524607676662008246438916),(1058,201515),(1060,10877037198365),(1063,5316783586016496644),(1064,8178677569393288),(1065,8812409389685402),(1066,213813),(1067,10874888945692),(1068,215863),(1069,17063668121629),(1070,204601),(1071,24199113355),(1072,199487),(1073,1025597568283200200196),(1076,2021522501789294601),(1077,201541),(1078,8460704581505189),(1079,8811378329094810),(1080,208709),(1081,215881),(1084,213837),(1086,1163827537165161588667027),(1087,211791),(1090,217935),(1091,17279518606507),(1093,4477021452532756),(1094,310085905486925885401491988),(1095,8811684600393),(1096,605636533943530016765972),(1097,34290622111),(1098,7508385767961233),(1099,2310141560949086746),(1100,199535),(1101,208745),(1102,215929),(1107,220001),(1108,4258020146002547237),(1109,7155734524663464994),(1110,2021525599668948495),(1111,2300968191668238225449),(1114,17144231334569),(1117,12527377609257),(1119,47526547),(1122,8495403609958545),(1123,217969),(1125,12528167971869),(1126,22588497960),(1128,4602449116047688857),(1129,14317183640199),(1131,3843903803834835594),(1132,603204246493442935081223322),(1134,603189996239213113677253764),(1135,4439367835568378503),(1138,6854100417667192924),(1139,2310249451334429213),(1142,17143959761079),(1147,8744180424269),(1150,99984),(1152,12391424747549),(1156,17068640497729),(1159,33616415),(1160,6886012573481468463),(1161,4512205958834717),(1162,81048),(1165,4475040791719608350),(1166,8740314044203038),(1168,99998),(1175,51207214),(1177,3824198903642761244),(1188,31182112809),(1189,14589757521949),(1190,23529861774),(1206,17068644167745),(1207,2851421384130754590),(1208,14868013200017),(1209,2272956331814239162006),(1212,15831159361167),(1214,14872049183365),(1215,32122162831),(1217,8744182537296),(1219,54875785),(1220,73353),(1222,34132786240),(1227,8494304110138001),(1229,26130479638588),(1230,13238136261078581),(1236,33476143769),(1237,66650652),(1243,65111672),(1248,2292234987869616190),(1253,22995357327),(1254,34288797329),(1257,16243072464952),(1258,15970888659601),(1262,26267918594670),(1263,65111681),(1264,62773993),(1265,1894190602793263113),(1267,3898158517912150148),(1272,23391656976),(1277,28491950096),(1285,16996028190855),(1288,17488077193768),(1291,7259957195743759),(1292,3284752522136550928),(1294,9024753373896354),(1301,8777843493670038),(1305,13378874296033821),(1310,20438876188),(1311,16516072398876),(1313,65077788),(1314,32132910735),(1315,11566118359068),(1318,6414017338044956),(1323,4512337624329775),(1329,8776605868591748),(1332,26885001280),(1333,4348802641728185489),(1335,27420301340),(1336,8738116372300345),(1338,16516068180504),(1339,8738255421866553),(1341,8738253811249704),(1342,16860340898436),(1343,26336763616841),(1345,8738253811253817),(1354,34274895007),(1373,3912690118434313),(1375,32256352296),(1399,8811378329098389),(1402,32260022326),(1421,16513910211100),(1430,27955369608),(1431,3826349694823768708),(1438,3284542377171382814),(1456,32257953857),(1459,65134721),(1461,524930602805904386298886),(1463,4473985939682913308),(1477,34156380700),(1478,32250060816),(1479,34135409192),(1489,4511848055746157739),(1492,6415945658826809),(1493,8738255421894713),(1494,15970754441873),(1497,4402985264509692548),(1501,4492423457056567953),(1504,14045646463552),(1505,7261735436189713),(1512,28494047261),(1515,5922472849383561),(1521,14252498304657),(1522,1163919967880626135184022),(1532,8139638313653380),(1536,13449173917819502),(1540,41494664),(1541,4759500312589111812),(1544,2292127438123074103),(1545,9059457927859368),(1548,62740135),(1549,28636426899),(1550,6633810856246825037),(1552,8425032321159844),(1554,16447353737383),(1555,22559079964),(1556,29979923620),(1557,62217387),(1560,15352409966672),(1561,1182883749393023934526),(1563,8606197260308),(1565,17622165964928),(1566,2292234984097606173),(1567,3826243861036171294),(1569,15964957594121),(1570,17143954774724),(1571,23398797477),(1572,7507624618439313),(1573,34290658479),(1574,17556413734078),(1575,28635902600),(1576,93848),(1578,33350340308),(1579,17625670315673),(1580,24203315849),(1581,4169151857929825321),(1583,2180467588098120782405),(1584,62214309),(1589,10947106513543),(1595,16035036089990),(1600,1210921497125842099141670),(1601,605560291594878335381218440),(1602,2236405611060827610786),(1605,7755433906366629),(1606,14246312750225),(1608,24203053705),(1610,17625670871253),(1611,15965241806889),(1622,47278238288),(1626,1921998196476869644842),(1630,66928281),(1643,4348943173466542737),(1644,17131724417160),(1647,17625653529225),(1649,6849983777411741756),(1650,8811378329070224),(1656,6626366581143599),(1665,24206467446864),(1667,62235280),(1669,21380014217),(1670,4348764152375090314),(1675,6626916070092853),(1676,8175715909400617),(1677,3771846210603000457),(1678,3284754245112636038),(1682,8495816744976017),(1683,17474108293136),(1684,2254761506879107541584),(1685,6626366586899492),(1686,24206331129933),(1688,17546997218948),(1690,25277581368),(1692,2310107477431054391),(1693,15968196184168),(1694,31724754084),(1695,17617463625856),(1696,6626091433228329),(1698,8386823752571957),(1703,8601229862164533),(1705,53565065),(1706,9023235363504169),(1707,16243347245118),(1715,1163698193149439382459524),(1727,9023439096567869),(1729,4620283948412502069),(1733,104595),(1736,32397664910),(1745,1173364106617298383871111),(1747,16513104904728),(1758,12942122175525),(1762,8317830741678160),(1769,2365476517696717479465),(1770,2356470166586377715354),(1773,51195968),(1774,8809174059529365),(1775,33477200549),(1776,45664479764),(1777,49903681),(1783,9023791707558575),(1785,17205419928211),(1786,4476029744871474833),(1817,4295746327935242320),(1818,1182883750150548782136),(1820,16383071298190),(1821,9023445001364045),(1827,62496963),(1828,16654588274325),(1829,17209723298955),(1830,33468279455),(1831,49888918),(1832,2264058029776903963819),(1833,8775229330510472),(1834,8777498686231176),(1835,6731161883663384),(1836,2226803125832959739034),(1837,34426707134),(1838,27025814161),(1839,14252499099295),(1840,13449243306257967),(1841,16383070510219),(1842,11687544483519044),(1843,195425),(1844,53578378),(1846,13833189533841),(1847,8425243860378778),(1848,44900484),(1850,17279518606498),(1851,33734350474),(1853,4476030912020434056),(1854,28361698446),(1855,25549433510),(1856,21917368860),(1857,8742249091680456),(1858,53553802),(1859,17556950045337),(1860,34273585817),(1862,4476745910892617),(1864,51728549),(1865,529875304121149771747844),(1866,201523),(1868,27432946341),(1869,29039080084),(1870,17070915092508),(1871,64317605),(1872,51734693),(1874,32931145381),(1875,33461973652),(1876,8354875116201114),(1877,199463),(1878,15828877659791),(1879,47272101),(1880,31328409797),(1881,17614233468969),(1882,17625670869705),(1883,104583),(1884,3947873819172879),(1885,196477),(1886,93855),(1887,213885),(1888,17075106320552),(1889,2292234641039718455),(1891,13449243308617247),(1892,13449243308622391),(1893,17136699140758),(1894,7085618310226570),(1895,211839),(1896,26267918565943),(1898,3500503713503057028),(1899,21380014731),(1900,33468265108),(1902,33460399252),(1903,16587612308639),(1905,13081981577898),(1906,4494221511301360290),(1907,4258020139957767689),(1908,53565077),(1910,2300590312476094567558),(1911,4602449119008883874),(1912,34290130079),(1913,61165221),(1914,8989294401258658),(1915,8777913827689634),(1916,8213862748890262),(1917,31320002725),(1918,27971625607),(1919,5912916810046411272),(1920,14321488055943),(1921,31989778062),(1922,16523999661733),(1923,17475182034968),(1924,1107159247668909791855770),(1925,14252499091089),(1926,24206465349705),(1927,6886012574027243039),(1928,23932512403),(1929,66928278),(1930,3511010781704006969885),(1931,7226153400614545),(1933,8989020060222626),(1934,17143962096279),(1935,28635905689),(1936,27418236041),(1937,13449243309403679),(1938,2292234983697579068),(1939,3500503712831706249),(1940,2310107476485237277),(1941,27017948305),(1942,34273585823),(1943,7226149638316678),(1944,7472842073741888),(1945,28635902614),(1946,28636441241),(1947,64828040),(1948,26887659145),(1949,48053902),(1950,3843905110712587398),(1951,17557086395582),(1952,605552928134196686523414),(1953,3897948306243662481),(1954,49888921),(1956,13449174320455215),(1957,37819529),(1958,8953355324478158),(1959,26749511816),(1961,14321084347025),(1962,16588411839118),(1963,8495820638098089),(1964,5916930096207273545),(1965,17551303466638),(1966,1995748863674000417418),(1967,8811378329098372),(1968,4348800437873095313),(1970,17139653766809),(1971,8951001918504988),(1972,22553967759880),(1973,310076433066994231655051324),(1974,17625670870741),(1975,6777925769841634857),(1976,15970888659592),(1977,53565060),(1978,6838846670840452),(1979,61186757),(1980,20433633820),(1981,27019522705),(1983,14867740567176),(1984,12428067177802260),(1985,2198898610675049374340),(1986,17557086397166),(1987,1796800323162938719647804),(1988,2021525393510518287),(1989,3898336713567707784),(1991,4477021452532792),(1992,45956750),(1993,45956753),(1994,8177645567419016),(1995,4439684908055106198),(1996,17144231355081),(1997,28628559496),(1998,33468265096),(1999,9023511049357440),(2000,22962928651278),(2001,16383207119558),(2002,41757838),(2003,13449243309435966),(2004,26267918594622),(2005,6836922120737924),(2006,8807521751572),(2007,605636478632801317969422),(2008,53550724),(2009,16588827087505),(2010,586208347920316431466054810),(2011,32946379498),(2012,14595962014361),(2014,14252096446097),(2015,17144227410085),(2016,55617565),(2017,8742592823273672),(2018,26267915415087),(2019,7826077127370411),(2020,4367980190407951522),(2021,2309344500498018405508),(2022,2310319545736008239),(2023,39133322),(2026,13449243309436014),(2028,14321486209675),(2029,34426666638),(2030,9019728522706985),(2031,2226532450392323469969),(2032,27418238596),(2033,30655221957),(2034,1376592541934089710136),(2035,11694761639452237),(2036,26745981390345),(2037,66928270),(2038,4186388964260782212),(2040,6781620610626283608),(2041,29032788616),(2042,181071),(2043,24444431391),(2044,28507736741),(2046,13449243309407287),(2047,17006110003857),(2048,17625654309493),(2050,22722979985),(2051,17556950077656),(2052,26199330175049),(2053,17625670345385),(2054,1145039635637045798192270),(2055,15965644468881),(2058,22967089928777),(2059,2365785690349556040866),(2060,32939020485),(2062,28509049029),(2063,27017947281),(2064,22831403409485),(2065,39909404),(2066,29039080072),(2067,16383207118025),(2068,8706511870202504),(2069,34290130110),(2070,6777925769841634869),(2071,37822084),(2072,2273100658525699920039),(2073,8848352762501812),(2074,33350340276),(2075,1182883853432964804127),(2076,16520344541760),(2077,8989158426897049),(2078,8811376986659482),(2079,16036109831813),(2080,8812267649982106),(2081,17133872688273),(2082,925417295729187999923353688),(2086,12048634290823),(2087,59861157),(2088,31855302287),(2090,2365785690005681306786),(2091,17555867409094),(2093,16589230792334),(2094,62741675),(2096,2310320026237037085),(2097,3429362634219926671),(2098,4511379712940617),(2099,3500820990655270020),(2100,6415535634976902),(2101,34287992462),(2102,2309719623093490190),(2104,8494304916230792),(2105,2310249386641485844),(2107,2310108442728112184),(2109,31856872068),(2110,34426707103),(2111,1182883608655535579198),(2112,34274890911),(2113,31871047845),(2114,32930613892),(2115,64309909),(2116,7612285319457925),(2117,16588423123601),(2118,13378874296015389),(2120,17479206497820),(2122,8460701361315983),(2123,8811378326978195),(2125,17555867406990),(2126,310076423789508079160162360),(2127,1792546448899089960068),(2128,49888915),(2129,14321487258247),(2130,1182847685273247051831),(2131,15969947823752),(2132,49888910),(2133,8847524773337796),(2135,14179603914374),(2136,62220453),(2137,3500750621911618697),(2139,45953169),(2140,29031211655),(2141,42762271),(2143,27824829073),(2144,34289608373),(2145,1922197201079376878724),(2146,1922197203003926977668),(2147,2310317276246859278),(2148,4403268670215762066),(2149,4403268670215775896),(2150,17626465926319),(2151,9023791707545257),(2152,8495405234754184),(2154,8460704186473646),(2155,1108825956367881740297),(2156,8777708593296017),(2157,27425316996),(2158,28642218613),(2159,28103221391),(2160,24206458788425),(2161,24206465347661),(2162,24206458789965),(2163,4620674419198098594),(2164,4494115953346693256),(2165,28501420690),(2166,31856873637),(2167,17209722251920),(2168,1792384318899919327876),(2169,31853726340),(2170,31853726345),(2172,7048439730082438),(2173,8742248285587529),(2174,8458019400897052),(2175,53565093),(2177,16524537583269),(2178,31326309001),(2179,8777844433971881),(2180,2292129228188062270),(2181,14657823253125),(2182,4512343404355149),(2184,8777497073758865),(2185,4403017963148443672),(2186,24206468493392),(2187,24206468489289),(2188,24206459838025),(2190,16038668087956),(2191,16589229740697),(2192,16592185695949),(2193,6886012574018337839),(2194,3717134510257938052),(2195,16245767637147),(2196,31451860623),(2198,4331810036355540122),(2199,17625670865049),(2200,22590029864),(2201,34290918126),(2202,7258857692533897),(2204,3842321375841801),(2205,8988677405264034),(2206,156425),(2211,16455824414833),(2212,32253730880),(2213,17001680832648),(2214,4757809466641222660),(2215,34154283584),(2216,20218434833935),(2217,8670640303837831),(2218,12674015933009960),(2220,4473915582615677481),(2222,16447352950406),(2223,17140997254809),(2225,11566095552542),(2227,22590030376),(2228,5921428476284937),(2229,21244183068),(2230,11566118371368),(2232,14595395987520),(2233,16520780027977),(2234,2300626340513438048906),(2235,8953974465326761),(2238,19359891485),(2239,33081648821),(2240,12530342776463),(2242,6886012574027259447),(2243,8777708601692817),(2244,20433633309),(2245,39909440),(2246,32538655),(2247,41482304),(2248,11978412153885),(2249,15829951401609),(2250,31320526473),(2251,8388132512546449),(2252,15969947824776),(2253,16378768200327),(2254,8599858837792901),(2256,45956758),(2257,2292234984097075741),(2258,28642194053),(2259,51199040),(2260,17557086397135),(2261,16039733695110),(2262,16448426692230),(2264,17625662188185),(2265,17071072446105),(2266,61164169),(2268,17556937981593),(2270,8988952414477986),(2272,59855013),(2273,61165733),(2274,4602343773653261986),(2275,6904026835098589276),(2276,1206504512910824237257378),(2277,17475182034973),(2278,6977933679333511),(2279,2256100633561035289),(2280,22962928652814),(2281,33350313637),(2282,22967089927241),(2283,41756302),(2284,27017947271),(2285,34409087041),(2286,42810433),(2288,66707585),(2290,17074032578728),(2291,28360124552),(2293,21918941724),(2294,26213909020),(2296,586260312361920717789430946),(2297,4403832713893959722),(2298,4602519490029769378),(2299,28494080658),(2300,41759295),(2301,25280464532),(2302,2292234983697578041),(2303,7048441742037636),(2304,27835835019),(2305,1182883855495896014910),(2307,8495335842613384),(2308,34290655384),(2309,17075377134292),(2310,13378874565255709),(2311,32257925166),(2312,24206458789453),(2313,16796194531993),(2317,32939022533),(2318,8668436842228871),(2319,33350342356),(2321,33350342324),(2322,29175148210),(2323,8601229862168684),(2325,11978433175174),(2327,17074703667395),(2329,16455154094728),(2330,63036135),(2331,8988604112669841),(2332,4348978564537336986),(2333,2356327461936969899682),(2334,8671741968469127),(2335,8174822958895239),(2336,3507191623460580272700),(2338,6777925769841639991),(2339,12599999410835),(2340,4349860167100485285),(2342,11688989203405386),(2343,8495682663063215),(2344,12599196731528),(2346,33468270233),(2347,8354461990884038),(2348,24609382057),(2351,13835337804948),(2352,3500503713100407434),(2353,28501436053),(2354,66968759),(2355,62971921),(2356,34288803511),(2357,9023792384938641),(2358,17557075357359),(2359,34288791215),(2360,4406377426481205),(2361,2180108781720246972981),(2362,529875341137587553456132),(2363,1182643179879890703420548),(2364,13449243309403695),(2365,7826077124484267),(2366,3844293517493483153),(2367,6777925769837701673),(2371,29043274376),(2372,8813030684322482),(2373,24333586565),(2374,24337789573),(2375,32274499747),(2378,4617537911378954249),(2379,2217886527369829000346),(2380,6777926045390630453),(2381,2198897693405173809182),(2382,6904026835099888157),(2383,16588827079313),(2384,16383207119502),(2385,16383072362129),(2386,17695196176079),(2387,2165675696575500297),(2388,16519555752512),(2389,14175560831552),(2390,8601229863741500),(2391,3396511017660887113801),(2392,7261743894270016),(2393,22984404014153),(2394,4475040379402747928),(2395,27425327760),(2396,8495820644393157),(2397,6886012574018330143),(2398,8777498014091400),(2399,3284542377171120670),(2400,2851632970591404056),(2401,6849983777409636924),(2403,13449243309431870),(2404,34290918071),(2405,8740309615018012),(2406,17143540566152),(2407,6849983777409644604),(2408,16868814727348),(2409,32274499755),(2410,15973968859784),(2412,34290130095),(2413,32939009701),(2415,62750379),(2416,24200642612),(2417,34426711278),(2419,3529349439522477219342),(2420,41759374),(2421,2310319818868554799),(2423,60904099),(2424,2365369490963500667452),(2425,20217226874383),(2426,17625670871193),(2428,2198916836731160961162),(2429,6853818942959695932),(2430,24607800977),(2431,4258024956768579111),(2433,31320001161),(2434,31326310597),(2435,8178604277584548),(2436,10736186664427529),(2437,44385928),(2439,55679069),(2440,917811686245523440345743),(2441,1002472152176652885456912),(2442,32936923333),(2444,1211282129203047132136610),(2445,6849948453312692796),(2450,81040),(2451,2183901134748418616),(2452,21380013195),(2453,31863181509),(2454,8949980403936398),(2455,2273154701721228365991),(2456,16034633436815),(2463,16455824417484),(2469,1894366181060255759),(2473,21381067406),(2474,33604322970),(2476,33467740819),(2478,16513104904221),(2481,4476534776955439),(2483,34426712735),(2484,2310319751894438447),(2485,4476740934335502),(2487,17478940131380),(2491,1108825958292836601350),(2492,20217633197577),(2495,17624595026001),(2497,16593392080073),(2502,1211226897445001604727970),(2504,29031207047),(2505,11971292036370964),(2506,17625670346393),(2507,4493411031109430934),(2509,54353567),(2510,45956761),(2511,16796192172697),(2513,9024342812893353),(2514,4512342189841934),(2515,3811562971044455161421),(2516,17133874262673),(2518,14664815962777),(2519,30645766805),(2521,17474107506717),(2522,31854513807),(2524,15146924716692),(2526,51195969),(2528,99933),(2529,28491950145),(2530,17614231327241),(2535,9023442328813628),(2536,26213949505),(2537,12047289496209),(2540,8951425245180533),(2542,34290918047)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29879,get4 s29879 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29879 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c49e1a52795f657f95962a49cbe87194dd0b3c2ce22393224c98619223e41a4709d9e206e3f27fe42cf0b3835a54042cf3ca8b123a8a41a0d791c24749d9e453a30a7e28f6e786835a54494e6344950a8cb93d5070d7de0b381c11e3dfee5a4414b5dd8149186d77623c41db543899e54240b302c802a3ee81da324a292186921e5a4461b2a38f2a2c4871e337a59e47091d2487a64a767914e6008fca7e2a1c6344969e94d9685076d7e648796b102cc02a3ee8b1202c878e07081da3ca95d6540977a3a68a8e18688f11e3cb1234397de5468e9a2a38f2a052861b7a2a17e7bd87421b18291076c0b200a8fba2c4871e0708f2a337a59e47091d2767914e8c29f8a7fe87420768a8e2d3a1c62659e8a22393d5076d51e5ee85c25ce41c3549a73a14d974102cc0b200a8fba0708a920b18b121c782ce3ca8cde96791c24749d9e453a30a7e2835a2d3a1c657f9596537895e07642cf0d69611070c35a58140b30d695d500ac0b23aa82ce0d881c21868ab21e39d0e00a8fee97a9d6a18793ce4e6a3d6468478f07082ce0d8834e1589551186c1c248a46030da94b1070c0b20b386021868eaa0a9a3722ac83620db9dba09b861e3c7878e47c81c2407478f9d48b19186ceaa3fb9d4e187a5e9180c0b20b385ea9ee836a7c994e90b3c2ce18680b22ac9d0e3aa8fee97a9d6a1879d4e00a93ce4e68c2e468402b00a802e46842cf186897e0ab8ec22d4881a2aca64a76c82ce4b886021e397ca25f861a2ac82ae3b08f1e1879db925fcb522f08c420d0897d325c53615696b9310d6a6156967d30be1764b24c2329fa2e1306ce723c0a0a92f0c61a2f092720d79206044a6152f0cb5299280b23aa861a2aca20e2e98112821a00a0aa86168344ba73aaa37a399a3892d4c61a0a980b23aa878a7788336140871a180931266c4b1b5dd9ef62dc8b823234a237988745278c9de2a892e5186c61a48a488f543898e25e888e542499f0d78b4e4f5897a223de16544461b223861a26794da9ee855a546499f223a7ba186835a25fd606156956d186d22a7968619223c88e2f0461b02c8eaa267922e25f8e6639c861a278497f48a8956546897e272c536539499f02c8eaa2678e6639c861a27289e38de922a3aaa6ce7788f0261049cb0d69271267c0b2255899e0d6960614d9595267c0b248a897f1e18f363aa83068d0a6aa294a391255cfee805492f3818f86384488f3b3888d07ac36607a49070f6847523cc35e51440b302c87d2223c0b2206888e65e8869223c0b2206888e0d888a314b95b1223c88e20680b24498fe60c7836a533488f206836202c8e1921ac3623a2481b02c960e206997a8c4481b02ca31d040c3425ab40b321a881a04080b2449852e56b486b04080b2582481b04080b2582827b0d39555040c27a65e80b2206834e040852e54c410302c8102206834e09e9d1254e86928b5924a493871e625886a29d954633aa14a799954d206c10202c90ad09ec27a02c922a449880f0da839b14b949109ec39a04080b21c7927a49c949e0c7953e1e28d8e5758ac23ff827a33a9e2e57e427b1a78e9e1e2927249e8a8e2c4a13a38ca5968608a3a7899eea89d8a5209e881a288439b02c9479040d48602cc36202c81020d0997a5aa410302c997a04080b245f9d122cb83623f38a8e992939a0d092ca5a4880e26f889e22391aa46d8c4a453839a1968aa64be9e660569da90e6d2ca2a38fce0e687e60579e5e056900277e85ee88c969d227ce329099239223ce9e7b78ee259f8c26044a00a185847d21ad17e625815a2938a767ae480f0d887fb5a685fe260a53e17b45ff33a8b2e2d3914243c9d7e810a119040c0b265e96ce0d8810248796a614d9685040ca8e3ff96ce02c8b2e0d8871e1fe878607985fe5a992ca5a78cde3cc897a2d3914243c9d7e21a8f565a6810248e45ff5b3921d040c27620340b33cd836290480b24e6888e48a878a0c191269aa9baa0d68ac228ea1527ba8de214081021c694da17f9291223de5a48a40b3904a64a7f5912628e9e2602c8d5e85748870d09091220ca9e8ce486b25a88c23f4480f2cc880d1a1ce9e1a14803158852e907468b5b7868a1a495811fec786866429b3ea82991f4d66e0d897e11dbd64a0d897bd1bed7da0d896651b9d6ae0d895591aacfa639346977b3960519adf527fe9779199c36257c9e4a579465f4d183624a1465b5a8836255345f350283624f645ef5a5836255042cf3ac82cd178d45a0d893f10b3dd360ab82cd163d16a320876a8cc45135d49755143c2c645d86965de45075bc831e59f44d7960951d130c82e24b44b7502947651c94524fd9e462c783fd105c96e34f43ff75da59d0f8c9de94b43ab75f81250dec50285443530c795510b3c60219a429b336a585092cf2a3a686661aa423f2a18e462c7912107cd17653d417751c81764fd41e3549952254581773ca9f5275d812505ac75654c41335e89601049cb1e92040cf0d880ce566411f56b967234c9645) (ReplayFast.packedGroup 6 0x27a90f910cc432749461b6de9a55185ddbe7ef43ab3f59839076c42641941c30d88689049cf3e82040af3e880ad033e1c6076402b90797425cca74a5cb401f00a80ce00786f9033c01e070886a00781c20d88e1a00a81c20ea801e1f48306049871e9e99ef678fa5d285f9e8a033817a1db87429b543ab070836200792b24ab888e04941c3070801e8c741c304982a68d0801e583a2fa070801e1f48e9a5838b1600a81fa5cf81267bda17e5e59f9a1db41c3049801e1eb412704983620079ef1049e316007c02a049801e02c834e00a8126007931902cd55e0d896b1007c01e0d3801e07081260ea80b112dc2ae76543ab45f8fae0d0a64a487a34e30b960a2ac935258084b65759db24b8861e0ea44b729f89da3ca8fae2c48ea2763876281b829247791ea20b895e312914e88895f688c885657f89fa7ec8242930401f0708fae0498b1202c84b60d8871e992861a5558616553a3fa00746170d880e2185461b99283621c7861a38c861e7619db254e461b0d8a1b2185c55254b44b704981c245f8f2a3eb8b1202c802a1c7a64a12d8ff25aa8e9a2a386164cd9ed647091d23099d9e45393ba2d38d129bf46175aa8a8e54f92d24b28e3222792365a6827628785fe2598ad625789825a785ee900a146220804d12dc12699281c23eb80b21c784b65a1861638c861e4cd9db24709692767a4f1185d68686c852a59f44b74d4865a29f953e4b492ca1fe917e26f815a79382de98882250eacab20ab8d9e1618eb24769f3a19b80e663b41c348a812700a812607083aa0d8861a0d883069e9852e56d43ab070812600a96129d9937e4de917e0a98306635a7a676b88f20e6e51601341c3049802a0b384b6049c1260e681c23249d7a1c7836e9ce9e3e50c8c41070c1c20e6c12600a871e0e69ef67a2a5d285fa73a75e87420ea9e3e0d88f2a2c480ce2a2861660889725919e4a58f46170d8866657b43ab2ac93127f9439b04983620da9f260e641c317a81270499e3e07a802a0ea8ff202c86165828a8e3a6949e3ca8fae2c4871e6289f2657595961a7875e71a866a0708291185c3aa0498fae1c798a20d69f2605d950254794e638c8f710eac1264d481ea72680b20ea95d6185949d0eadc9a0498e7605dcf2a3eb835a7c994e6540875e7fe91de47a9d7e453a11a889950e88b89723409511049c6da1c7812607a81333ca8fae7a29d7a1d0817619a835e477960a0ea9601049c6da3ca8fae2c4871e04c9ef675e9e8a85f8c221d0866a47791ea75f914e2d38a2204987935e489725ee413304c8fae1c798a27c98a361e48bb528dd49e95a951e5398f7254046db1b68a36324cab22f0c2a66859fe528dc1ea1b6c6da2ac9fe64c4a5d11b6c0b2324949e72695d6185cea22a49c9a49e92723ca8fae2c4871e7c995961d79ffa0a491de478895e75f90b24cda59e28d8e32334956e31e9e3a3819f4a7279dae61081aa1b686162f04c9302c8f2a3eb8b12628835a545950229f8ea27c994e61d79ffa0a491de2579d7e846950e34095127e68c925424d0306e97c629c9f49324df261c78c762aa9f0e29d8a6e3ab9ffe7d288a675694da7489291310c36298993fd0b3c3620b34bc30e7a13d104d95e6538412662417705d946d2d4dfba8c99d652c6d0ba40b499f3648e05265cc16383480326f8e0a3838c4e7e441c3477895e3099d7e97d8e1102cc1c202c86e60d3a319070c02a02c81c21bed7ea0d89675070c0b21be81c29ce80b2200836215295b1200c0b200aa3c2070960e8be9e3e974a17e05e8801223d77638647af4dd93721eb960d070c0b207080b281148035f3a74a5ef47af5dda2f9070c3628c440b322387ae0708fae02ca4ce200971a343831e75e96a60d8955125fdb4e54648f376b8cca79347af02c87ae200888f62880b1200c02a76c861e3fd98ad1ebc1c23eb80b21c798a20ab888e0d8834e0db9e6a23c88021d487ae007865a4fda5fa56948f375e9555223c0b207098a279a82ae3eb8b12223921e75ea64a48d9e567469695223d60a75e90b5200cb120db83623ca8e9a792a2124fd9e5658747933ca8fae8e7801d070c0b200a81c20d8834e75e955d070c02a58481c235044b700a96120d6952502cc02a02c879212d888e0da836252c83620d395529ce8801223c3622c4871e2238cde98d91c27678fda0db95924fa9f26415488f3ca8b121c79d924779d7e337a63512dc0b20d8802a12d9669186c36e50144b715880b10b3c36a52f414b0d8834e55740b302c802a8f0814a8a4802a02ca3c20b38f2a0528b121c784b65758cde96791c27679d8e54f44b700a80b23fda3c20b3814a186a3624658f2a2c4802a1c78ea2337a41a0d784b647091d2767914e0d0a30a7e28f6e786969e5a18d125a581be71c461b00a80b28f0814a48a42cf4c6814b07082ce4d7936605282ce9ae96050b3cf2a2c4871e0b38cde96791c276795d68c29f8a18695fe1709595186c71e2c48cde96791d245391c27678f2a8c29f8a)) (q (ReplayFast.packedGroup 6 0xa441337569cfd04ad46a9548d224c14073033a73a00a81fa03382a60d881e201c97e651d97d20c19dae75e98d65df86865d8917e793839901cc0ce0d8812a04c80ce0d881d201c9ef651c4073033836205d91de3129d7e01c41d375e83fd01ccf2a033836201c412b033836204a813385f94720d880ce85f946e4fd80ce0d881327a283121d0911504acb160d8812a1f4973e5e5a6d25ef412b0d880ce3ca817647a812a453978a288a22d05dde8a75e874219a412b0d891de47a8c4a75f914e6569e2a1e4407378a88bd00ac02a0d8812a9b780725fa8736042c73e02b407300a83623eba2fa00a80ce9d4a73a5c7852a34a402b0d780ce9ce812a00a80ce2ac82a62c58362078810a5fa94765d897429d480729749e8a85f98925be82465df817a1d097c25f4867e0ef82524898e522b1865224c979a045915d042c362078812a00a80ce05d83020c1a17e51c94364fd8f2a91c945e04294523a8875e7d391de75fa119071c98288b410b2ac82a62d09e763ac877a60d81d2071867201389e209c81090c0c0ce0d88a7e85f944e830947105dc362078812a00a83020338ab20a98b422c583627a29d7a1d083fe277989251c943651894523caa5d63a8945e7e6945a05d86890ffc3625cc83625dc874652b97b10c0c0ce0d8830251c973e9d4852a5bd43030338a7e0d8a0c251397229d4852a5b4412b0d78362033893600a8b16693947251d9c9a514881a482812a4d493f504ad1ea45391de312917e2ac82a629f995a2579dba7d29fe6090826e0c080a26f089fa204812a38c87e62298a6e7cc402b0d780ce9ce83628a785d22c581e200a947251d944e51a94363ca873648993f675e94521d79ffa3a883fe477a2123369d7e516945e86e8f5900ac3061748ff60d8a29e0338ab20a9a75201ca5d27a2a17e635824605e8742362851200a97de5d096fa1059ba500acd8a03382a676b8ff60d8a29e25b8ea23de9b52479910a00a8a2e29f8b4671e893a68d8eea5ec402b3a8836225b80ce0a99dae8a78b1683f86c60458eea00a83be5ba96d283096f5144c36214495e9174c35e0d880ce24d8ff68d8a29e2c593f651c947651a8a7e28493e24a685c205e85d25184a1372694523a8917e3ca920a0a9875e0a49dba7d2897a09b830251849372ac9e869ce8cc922fdef651b483b2ab89b6285a066877468b26d8b321ff8a161a28e628f84813955a561202d05228486291c7c2a676ba5fa9238cca0b7871e79346670e4838618a45135b685425c940730a99dae2d086668af8071091cb428c09cfa0fd41773ab9f2d033c36207a8a5a0338fa22b040cf0d680ce296817606e9fb6952a0d505dca5a1e283623249d7a54080ce5478e9e48c922e05d8512544952293889667ba815e54340cf0d68a5a03381ba7f540cf2968eaa0d8922e48c80ce091951a7788d121e283065448f362d08b163089e268549eea539817a204950e832950a1508106202a14e32094d9204cd12544951a25e89de2cc88127378b0636188be20e893654290fe44f9e19091caa277740cf3248a5a2c58362091951629fa7ba548951a3949f020334a5b0d8a3960d68c9275e8a5a0d8952654095222ed951e3408b9a5444d030d88c9254895263ca92265459d7a540923248b8a5a2d08aa2340950a2708c76345950e52ba21a5399cae34481b68d085223818a72122a4ae3424d1772a8a161ff80ee0418e6220e91b9340c3625499d7a5408ea22c59f9a30894e5324c1760d8835a53c4c431cb80ad2edca8e61e4b9b26c8b9a29c82b25354b9b06e9dae6864a5b0d68c220d8951a310952605d94f22c594e66288bb65409cc247791ea75f914e78695220d88736671829a38ca22528dca5a4de49cb4eea08a3468d163908e3645540cf78680cd05dc176007837905dc35a05d41e3332920905dc1760d89e0d05dcc220d6836254994e628d95021d789ca5479522078873a1aa81ea38c817528dc77a2e641e30d895221ce952654781e23248a35272cc220d69c9a0d88b16539952654095221d7873a3ca9ffa47791ea75fa11a671950e38c914e0d889ca2c581ea340951288c950a14aa30e53649cb30889c90dec78a0de4c931d08b99310d51a3f095252edcb160d8951a539950254995167e28ea2348875e29f8bb5272c35a0d889ca54643ff0ff9f89308c3627c981e92edd1ea83f914e26380cd2e6c306007885679d85868314a3b0e7862d0deca3a0dea10125ac96a9d34ad759ea57d105cd9610542571188255287c40a8ac468b1f8868924fc93e86146bb24fa189174cfc29d2450f1ae850d144d4ee144423f3e9823d0d9c1f60d945b317485b1276c45655d48f33eaa41920ecaaa20e48d377e8bb9227c3628f6488f13d9849220c45e5eb486b3a99ed9215c01e771462f007862d18ac01e18a462700786251cfc01e1cf47fb246a6551ebcb9a76f471f007a3f5181c01e18146fb0079905145c51680646db3bea7191a2e34a23446670aba2e901ce4aa01c461f) (ReplayFast.packedGroup 6 0xb9de9308c02e73a4b9f00b8b9d013c02e013471b1c696392edd4a600a83425324b930b59bd52c2d622598966a5908b0a8489f992e2c4968f94b732dca51d28fcb8a28f9ab92e2c4a612b9af12dfc49664c4b6f00b9e5d1c8dac612b9af91abc07e0b746a329c8a527c5467f1cc8722583467b19e867e1a886ae5404b4b0d086e52c6c6e633a85eb5a6836255141eb17a81e92b6cde62b646b71ad94e25bc4adb613952d299dcb63aa8ffd298e01223c4a472918a663c64a1300ba46a33f8b8e32aa02d283cb1a1b549a31f895dd227ddd26a982dd1f8ca0e2cd471b00a83425ad45e3178871a00a92711c6cc2e178c3620d385e20e383921c692b5178c36e0da834e1f885e20d8824a492921a4a991f29cea752496853a285424b2c48a8e092471b1c692491f8c3624ab47df0d89d011efc3624a945b70d892b516bc5ae16d47af496802a0d092bd19acb4a69f45e3498802a48041873a8818515bcb6286a456b573802a5a38342573439b0da94950cccada85541e700b838e83340470d88045012c36241a404700aa5c100ec03a0d8a5c100eca1254d402f47e803a0d8802e1f781e61f8a46e2988cca8f6403b00b87de34081e500bc04634e803a15a8b8a2df8b6e33e91fa00b8c8601293424dd934a4d98c2a3368ffe720404b0d88b6e15a91fa00b80462e28cfa4a892b24a28cda3ff804900bc02e15a866a079404b34e803a15a8b7e2db8c8687e9c81011c56a00ba366345403b15a93bd00bccb200b925e00e83624a8856a3ff8b6e0e68b8a33e833200b925e4ef8b9239f81e61f88046722856e36e8cda721920e7dea45d011c362347403b07987de29887ae9e8402f15a93be00b87be2ed89a22279b2100bcbb60e681e600b834e4b5836e48381ba6c8402f2ed87be2a38d2a15a93be07987e21789c8e3c4a7062578b4e44f9d9e1f6802e00e8e469e1403b15a93be34a8a8e723895e2d3914644ea48a00e911e932933100ee4ca4ca402f15a93be00b804a011803a3efa7b2447938d1f6c7527d445e32ed81e6357856a1218d121ef836234a93be2e48b6e39f87da34792ba71793061d485e12edc36215292a1268c36e485489f079802e012804600e81ba0c792dd1efc56a1ef854a4eb47bf15a921215a81e66c881ba4b6439b34e81e622789a27238d12308925e1f7a0ae34a802e012804600e8cb20d88d1e4ac92664ae8e9a1d487be0e6489f32c81e61f783622278bb534ec56a4db4d2b2c28b124e84d1f15a802e012804600e92b24aa8e464994d1b1f087ca6f5456b47e81e615a87de5f1a34e47e81e615a87de227d7c6227456b15a8cb349e802a8d3456b32c8d1a8f08ff62db8b8a33ea78247e81e61f6802e012804600e83624a8928a4ae92b22618cda71d8f2a71689ae15a92824958a8a78687ea6089142499926a75f91ca8bb4d1b345a3724904d179de9bb532cccb21f781e647e8d03298939a332a34d32cc7de07991fa298939a332889d324ca8a8704c5f3cda351308c1e62688d6672347c71f180ad2edd27a47d856e4a848cf2339d522484b9b39c9f7e18b4587270a5790fbc58618a87760fba44a7df41331d88131198c85616184f61984b5f3aa8ba696c8d6e2da83a28744ac32c4a405121e54a3fc41cf12181cd2a0ce9e2d7493b24e896d29bc4ae1269b666dc8eda6d54a5b9e7849612b9b9928ec36258c4a3775e9635288d35e0d8929d285d2ea0d89251284c34e56f49fb8b1967d278d6ba0d8956119bcf1619b496f7198db23709c7d24ecdaa3729c6d1d9d596584876654f488700a888524dc68a14848bf3caa21920fc9be3848c6a827483b2778b32057a4ed20cdce269e42977488295206cbda741481375099151e4ca9288a477b3988cb11aace76622468b06fa24919cdf0607989ae723466b26b9be9175c98e95745b3317a5a916bda2e16c85d616b9a09194c02a4ff41871d78185178c8e24e040f303ca721094cb2e0948e522a045d318b823618a451379c8525105ca4a943441302b9c390ffc41210ea5290e6ca863bc43033a68fa683941838658182864429316985c5091ce6a86041e329f8fae83041333918131074c2aa20f9b4505dc01e6f9413344583121aa412b20da40234740cf2a989fe844a1e101cc26e28e402b0d780ce0a99e2601c83624de802901cc12a3d9836228d807104ac35e04a8f6603382a60d88072795920504ac35e3d980ce0d8812a3d980ce0d8802a4d3933e4dc897220c9e8a974a73a3ca874205e9f5e4c0412b85f920601cc35e00ac0ce0d8807200a937e624947500ac0ce9ce807200a8ff207e80ce0d881e204a989251b947250d8a8e05d946204c944e61e9d7a51441330d894360338aa627782a62d0801e09da4be506813251483f60ef9b420c49a2104ccaa627782a679d877a3b1813105dcf2a0d8946e0338b4234c9306886897a517946a9d6883904ac36207880ce01c802a07e8b160c1989251b947250d85e22a38e9a3ca9f9a518812a91c945e260a3f2))) (q (q (ReplayFast.packedGroup 6 0x19f46631dd86610a5c29620443df0f7871d39cc38a3e646670e38ead168c66617841271dd8e96308870e04985a22e74e270e48e262e746fb05d86f91b8c14e1b84b531028b51077c1de39c45171dd85151b6cef61b6479f90388ae3198d4d143c0b6089430377c90a108fd11608f879e0c041f307c950614394f5405c016125849a638450f143951d402c3621ce872e5d750075e48362589500358a83625e54ffb031804d265cc0e26548571dd88553facfea61a84ae6164feb12984aa6384fe754f96aa1969e525a24fdb340a2fd1d3d17e013416b0d8874e05a95b51d3c74e1d480b13e2c36252646b71ad8f893f4cfd212a84ae64e4fd365284a66674fcb1299ad93f0c4a664f4fbf1299ad53eec02a55b437f329813a0df4f9b04f80b60134f97026909e0f34f930bc87153decc5696a4f735828ed33b490b53dbc3625674f6b1df8ff13abcc023ab4f3300a95d5287c02a4fb46b716a8a1e1ad4ed300a96090ecc02a0ec4e2f1ba96910b6e1f20b691bd22fd61258395fa22f95fd38ad6ae3eb96b1101de021014d933588ab5332c9ea0134cbf115988532ee73a2d0df2607a4ab7321a5b1299c02a0d085e9289cd96261897a28e8a2518dc6c60d88635289e07225e979d267d69e25e96a525bc34625f4267099804d04ac1162ac89ae04a493b299a05524bcb1e671484f1e29e8a0e6480f2f6a09d1a0ccc212344df2f984dd18dc98e25e9619188cd9e0ca439f24e8dba25b432f3809455009c15a26f83860098082367824e0ca98c2748a24d029e3ae0899f4a0298b6d093c9be056a3ae1a04027093891e009424f26f83860cb824e3b4a38624b424f0cb824e06783860e78d9e789432f26f873e06e81b64c4832e8e0a3862d88b66267432f0ac85020cb847a75e857d0cbcc7a37881fa29642b33818e0a31e8ff1093c0262b789be8279d5e2d98bda0ac8e05009c24e0cb802687982fe27a81ba06d89be0e18b4274883ae2338b622f68e063848cbe34a459b00a93550cbc38606a8b6d093c1aa0e18b6e09389be1668e062f6832e00983b50cbc1aa0678636093859a7ab89be3828e062f68c5606e884e0e783860138f563fc8386367804e0bf832e27a8b423e08c2a39990de1888ab63328a25166c63606e81b606781aa0e1880e32e83a20e7804e4c48e2a3648b9e3218c2a166862238b4e2b315a46532ec80e0938cba2bf82b1375c36a52842b306e81b606a838620f8b6e82782b22d8832e32fcf86364463709381ba06d89be31ea7463818fee18d880e3648b628274cbb26f89577508921203c1aa32f8cba38a463706e81b606781aa0e18b420e7804e27a82fe4c49cde9198d91093c1ba06d819e06a817a0e18dd60938aa22ac8c7a2aaa1620e7804e3cc895618d8fa200a880e58095f656595fe8639611093e16206781aa0e1839e0138622375891a8458f56093826a2ad4f57098a009188c6228e99e21375c1aa375890238a4f33188a5b67884e2b2d0a12e0e18b6d375cdd6246a115375c0822be83863cc8dd63159a4a3d58e293ccc0820e18f323d5c15a3674f332c083863cc991a38a4f332bc8b423c58b0211e93120ca4e2b385884e38a4f1f02b98f53c4cbae2188bf693a4d8f2eb886e10c4b0b17a83420d395f9040c02a0404a3789089b2232a1463558b3a3088839180c60258183b2180802a58146030db971a0d88a220d3955228d965238e860128dc3620db8a36363834e5548f565c68fc60da94b29cea17e56a9ef62c24d8f0db971a3c48362288836a52c8d8e58d4a370d88a353c4c3620da94b20d88f1e0d3955275e83620db834e554966215a8f563f1971a28895ea9ce95aa3c491e244e933a3cc4f1f0db971a0d8836a0d394b2554a7523c74f631a2851d3d5d7de0d89669275c06e01f89d66674f432bd8aea2c081426729e960b74f3f1dda4393cbcf2e3cf802a5a94f3f5818f2f0d88f2e59a997a5544f3338e96511c9cf2a1c991193cbcf660d895520a9836e4fe8ffa8218f1f9ce947d3c4cea20d8922285f96413c2e6520134efb3808f1d3bcc01612584926164eeb6c9998e6fb9bf689c9bf9322cc0e3224ee36f58eda70b4ed712584ae6e44ed30578d293aec0ae7114eb770884aa6ad4eaf3308b9d0fbc502381402f00b83ed073c02e073483b00b88392d7c02e2d741cb00b81c93a9c02e91d40cf00b80cd306c02e306480300b8801077c02e0774e7300ba1cd39bc02e4434e6700b9acd395c02e7da451700b8515394c02e46e4e4f00b9019390c02e39b4e3b00b989138dc02e6424e1b00b9dd9385c02e7e44e0300b9ded1b6c02e1b64ddf00ba16536bc02e93e46fb00b86f9367c02e7d54d8f00b977529ac02e29a4d8700b9439360c02e7e54d7700ba63135bc02e72c46df00b86dd353c02e7844d4300ba3e90adc02e0ad4d3f00b8f6134ec02e72842f300b82f134ac02e7ba48bb00b88b9347c02e4684d1700b91ad340c02e7724cfb00b9e4d332c02e79e4cb300b91b1321c02e78d4c2b) (ReplayFast.packedGroup 6 0x51848e12c91a60138bc208599220f29c167019bca67b9b2a3728eda10b4bc31cf84b208983ee22b833e140a25213e839e3ba87b25e343cb1cf80820ed8ba22da83a6102880e74fa16207d821664883ca3468daa70843cb1cf8f422398bc2318886223883c9318c73e67c90026f34bc31cf9b3e6c485ba1799b0e687859f1679c910f2cbfa0f28c3d1edc7b60d087b600a83625a98fd61b94a473c082891f1c73e1f1a3b50bac2aa8a982e9264e64a3c18bc207a47f71cf8ead171c73e17187f5252c73e26441e70e3894a3af884607949932649a7921ac73e1f145a38a982250a2c73e31e85a28e18eae3f6807e0a28f0e3d29a7a3fa8146013886a8fba17220c486b1cf8c4e318814639b8c7a8e18eae29188e621a85c5291c14618a886b742988a1bf900d0a2c73e31ea3863ab85a23138c62291828a2a8992a21a8e02308a1de1cf9a7a15581462009d090a2c73e31ea3863ab8fda406873e31ea38669e8c4e318814639b8fea2918eae01f828a18a86fe1658666382a07a742428b1cf8fda3ab82929ca8289406d8ae8fb408f023904d169db161694cbf32f9019437e05a5a450cf80a90cb7fa8c9142dcd9e7d2457f7ed857e83e40fb01b813e03e50b3850a2692d0c4d20c887b25a146b32d092290a6c29a7339a5900ec02a0d8803a0d086b25aa4a4f293a0511bec90a021a1b50f6cbde969403f00f815673b830a2c143a311e83da11f83a230886f942be2fe2e74e2b154a2cd0fac3ea38a476358495d61d8953d429cfa25c7a3c238498c24a441970c896a5004c1960048199428c24261b43ef0fb8225424da7a020a10a2038a6d2fbda7a8e0a3862fb8a6d41ec49665c506f04fa05e06a804d41ac49668a506712b8f433708dba7074ee33a8876536adc2e67e9b36084872d2e2dc2e36a9c3d29bcf4229b8b8a3b84f4395684ae1259b951abc6ae3d0a05e9a9505f0f5905d10bc09e10b505f8cd8479415cdee376a47a385504b00a9585411c702429472391384aa1c840f30998aa603c44c334484c1407c8da013501b661843e64d501304498b1402d0060c785ed400c7ca75c4fbb2b095313e6e64a7a281e93c8c09a21b805e1c780d614d9fd24084ed3026909e9bc4eb700a949d369cfba00a8da509cd22a099c2720994de70ec9605322c2322c149fb1188c891acc6b227e4dcf0d88ed136dd56e3ee8de5369d5d60ef9595073d23a5a6969644796a1007c01e0c1878205d81ce1c44a33402867e28c496f25f896e0da96a51eecbde1ee8ab5194c36e1944cab03080be9cb83f5159c5661588a1d30ec3860e39a792e6c9123414977117a3251dbc76e25d90012d6ceb612b84a66ba4a5f2e68ba5022c36e02241cb0728ebd295c0827f04a4316b862623949f337393dd1f4c7d21ca89f110bc42e9bb42933f6829223949f31f4873a58249930519f9e3ab482b4a6a6491fdc62a23945f32649785036dc2e0369c0d16bc5ae68b45cb9818f21155ccc232a9a79081d2ae0d8937103ec0a2013408b0d381ea17ca73a14b93e1019c5ca4f240170199d22005406700580660079d41019c20600580920e189ea022806611e80fa051804d019c0663208c7e4064207118845e30e408b277882a405406700589de20a4017005808a36d801e40783862958a42019901695b8146404821a0888d8e77988b1019ca56290806622c8b5a22940670058da636d860a007901e2bd8af231fa2061c540174118af22bd8db6005860e0078715005c066411801636d801e12598e9019d0460058db6007806612598c9019cdb600788522bd8a5e3e6984627c87f601990e240d82064048222086a3ce0ca9229081cdb600783862778a5629093f615588aa6348a96081983d155c9de4fd90460208db6007901e2148a5e4059fc215785321558be6630a67e60f9732120a4be147888260a4f9b3e69047407a1fd36dd01e2958a42757a09e2f68db622c501f40489ba3fe501b5b38ffe64484ae63d50132958a4222aa36a2294ffb2bd8a5e99281ea0ca9a168f3813e7e74c4331097153f8c02a59c4fdb3ab85d208d85c62394fc702b9c4d2dfc4a62df4faf12998713e6c4960054a1f287a6493cfc52e14d9469255e0f62554f1309da7713bece968964eaf18b85ce2394e972478d0537fc5aa17190121734d8f2978a5627a8ff9031ca4a29480c5116dc2e116999d111c06a1118d8d369cbe69d74d5f32da10528cc04a56f456b15a9a7d1abc06e1ab48e7012804656f484f25988e515ae162296439b3f18a3102ee3522be8fee3578dfe02e8949077e3522be8fee35789b291b8dfe02ec0ba077404b01283620e683060d89d7a56e884e5748ea23a5856a369a7a685f98d656395c69b195c2009852a68e9565213c3622134da70d88da53a5c3620e683629ce854a5634da70db93e52e5cb963f64d8f3698f112b0c3628c848131688ef900bceb200b45d73f885d5073c38e07347673eb8ac105ac16a1d9472f109a6951c7c05e36342c30b08f3d19fc72e)) (q (ReplayFast.packedGroup 6 0x26805e09a87ce7118de237e9c3e70883ce219909d09ac73e1189b368da999e1028d9607d90d270f8de23ae41db1cf81da70b9a7a051803e6a9817202b999e11d808667e983270381e72769c3d076c73e69e9abe102803e36581f631a8c7e7f19c0e01a9aa666780ae67e81f23788dfa70f9c221368866053c57289e848102bc73e00f80ae0b29a7902bc73e102803e36581f61409c3e02b9b364349aa666740af02b98a209640af00f814e742a00900fc73e07d98e263989be02b8eba70881da6af826a667828e0579a7a0ae8de20b08c7a31f82da3dc831e17b886625c9c0e5a7891623f81e6951803d0b6c73e34642c31cf81da6af826a667843a2b6828f1cf81da09a828e3ae42bb1cf805a7088d9670b8e0621c8bb210c98326cd428f1cf89be69e83ee0de8a463fc426b1cf89be09a931230e80a509ac73e09a81da6af8ada10d93a509ac73e04480ea30e8b6e4c4a3ae48a41db1cf802623781f609a999e0769d22703a38648a9c2e0b1845a4f141db1cf826a667802626f9c223ae88de07d840a48a82c6076828e70388664f180de70b902237884627559c3e0f39b350a3c15a09cc386802989e766860a202426b009826a044922909ac73e8da9c2e009838626f9c2202b9d5e7489c0e0569312218922a33e9eaa17b921e9ac9005076c73e0b188de07d9d424049d5e703999e10293c6076422b107863e08a423301d89761178b620eb41f31cf8eb9075c73e0de41c333e822504cc1c284381320f2873e84381c204c8bde2e6849e7db8cae6148ef2341891e2dc807e725891a233823201381d6284842d075c73e3bc98520f28ef63c18f0269aa2a669d845211f8dca55f41c31cf807e8438bde07581f2070891204c8d0a6148cae09c41c31cf826a0e3a10e12781c219a426b1cf8bde84381d607c807e04c985209a8cae33c82731f89ebd09ac73e84381c269f8bde0758b9e3888e1e09a8d0269a80ae07e87d23e38ede4f09a7509ac73e239a10e0709a7e19f80ad07cc73e2798ef20e38cb62e741d71cf81c2843813214f98523bc9a7e24480ae265861a075a06a62a82762809a6a07c8c523018c560b68b7e10a87d507cc99638384724a48d5250841d71cf81c214f89123138e0e3548132843899669f847242941c30a3873e84381326148ef207c81c20758bde342891a37b8df681a98aa280826a2f781f209c8d0909ac73e09a82762e08ef2614807e2db82ba3078f162299fda0fd82be99242bb11c9292466428f1cf813284398523bc81f207081d62e08bde3428dee3fb8ef63c1828e0ae8b6e26442bb1cfa10e3bc985238c822e08d866e3c598b61c1879a18684724128da62c4802a1ca956a76195890a3cb822de90560f98ca909cc84a2e08b7a2f798aa3fc8a023218a7a02f905507cccae33c89a1070cdee84381f21cf81328439a6a2f78d0a2408ef224798522e78e1e37b82723898dda3fc989a625952a1dfa60e0fe81c24a4a26109cc07e07c8b9e3408e223988c8a0a341f30e2a5de4a48a15075cb7609c873e14f891e2468b7a3768dee84381322f7a41681a8f1209a9a6a07582ba04f851607c42bb2e0807e7e797f23d842732f78d0a1cfa10e37b81d604c9a6a2e08b7a37d86da0fc8f0609c89922db822e11142732de807e96888e609c815a04f882a42f42732e0804e099822e08d867619e413301fa10e2f7838e32d83da0519856342891a2448902247813237b8dda1ee9f9e0b08b7a3fc86da3c183f2075804e08b844696882ba09c444727a860645f98b68d0948e0d8a2d90b0c132237838e01f8e363fc873e389a10e3408e62239828e19f9a8a0c28d4e618985e63398da11198b904cc73e0e38d86051807e7e7852638d8e6e38785a204c8d02239828e0c2867e35380ae63e4133361807e8438e86181801e35382f207e82c28268e2a2d4878e59f956e5bd96fa5ba81325bc45a338789e68438a023988e6a239873e1688c4261d45a30519f9e0e3883a06b85a1149c38e2de8d5a265880239fa06a277860609a86f61a285250fcc3f241548e37069a021049c4a27699a9179d6c2325973614a96ed16ec502089459f1cf81fa3fc9a7d10bc73e3fda3c269f43cb1cf8ffe5b39a7d076c3ca076873e858880e70b849a2749b650f2c73e203a16270b849a6d989d21cf80820ed8b66203a16270b849a6d9814612384b275083a607d821a0889f2667d83ca3378da21589c3213f983234d8ee90f2c73e7509c0a666805e02584b21029bd201ec7ca01e41db1cf80820ed8b6a2d9880e0e99d3e85883860769c3670b849a6d988e6051848e469804e6f485ba1799bae1679a41076c73e750880e02083a685881f60f2842e0769c223728862238999e08599223468da9238c73e10290926f582d686b41db1cfa162750842e02083a6102880e74f90661269b6223881da6588a6e95341db1cf80820ed8ba2858821664899e642481da6c2442f1cf9c0e1269b5d0f2c73e02083b62e88b66750880e0e99d3e8588386) (ReplayFast.packedGroup 6 0x30999e2769c0e74c9d2224283d27089bd600bd5ea21c802d030c73e00f82221179c225bf9d222189c0d02ac73e0029de62e29c2e70f808e67e803e71c80aa748970a703892a2769c22088999d02ac73e214800a2e29c2e02399fa70f84da00f81f604683d26679bd657a802f00b86921a7a61215c402f86b8c461a38579002c73e00f98e2639800a6cd80aa030825627e8462436808277d81f21cf8aaa63898e63c08efe00ba65d030c73e70b873e02a800a6cd8c1602399fa00f80c208889760a09c2297e850a3729bfa037c7b206540c31cf80aa0029b3660c808202399fa6da813a12f8c3a07d98de6678226025845603081361429bfa22e87b20c8818e40f904240e902a416908e15c8dc65a7967e0f49bd65a482d61908646037837221d885e2c59e8104dc73e02a803e0029b3660c9b6a667808e08980c20208c3a67e8d8a3ae8f866fe88ba2d040c31cf845602399fa025813a12f81f624989ae269819274c903e703902a017981502ac73e0029b3660c9a79002c73e02a800a108840e667a36a6af400b1cf80aa02399fa00f800a667a36a69ea0ba0889f2613f9c226fe87b20c896a659f811a2639695002c73e02a808e67e809e07d80ca0899eee703805e0028b92034400b1cf80aa02380ca0899eee7038c0267e84ca027803e07d902240e90c20029a7a155a0ba13f9bfa1ec83221dc819a3d9892635f400b1cf808e67e809e132902275583c218c902e42e902643580ca0ee803e203a38616a9bd634682d618e800a1b59bb26918ece7529cf617d9c4102fcbd2389400b1cf85aa2f6842202399fa132809e00fa10e1829c426ec863a0f0907641f908274a90ba40c8bc61b3800a3b3a1f612040ab1cf9c2e02f9a7a02a873e088999e70b84260ee81f63c89c0e11e9d2102ac73e02399fa00f81f602a40bf1cf808e67e9c2e00f81f602f999e08880ab70881f21cb8dca02a40bf032808e089873e051842607d8f22703890a734408f086808d02dcb92024c42202684ce41c408f1cf809207c9c2230e803e02b8db23729c3e70b8c022f580b6323863606981b206e922a802826602340b71cf80b5024c73e02480b770880b63729c2e36c9c3e07c803e3ff873e32092fe6f58d1a6cd841e36d40931cf9c2202d8dca70b8db270f9c0e07c8fa230e803e63898e6251863606c81ba48a80923c38efe29e8d1a0a88b6e5e04093024900902dc1f200f80af015960602ac34e0da8f2e25f40931cf8866085999d015c3620ec403f1cf80aa667803e70380ae708886602d805e024805607d80c267e814e63b813638284f602f414f1cf999e0259c0e70888660178d9670b88ae38184568ae848212c850a13d8d624089bfa6da970240e813a053875606341371cf80963658de263b9c3e12c892a09a8482408903240e909a066834e15c40c31cf80ae02480564bf8e0699880bf8e19a7902bc73e00f9c0e02a999e01581f627080ae3ae9c2e37a886e2eb9c3e115a2aa45c903204d80dd02dc73e00f9c0e02a999e02480b667e82c202b8eba0799c2d00fc73e02a999e0a39c2e1158092015803e07d98e26399bd608e803203080be0ad82ca6af82ba69e42cb74c9ff22938f250adc73e6f580aa66780920e28056270a03a34587ca8b4423b021823a8d684023818b62270882108ec73e021838a7489a7a051804e0ad8fda1daa62a90d8a4273689c22a78a06162823a1ad8e063c58cb10a3c73e02a999e0248056303828e31d81f23e882ca63b9bd611382da4bc81b63b285050b6c0aa02b82250b2c0ae0b0c0aa143809109ac73e1139bd502ac22202a8e0600f873e8da826902ac73e02480aa015a2ba8d684f669e808221583a5076c4526f540931cf805600f8d9607d9b36024999e0769c0e8829c2e0888e0608599fa75c9d221ec9a7a96f9bf9076c73e6cd81da1cf9c2e024999e0b0821667e42c31cf84262eb8bfa024999e3658bbe421913630f88620a4c22270841db1cf9b36024999e00f826a1cf9b36024a36a66740d71079bd5024c73e773873e026805600f8d9607d80d602488520769c0e74c9abe0a39c2e21c8bb27088eba37a9c3e7f1a62a08690d21338b6a67ea6ee1ec90c63b39bfa16a8f6a0a4428f00fa609076c73e36581f61c7886670b80ae70840d71cf805e0169c0e7489abd024c73e026805636581f6035903644d81da70b871e10684323b49c0e6af8baa0249c4253ea5fd076c73e07d8eba1cf8de23e59c3d015c73e0158d1a076426b6a99a7902bc73e37e8eb9015c73e36581f609a9c2e015999e085845e67e9b363469d71015c73e09a9c2e36581f60159c0e1c7828e6cd40571cf82da09a803e36581f674c88522708e0602b873e70b840a75c9b3660c9b6a05384be01585726919096843857629b8c450a3c73e09a9c2e0a3821a3ae99fa079cdea079428f1cf805e09a9c2e21b82da1028d9607d8e0660c9b6a05380af02b99f9053c4be053426b1cf840a00f81f631fa36a118a60a6679b366f59c0e)))) (q (q (q (ReplayFast.packedGroup 6 0x27699d901cc14605b817201ca16d01ac73e69f804201d8df201a816611d406b1cf804269f8cb6239806a7cf83d23428b6a16940771cf804269f814632d88e601a9d0a7cfa19e01d983238380be3ab40771cf9f3e86788e601a9a7e32d804201d8e261cf9a7e23980420519d0a17340776a98e8d01ac73e01a40431cf8cf233d9a7e7cf987602d8902244891e0e380aa010a19e353830a01d873e0e381460f5804e01f8a4101dc042028846d010c73e0289a7e61d80b602a804201d40a31cf891e24489027cf8cf633c873e69f838e61d80b61bd814602880c23539e960c28cfa27b40c33569bde265851102ac6fe41140a38678d4e0c28dde7a5408f7c98ad9010c73e69f8902181891e244891a7cf8cf633c9d66028873e1819a7e0e38146010830a023868a05840431cf84b269f838e05188de3658d6e353879e356899602a80c270a9aca66a9c1a71280426d040c3129994e6b49b026bb9a661e885f243440b71cf8fae3c740ab0e386f613e8d8d028c15e3fe86f63e6408f1cf9a7e051822605840771cf88e6876806b6c1813216f40670168066219849665d40671259b81016c4966e3403f30a8ff100bc73e68c400b1cf9a81001c73e34680060028a1d001c73e00b873e0019c3e00f850269e403f1cf800670f85021cf803e002800670f8eba37aa12a242948a6cd813e1b29bfa6da84ba25088de30e805a036999e42c80f9016c73e00f800670f899a082999d00fc73e216402f08099f9001c0c2002803e3cf873e00f806a7088db200180660168d12002802e02d403f001806a0168d127798e0500bc73e01a9c2236c8006019805a002942611784620f4999e6f5802e70b4007001805a0028841001c73e01d999e6cd80c201a9c2236c806667e9f1200f8ca600180aa6da40771cf9b3601680768da9c2e6f580a202399f9035c4ce1ea8229028c0a201640c31cf806a21640b7504a49250f406b01a873e667820a0028d1a287406b016806a028c00a01da05d01ac73e01a805a01d806600280a26cd845e220a3fe21e82c6214889270b9bd67038bae8aa916e42e82326488bee18c85aa1b440a31cf99fa6da80662ffa5e641d908a0df406b1cf805a8da9c2e2fd806a1179bd66cd80a271083c64589d56131825e6fe86ee6ec40a31cf805a01da36a70b9bd61179b361338bf6843a10a69185aa1839bb2048863a41d9d2a0e0408f1cf805a2ef90764219d2a44d83c6710a10e8429a4616a860e6ec863a0e0406b1cf806a080931267e406b019800a27c40671cf805a09a999e6f584528da9c2d016c73e6af8066016806a023999e028873e102a3564549c2d023c73e023406b1cf806669e800a01a84f213e9b366fe87b24c4999e0828566434406b1cf9abe0028066016a1be703806a04f9a7a63898e673b8bba915830675ea07a0969fc22269b36275999e0828091027c73e69e405b1cf80660169312667405b1cf806669e800a0169b363669d7a096405b1cf80666af843a708820e016800a3e58866703808681740671cf9abe69e809e667805a10e806602ac73e67e81462e4873e7088db224a81fe02584da344800a02480d26cd902240c903a44c909a0048b5615c83161d59bfa13b942e055a5f1019c73e67e809e66781fe6af843a016809669e814600280660b180d240990621be9c0e6f58bca0dd85de7e79a45019c73e67e809e66781fe0028b92019409f01b873e0028831023c4426f5403f02784ea5b5400b02d803e023846e1cf808e02d800a70f80d6037408f1cf80b6102803e0309b3500fc73e03c80aa02399fa0029c3e136803e346973503cc73e02399fa04d999e02580b610280aa0029c3e1368c3a07d8db22e29c221189abe69e9bd601681467bb9c0e34682d62f294e6034a00a40980f2418837616aa4c693941371cf80b600284661178b8a03740d736c829102dc0aa00f85e502ac73e0029c3e30e808e67e80aa6af9a7a0358db22e29c22088999e10e813602d9b3613b9bfa1ec832259fa5fa81f88b902dc73e02a9abe0029c3e0358db27088222667805a07d80b504dc73e02a9abe00280d62e29c3e36c9c227bb9c0e2f28222667843a02399fa02581f611b873e6af805a0f49bd60b580d240990620dd9a9e93985de1849a45035c0aa035873e6af80de667805a02399fa025840a0029c3e13681f604d40df1cf9a7a0518c3a023803e0448dde8eb896d035c73e02a9abe0029c3e02399fa00f80d670b843e0379c2224a970a71ca5425bf89825c140df1cf9abe10f800a70f808e67e84da07d822204e40d703580dd04ed99e025805a04dc07a6f540df00f957d035c73e02a9a7a6af808e67e803e103843a6cd999e13ba32a6fea5fa03740ab1cf80aa6cd80d6030c73e02399fa027800a70fa2a242090320308db22e2a3861cf9c2207d846a6f5999e7bb9c0e017a299030c73e02399fa0029c3e8a89d5642384da07d8d1a15c40ab1cf9de670b81da1cf800a7798b8a70b808e67e9c3e136803e07d80aa) (ReplayFast.packedGroup 6 0x47922a15c804a07381c6451913a139969279aa5c2392a4fd0aec11e2a3a64a48a85720ae804a07381c60388aa6451a5c24b8913a39290dd0aee64a48a81122708c7e7b840ab04a92ca992922a16c82ba012811631d80aa79b918a163852d0aec10215c8fa226082b904ac102992922a15c8fa202b8ff63ff89863aa82f614b854204a8fb63ee42f7044a00a163804a0aeca8a17f412b15c969e2308eaa992922a04a90fe156852e044a00a163804a2718c9a24c412b2308b2a0ae40ab15c81167ce8fa20bd9272584953e575812a02a8ff652b89c27b095950bdc57210281167ce802a4b2812a5a78ff62598c76270a222003858211542bb43ba4990a6d0f292641e300a9611025c116012401b0a688e6040873604285e200a834200696b202f811e2a38e4a14fa44681a80969088c925a7804a35d8bd25d64097392914644ea05a38b401b0d0802a1cd810a07896a22a985ce006804a27081662598b465a7a0e2868852e31da346047401b1cd814e3ca802a4b392c60ae8b2a2608a8a324816644f914226c90fe43c9d7e5a78f5e3d6912e80aa3a22588cd63398e3e0be82f634b809600645cf04281160128982176429b23981021cd85ce015800200a834204580b21b9804a2a28299173c7b601588e6173800226185db0888165173c73665e8b49172c72a00145bf22b8049047c11e16f8f720d8836e0d3836a4ff955685f94b514ec362521411f3dc834e047427b25ca0d9047c27a3dc836214e955624981d6047453b3dc836255585ca14e8f71172c27a3dc836256b804a07589722a28fe21768752172a3aa2b18aba61945cb43f910a44f91e688c8abe89141072a7810635245bf59183625ee453b16f865113ac8ca132e04e012427b373960a32e82790d4c4ca0d4449f1278df60cf43df3e283dd0f6ca0a7b4423308c84ea0f643df3cc869e3ad43cb04283c902ac02a57f404b01280aa534404b01290060d8834e0da808a17b94a232e82a6821959a092c53a14b404b0d8824a0c5804a58a424b21a921e17b423f1baa4d23ff404b0d885ee375836265e85ca576836258b824a012808a79a83de587824208f45cb0d8997a58b927e1a4874a7c7808a38e961d16fc3620da834e52d9ef6555452f36d85be14b89e116fccba2b6456b3aa8f8635a8d7215a45b334780bd16bcab23cd878616b817609ba17210c457b37b8df20a144bb00a9595107c852309842610f84520b2845e193825d104cf3601ac1fa3fc8321018c06215e8321018cece66f9d42107a1da1028c7a3658a3204283ca05384120188069107ca3204284ba87f89d220f9d5d0a1c3ca0538866059406b12e8d5e01a40bf17885b23fb8eaa2cf88e6317a2663548d4675aa00e3c68c7a02f8e4216f8286757841d16fcf1a02f861e16fa1d610745bf3d185ca0b745b39ee8ab248a45af3aa8a5d169c02a57e45a33b0a055162ca3248aa1521bb8625111c62e622844515eca32042457702188a915cca6657e445710884566d2456b340a5e9131c4c604d432301a813715a81360c8456b12b9afd159cd3e16c8e022e5433f1cf833d155c73e3d0453f1cf8fc5104c73e10445271cf8721144c73e30e450f1cf8fd9142c73e29045071cf8fe913dc73e15544f31cf9015049c73e04944ef1cf8fd1138c73e37f44c71cf9f3d12fc73e3e444bb1cf8569127c73e97844831cf8b5911cc73e28f446f1cf8a5911ac73e4e941831cf8181119c73e13840031cf8001117c73e33b444b1cf8449116c73e327444f1cf8619111c73e5d944431cf952910ec73e67844331cf8d8110ac73e1b7441f1cf85ad106c73e8ed43ff1cf9bc50fdc73e6e243f31cf98750fbc73e3d243e71cf9aad0f6c73e69743d71cf9b310f4c73e6ae43cf1cf9b250f2c73e70643c71cf9b5d0f0c73e6ca43bb1cf9c050ecc73e67c438f1cf9c110e0c73e709437f1cf99a10dec73e70c43771cf99fd0dcc73e6f643531cf9b390c8c73e6b242ff1cf9ab10b6c73e64e42cb1cf9a950b0c73e6fc42bb1cf98f10adc73e1c342a31cf998d0a7c73e70742931cf9bd10a3c73e6cb42831cf999509ac73e677425f1cf9b11096c73e65442571cf9bcd08ec73e67d42331cf99d508ac73e1c5420f1cf870507cc73e6db41e71cf9b61076c73e6c2419b1cf9b65065c73e65841931cf991d063c73e65f41671cf9c29055c73e70e414f1cf99a904ec73e680413712a800503cc73e03c80061269a2504cc73e231412312b907903cc4ae41a40df3378005036c49612b9b5901cc0722db88d218d86c634383620d4407328880720c7898e17b40c327a82fe3be40b71cf849d02ac02a57d40a31cf83061e08711023c1ea1aba64901cc7be4da406b1cf80720109a7e6a983fe05b806a0239f3d01dd17e33e40731cf9a7e32d80420a7873e69fa76a01a888e0108e0e059807601c88e101dc7fa27086f901cc73e0109a7e01a888e38381669da807501ac73e69f8cb67cf804201a8d0a2f7807101dc4a66b8994e6bd9b02)) (q (ReplayFast.packedGroup 6 0x45804a126820e0518075084c52e080a386117420303d852e08e832602b809e051817226f8202002832602b852e03d823a027814605c89be080812e14486163e8821633e811611a850e3c08bd20479d820c785162b54203027802e2238e0503ec4ee11c886e0bf40f704ba64a0a983ae01b852e022832602b85120e59e4203d80fa2a59e728508aae26d82020848c762228e663e08ff1084c2120a7420379c89b63098e064bf845209740f70a9852e022827603d804a0bd8dfa10782010bdc2120bd43af02283260eb8dfa0be43af117852d0e5c03204f827504bc12e07a432b12084aa0afc8660bf412f14b823a04b42bb42d9229002c00a998822508ec32602b806e020844a002809e37ea6621a9412f02b823a0ca9d6e144852e0c981727d881460279d5e13ca3860eb86062d8922a09d8a5229c8a760afa06204b82222708dea012851e0ae8552369412f59688a604b432b74880860a4dee6027423b0c980ae07a815a05789be48a803e893802614b85120278d9e0ca93124e58009080c20208e425f0a48426097433f0758ff50c9c52e0b2c55a07140af14b82ca15680ad0bec21208282810bdc2020ec42cb14b8dee0bd8dee63083d211482c90bdc52e10d843e0a442c315e849d0aec25a0f0886e0f542b322b833e012429b270804909de3ae3c2427325e95fd093c836012408b0228a1d091ccde17240e35a7836255240cf03380e200a922a0408fce72e81c600a8342006810226f922a2c5804a934a4de1dfa4ca744969e34488e625c827a1cd8b420b0420f0f181e62198862065819a8da8dee02740e33b381d654f948648740cf033810258340cf075922a2a38ece0718b123f3831e5a4801a23789be08380ce45091460128c4a44ea53213988e614ba00a038824248ea7261d1420f2a38fce88a895e0c78b12071922a4b2953e5a480ce012a2325a7895e232a1462378a361d18686239917e2db40cf0c796923a792ca2378ece2ab811644a923a1d1803e03388ae22a8ad67f2a239033df66033a115071c6020758de60d89635070d64e0d897c105acb7e0b6849206541633898509054d92e11d852d04ac59612f408f3a68e462c78f2a8e39fa900fc91a00f89ee04a803e033808e0588152021809e0c181c60f9852e07082164e5800a1e9830a1a281ce05a41c300f890a0238152050830a07041c70278afe2ba8af62b786f5058c03e023812a242808605480ce058922a093832634a4163027811208985020ac412b00f8142021812a0099d22750922a044827104ac14205840cf00f8b022ba8af62b781520339d22246809e242812a2dd8d467c28e0638288968f28fa21ffa43e252852614b811e122a4f616883fa0c183e6002831e1e9923904acb022ba8af62b7974604a8d6295c41532468511033c1c633c8d467ab803e2c08afe33381527c28b862d98aea2bd8ade0c186fe1bd830a3e78a760839d4241480ce48a420f992808637788261718e8227f9229071c03e2c08aea2bd8ade0718cf62fc8bea2f58816027894a0bc974603aa47d071c03e2c08c860718f8e89d812a246890a384809e2038c7e0919051071c03e04a891a0279d42071a2763e1859608341c700f812a246809e750890a3218b023819eae3e78c564148b9e1bca51104acb022ba8af62b78d925d141072aa94c500fc90a2468106023815a00f9d22071809e39b9cee1048d5a04a41c7748891a2fa809e1c085c500fc106246890a00f8bf22f5809e381841260c854500fc08e246815a041890a00f809e3cd8e6e0719ced00fc91a0238916041890a75082766ef803d09dcae62bc827600fc03e3848e063df8ff100fc5123158e6e00f42771448c7a3819cde2048e76340a032304932d071cd5a0ac403f3508c5600f81fa11b412b3138e05023c9160234107246810614180172778016414410724688fe2458b061819d420fb403b53fa245006c57248aa64a54f803a00640ab044a00a79b858d00ed53e2c5a64a48a857200e8aae045a04a5a481c614b812a02a89c23098c76047869a04182760a69a7109dc9c20458aae259969e20d8576597410748aa64a0458aae81296927bf953e2c592ca09d81028ec9e9e3f3810669c804e259a4025a7412b00e812a48aa64a045953e00081cf1ce8101071c03a54fa64a48a8572038a51a66b865a5978a7e26781cd00ed53e992922a15c804a260803a04781c614ba00a0388242196986e040403b4b2922a00e87b616c83e900ed22a4d4987e1969f7215c804a54f9f5a0c4803a0f241c754f811e0408fce071429b3f38101073cb1694699ae59780561ed969e87188c20a69141006c03a006412b00e953d02ac9c24ea403b4b2a64a48a85723e8810204a80aa0478ff22a382ba14b81c62ab811600e9efe073969e25985fd073c9c2121883615d867100ed22a99281162ab852e0478a8e4b2a5c200ea03e1cd8e4a09081ce908969e7caa40284d8c263f981b209941cf450914642a913a17e8ee60e58c2611241c7) (ReplayFast.packedGroup 6 0x60c839d01ac05e02781460218172141860624588fe7e38629017c05e252806a01785060278146144860602480d63cda1823aa862e174862a01f9d0a1bb86fe013844681e80fa10a88d216b856d024c0ca00080d20a2858604b406b01a87b63ff813501ac06a01780ca0008526075922a9cf80920d8834202640930249d39017c0ca00080d20418e7639e8e6a017810a043804a04e8ff23ff89c20759ea648a413b017851204d87b607e89c289da296971410f032800221b8472050813a0c8853a0739485042c1060178e6a39e8e760328002034850614486062cc8f120428a02043804a36b86a226e8302395410f141809e21b886611c848219988f626f86f603e410b2cc8a1a48a8a52075a3421668ff2131405f027814605b9f9e2cc805d041c0ca00080d20428106181810e050c7b604d8f023ff410f141809e054a14e22b810e23d89ba24386e20359fd6992410f027814605b9d0a05c821a0439f4a48a41070328002034810a04188ae27089b605b410702781462f48c7639fa43e3878106123410b141809e0518512181804a21b886611c848205088f624386f6042a07a0c1814e26fa649053c5127e18c1a035410b2f480ca3318f363ce9cee39b8e7e0428c4e3c0852e8f0a789050c04a219848205b821a027814674280ca00082de162413b21b886611c8dfa12041330d0801904bc04a21b8471035c7b6035410b34f8905034c4ae03441076258ff207e813503ec7b624e80d73fd8135034c4a66b740c365a84a262f9c5502dc87221899b6128996502ac0ce047409b1b9873a54f40931ca8e89020d49e1ce952101ed5a20d8972d009c1d648a40030098002021891a05b8172341965a00980021fe891a270809101cc8b20124003009809a02a800201e83860208be6858860602d8e96002810a48a8e5a3d58efa2c081427af8a6a0138912795870a46982b208980722069e0a828846608440b7030906e2e6822501ec0aa000800a0098b9a3ff82b27298c72012a5a605a80b601e886612482fd02ac09a009810a0b0804a270a40e95e80aa84582b26098321026c08a0be9a0e009409337d8139009c026022845a0248082009a05d024c026022820a13b405f9dc81e900bcae21818955009c006024802603e812e071802e1558c02034815e056805e2f5904e24581ee041809a203809e82e84fe39b8d3a060409b001855600b8cde1448e1a39d88d21db849a158853607980d65cf405f001809200981c615580fa012809a0178dbe0a140d300981c6024800637080d104bc02607180260008ff602480fa0098006155802e144849a3708482079880e20685ae82e40fb0098092001800200281c61558c823ff40f73ad94c1035ccc27a68c868e240d30018482126a1fe0794027024802600f810a03482860c880aa01240d3024802600f82b2002a11603d402702480260348e0a3818c7e00240d3034809e02485b9034c02602480aa7d99d2102ac2b2845a385009c09201280aa74c8026042828502ac04a13b848202688729828471024c09204289be27080aa009832287f846d02ac08674c8291024c092000833e48a4093086800614480023e8800a02489ba2ab80aa75b9b16071811e338831e17a825e01f8e4d024c006000809204b81c6080983208540937bb8512017809e227815e243809229a870a3ff409b13b832a001405f00981c62f6880e0098006368805e04c837220686663c08efe8bf405f002802603582d60018da2158849a20385aa002846200980d610281f603e83c607c81da017881a02680d23b38a0d03ec5360018562337800a00980f60868fa25cf81461188bda2038082144848a42d856673d84d630282de09881728e68b6d035c00614484ee126880e2f681960718da2035837d03dc02600180f60a08dc207140f7001804a12a80f60af848103dc04a001849a01e802600285122038bda03d80d600b40f700981c5035c81a82e8cc215940933cd8ff501ec3c621981e5009cd96012800a10281f6001807a26f82b231e8de212a849a047820e02482da0df8462009818e03d825a13380d60a884fa084409300184aa012840a07d80fa219805e0e0848211882560a390d21b0809103ec04a102819101ecd96012800a10281f600180fa37e8de212a849a083814e01e81930ee838e0bf8ca211883c213387f101ec40a219805e0e0848211882560a3809a1338079053c4aa87f82d903ec04a00184aa06480f904ec08a042814e0c881fe2958139085c49a36e8199080cda236e8379064e1fe001849a065819a21b83c504bc47a00240f7096837e0a0915a064402f370802d02bcf6e5ca402f3688381002c0f604b832602b851214b823a080800a0858222039825e084823209a8de28ae802e623843909ace060dd98ee0d442333448e0663ba38608c840e1368269097c2a609d42133ee8ac20d39595002c52e11780ae0c980f614ba386027844a37e8009080c0f614b823a02b851204b832600182020e99d220848222))) (q (q (ReplayFast.packedGroup 6 0xb0c0960359fe50afc5b207142b304487090a8c096022429f083824e08c429b064824e0124227093894d07dc1f6273408b0898089082c20a022420708180890a4c29a022411b046808903bc0ee02240970258089057c15e022428f26f80890a2c9a6022428726c8089086c21a022421f0878089088c22202241bf06f808906dc1b602240eb03a808906ac1aa02241af06b808906cc1b202241bb06e8089067c19e022415b0568089039c0e602240ff03f8089069c1a602241a306880890a0cfa61fb426b3ec872500bcace00b41230488001096cb0e21340172b48015095c6ea15f423f0068ac108ec8522094237214881d012c8b601242332298049085c8aa012420f26a8049082c9ba012420726b8049080cc7e01241ff31d8049046c11a01241fb201804907bcc6601241eb3168049079cc6e01240ef03b8049078ca9e01241932aa8049014c0525da418f544836252a41835db83625784117549836252f410b48b836248640cf4d383624a340b316d937900ec72a000401b033922a033803a0d080e200680b23ac8b3a04282ae51588462a889de3b183621de92ca99281268858e5102cc3620d080ce045968a040810a00e80e2006811e08f8a8e0d680b2530a3469928aa64b8852d042c3620d080ce045968a1968a7e00e80e2009801a040a0c202c922a042823d045c0ce48a801a7448342033811619680b20608a4a2ac811e033834200e80e2009a64a04989a67d18d120408f2a94e93b9060c01a03383620d092ca992812674da1720988b6d045de6a00640ab3658ffd015c87e032841500ec03a033a64900ec02a049802a0d8803a07183424b2897a2c58026006922a0ab8102015804a88c91421508c4a14b92e2802a0862a98242195923a6f040570ab81162ab912a7ce82e219590a2047403b00e8d960d8802a02a802602f922900ec1ee2c58056012802688c913e76790fe25c8d32973a3aa2b184d200e40cf75e8019015c1020d88056023c1e24c640570159f823ca8d32009836200a834288692ca033912a48a405707b805629f8c762aa8f2a34c802600691ce23991da38c808e3dda5761d083620d684b603d40cf0d885a617a408f2cb80264778c4a75f89f60c4892d015cd32009811e3fc8a863918e9a7a480564788cd244e9fe293540573e9808d006c02a9928362060805604780ce0d081fa3a78b1600a802600681ce06380b1015c0560d0802a2c581fa009801a07380be02c8ea2063df9a012811606340570608055006c182015801a01281e607a81ce064831604381fe0474193073a23e14b80262ab84b207e83be00a879a06499023fc81ff20da22299241fb0d88f3201a41f3043811d079c18200a81dd044c112022401b00681ee0798182077c362015834299280e24b280ce077811d07bc1e60d080b1006c1ea00a83422a2806a1d78ea20d88f6612c879a060860207381021d9801a992895e2328d56063809a10181120f383be14b41eb00a834203841e70d881d607841db1ae893e99641cf00a9229064c75e1d680b1060c18206480260d881ce0789cc24779d7e0d881e223c8101073c1d6064419b29c9e25064c34206441971ce8001064c192150852d064e64a48a8112063c3620268001060c3623cc834201a4173155800505bced6001849a066416b37b8161005caee0058921027c2f2754809d019c06600041630098321054d96a2188872659414f6e19b7e219996d003c8ae0128002003814e3f288661299945003c8ae0128002003815221c8fbd054cfc2000400f218886e003414f1299ae5030c0c2000414772099ce21b9c59050db8671884a20a7413b183a10902dc0b6000413328e979d04bc98a57e40b702d8ed5016c05a059412b00a81270d88131043c02648740bf3fb8eaa02f85b2743a25e81d83866aa852d040c10e0d88101043d60e0d386e60da94ba9ce88a2583410b1df9ec9041ca3200040d33158c6a058850d009c02604794860348fce22140fb07da649035caae01240d300980a61ed8d96521836202a402702980261ed80a616c839208184423f78c2d029c0a616683e9029c3424d540a30e18bda3138061027cb9e308812901dc7c205940633408e0242b403700d80624c4807606d9811018c06213d8786148406310b806213d8b862e38b760278e1675b80a214b8402147844e4c4842205a40a301d859e96681121ac40370278cae2e3807e028803608d84bd028c07e01d84f62e389361e180a6167809e341809e32b80a213d807e2e380761a2851e0188b7675b840231ea01e48a40a70278cf210b40931e59e7d01dc09e32b80a2992406301884f64c4877614840632e18b762d98b8e3a9a4a201d8062167407713d8b762d981261dd830a146852239c807e1fd406301d852e3c09d6621580621ed407711f852e32f84526218436651406b54e83625a4405f01784ee02781467a593124c39aa614480a601d9229017c0ca017809e051808605c890a00f81c6024814201a40930278152) (ReplayFast.packedGroup 6 0x15c896608f40c73e281961a781cd006c02e00640c3365a2e502ec0f607140b707281c5028cd9607d409f0b881c5026c292071408336585e5019c0ba071406396481c5017c8d6071405b36588f9010cfee071403f3658ff5007dd7a03e4003007800200bccba03e401f000801b14c855e049400f009823e0f6a22d000c002082828e071800e14b8c32006828a2578222007400f00b801a04080020a38912088800e04185122d78ffd00bc102000828e3fd800f00380020a381c6009820a24289120888cde051401b000828e006402b00a80c1003c0020a381c60058c26000828a0a3820a257800e8da801f07180260408cde00ea22e452918e3748d120bb878624e400f000802e01782220414003000801e003820207ba38205a833d003c00e006401f000800e007801a00f80428da816a1204043009810200e8042049848288ba38644f8c7a767811e04380fe75e81d63cca4f2023404337b9856019401f000815a057801e00f8042022a36a05a8512893833e188809d010c102056815e4c4810600e825208381ba06c804e45f9229007c98e07140030038002006c1c6005c56214d8125000c15a003803e00680024c4803e003815a0068002040815e0058112007872a09482b9007c0ea027a3ae013838a10e87ad000c002125814d006d8561a08e05005c10214b801600e852a049401704080820028a321ca825242d922a039874d003c01a00f809a005815e056800e0cc83063588e129278512040805a0a48002041803a02d8662007832208384ae13f9c51003c15a006809a33d8cf20038386630a162018a19e0168f79003c15a006802600f809a00580420038dda4c49e06016c6b204480e600280c228c401b040809a00580a228c872a094815e056801a247891a016800e1ac80e6030405b91a86062f998c2137817e4178059006c15e04080a21ca8a320718cde02680160c1805e03186aa0cca24e06880d213f9bba05d82b610c813a234801a69440d30408cde05b8dca0fd40c70288a3201780160c1815e040872a094809a7488bf26ef8ba68f080c63fd846d031c48a13f88120e8823a04640a300581c605c8b72000815e00980a23fd800a698809d028c1563728165026c10202881420479312000803a0438099028c142047801604080a202286b20448082002810e1ca80fd028c2ca14b808a027c11248a4083384a1ea05840370358096085401700593c20408bce3348c2600b83868da810600e803633f8ab600f80a2023811e2c48a8e0a08e320a6a73e1ac4037005810200ba36a00e83864f08bce2e18cf232d8035016ccca0274037071802600d805a3fd8ffe3bfa37900dc98e13a801900bcbce05a8cfe9698035005c342144815e0568016017810603788e604480ea4c481c6138804e31ea44609f80d1005c15a057834214480162f6a36a0ed846200b81d20cca24e02083520224083040803a000851204880da08a8592182804e03c81ae03194160ba82d202041d3040a36a00e815e00b83421188bda0ed8016056803e23f89160718cde07483f60d581be00643578da8089074c1020718cde00ea4b20738002144848a7e386f6159864a047869e020917e01381ae074435306b84fa05d804d0d0e3860cfc05e28c80de071800a058432b7cd804d0c9c126349823d09fd22a8eb827d09dc126348808d08ece7608e420f25c823d054c20e071403300c8275053c5be054814d09cc10e03f401b006827104bc01a04b432300687610c4c01a22f42f30069d390bbc01a1a5429b006a5950a5c01a5374253006927108fc01a57f41ff006963d077c01a52441cf00695d5068c01a5804197006949d04dc01a49d412b006926d049c01a56540ff006953d03dc1fe0838299037c10228c80dd02fc0d60bb40470468009006c01a04081ce0d78096065402b0aa80e61c2401b02f811e006802a0d781ae06f81a206d810207380f62c880260d883424b2969e88c9142312825201180c39ac804e09b80fe0b740bf006802a0d781be06d817a04080f62c880260d8810e5a7a23244f914243f8c4a75f835624c402b0d8810203d8b22009802a0d080be5ac80c229881c5030c1ce0d7834200a83620498572006802682d828e5a7808a25c8112030813502fc1ce040835e0d0802a0d8812615c80f6009812a07181de02f828e25c811e022986e044831204dc00a059412b040802a03d8b2200680260d88d96786913e45090fe75f94662b187867ad893a959969d049c8de04a40f70d68362049834203d41270d8802a0498aa64a5412700a8342196802a04983620d092ca0d78b328d28026030800204480e60a582f200283f204d81620f8401b006836212e823d050c1b67c840c31ce810102dc0b60308141072cd66072431f0259f390c2c1ba02242870a181c50c1c39e0c0ce0607142ff093820608542fb07f81c50bdc02696381010b8ce0e13082310a7c1c607f829d0a4c29216f42db0a481c509dc19e09d423b2fa82390b5c0d602582e1)) (q (ReplayFast.packedGroup 6 0x1680cd006c04a02e812e038836a02682a6006804206a801e2a982660b9401f04b804206d80ae06e808601881220da809a007817a01482a6009874603b995a09e9146025913a00c804604782b214b404304b836a974809900cc69204580bd007dd7a04b401b00882a600c4013047810e007811e01f804201a801a04d812a0498b260229a06451913a4509d7e44f9d9e2a381b67ed929a79d808e03180d603a99ea40f801101fc0fe01a8419010c11e022806a2c9809e681914a463803e01f80aa01080fd02acd1212ca0fa01080c101fc04614b807e4c180f63098042023811a03f825611e400704280aa1cc800504fc20613240bb0db8049016cbe201680ba13240170078101002c016002413b0c98009030c2760024003002800203040a3002800202841330008235014c00201440af00080ad04bc0022c24123002800228941172a08009020c08200241130008311042c002397800903dc5d600240ef000a61d03ac9ca00240e725a8009038c00219740df7e28009036c3aa00240d747b8009034c18a002405b0168009033dc7600240bb00280028a340b7786800902cde1e00240ab3378009027ccda002409b0008bb5022c9860024087000813101fcdd2002407b0008b3501dcc32002406f3ea800901ac0aa00240633498009012c00215c40471508009010c54a002403f153800900dc03e002401f000800a3978245002c00201180420238572009800a00d823e00781ce061812601280b632e80fd00ecf2a040403700283660008026012803a054804215c8c9244f9d9e011808e00d8062049405f75e80fd00dc5c200d404b000804204b800900ec00201180420238026012812600e823e34c831100ec04a00280fa00e8002010802615c8c9244f9d9e0498046023810293c804f75e81cd00ec00200e800a03e82a601085720128126011808e009824e017804e872913e7678063007810293c81cd013c24e0108b3a0948a8e29f811e06880da07e832d007c01e002404b00b8009011c1d600d40430db800900ec366002403703e800b0008046002803600e8026012804204781020d38b1217a922a2a380ca0258112324898214b91461af8c364399dfe993404b1f1804500ec00a011878a0ff403700e8045002c0020028b0a000800a0a5a5d2000800a00d81321c6865e011817a012819e06d81aa02b875234c82f647991ea442914e0a582a601382660b589723a4404f0008026987a2320b0404b000800a2c24037000800a00d81ba2c240370a1800a022806e000865e0a58b0a039825d002c026011804e01e828600d808a48a8062044898201d87c2002403701380460528046013807a06f8286009834e48a82128ee8036324913e767806900dc00206c81a60938096035803601280860ca9d6101ac04601f811e01a8112092407f01187da040407b013809a011834e038404f0508026011804e0a181ba03aa3ae01b807a324913e0da9d9e02782a69a980e60cd8afe0978742254807e02c409f0b3810a0778ebe1d4807f34482f501ec1ba0a1804608980622bf88da1f78621013c09a011807a03381c21d4809e02e813e06a80d206382a60b5824201f826601381fe09888e609a8101034c36a01140bb011806202e409f026807a07080461d49d7a027818102ec36a063409f3a889822a28766040409b011809a0da922a32e80dd026c9662c38026027817a03d82da02580ba2d38a2e2a39f42047910202690f27f340bb00980f62598b0e44f914243f90f27d09cca20b87e600d409f25988c22c380260188c9245090f223b80ba974809d02ec34e011409f0008b1901ac0467ce81027688069019ca8a009809d018c2da0a84047000806215c81ce009806608f80ba03f804602394ae0508125011c04602e997a03f40bb019823e0348046018825202d82be07c40b7000831615c88c22c38026073808e0c88ea20408f2a791876647991ea28a8a2e4428aca0c69f41019c0020118062073825215c828602d80fe043811e01980ba040808e0c889822a28ee102dc0460a981ba7d2404748a802601881ce0118286086823e02d9fd602340b7000857252b8115011c0020658a92009825215c8062011809e08f81ba03a81d68eb806e02d81d9027cc9245190e645090f244f90fe2608b0e23080f680a88ee05e8d12334808a7ac8305011c0020658a9215c8b0e0098062073809e08f80d2230a422450914643c913a23b8cd203b811e0118a9a07882f103bc00200981d60be83123448301011c09e0658a9201883de0118101027c25206e80ea089a3ae01b80ee407404700080620738e9e15c8b0e009823e03488c29088eee83b913e4508c2643f90f223a88ee1f98f4e16f804602741177c8812503dd0ca8e8406375e806203cc27204740eb0a18309018c002040802615c9d7a018808e33a922a7ce809676c8c9209091427d69d7e068a58679a8a31034c002034403b00e8101037c1de0e6811502ec09602e40db064829d026c2fa02640d3) (ReplayFast.packedGroup 4 0x8f90ce344a5b204e402b006809e08f914243c825a1f9914a463801e0238026004819200a823201c80a20879fd500ac01a007808e0948c2607a81e60368c2a344809204e400b007808e001833a002400f001801e066808d001c0fa001800e08f824e008c01a2c3802602d91464398a8a022882e29c80fe48a810e04782b214b8076015400f29c80fe249922a043811e0ac852e006808a0408416032809601d800d001c0fe03c922a03e81020068b0e00981ce00b81261d6803202d913e43f80d208f802200188e5008c01a007808e3cd8b3e094935200a81a201e80220c381a62369cc61fa81322c1856a63f4033007808e3cd8b3e094809639681064d4802a01e9c9500bc01a007808e3aa8f361e1a5b23ed8d1208f90ce02582de1c2822e0aa843209b8105007c102006803a00ca73a03f8f2a01b8b260278f6600d801202280d608f802e007a22e44f91427679d7e7638f5280081cd00cc032065403b3d98126030801a0408f2a3d980a600c819600d8112004803e0078c9244f9d9e02c8f7603f81ba00e401f025801d00ec75e79d81cd00cc0320b1922900cc01a009808a2a4a1ca44f9d9e00c812600ea736039823d00cc0de013401f006819208182fe))))) (q (ReplayFast.packedGroup 2 0x75e8005000c006017810200680260048316001800208f834a007808e001a4da2be8d7a06f813e0088959000c01a24980fa0028002019400b0c79229001c01a001801e0238b3e009808a003800a04080123aa802e00a995a1e481a206582a6515402f006800a007808e00981020048eaa) (ReplayFast.packedGroup 1 0x1600280fe00080060d1819607c82ae0d282b2020400b)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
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
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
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
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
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
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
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
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  intro h16 h22 h24 h48 h70 h78 h88 h92 h93 h96 h112 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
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
  have good : Claims4 f s29879 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z986,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u78 78) u126 126),Z986,Z986⟩,⟨Z1770,(zp true [37,38,55] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.2.1.2.1.2.2,(zp false [29,30,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z179,(zb 38 1 (by decide)),Z179,Z179⟩,⟨Z1190,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1190,Z1190⟩,⟨(R u70 Z1979 70),(zp false [30,63] [40] 1 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86)⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(zp true [7,26] [16] 1 0 (by decide)),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1339,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1339,Z1339⟩,⟨Z2197,(zp false [6,29,63] [] 0 0 (by decide)),Z2197,Z2197⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1510 93),(zp true [19,35,62] [] 0 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk109.2.1.2.1.1,(zp false [17,54,63] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 59 1 [57,63,51] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 6 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1003,(zp true [7,22,59] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨bk107.1.1.2.2.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2652,(zp false [29,53,57] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 47 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u24 Z1208 24),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2032,(zp false [3,17,39] [] 0 0 (by decide)),Z2032,Z2032⟩,(zl 54 0 [55,50,62,38,22] (by decide))⟩,⟨⟨Z459,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z459,Z459⟩,⟨Z1366,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1366,Z1366⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 57 0 [59,61,49] (by decide))⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨Z1572,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [18,29,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 61 0 [63,57,53] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 18 4 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R Z1068 u29 29),(zp true [7,55,62] [] 0 0 (by decide)),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1869,(zp false [18,29] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨Z2674,(zp false [51,53,63] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z305,(zb 54 2 (by decide)),Z305,Z305⟩,⟨(R Z1279 u29 29),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u48 Z2060 48),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u48 Z2060 48),(R u48 Z2060 48)⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1416,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1416,Z1416⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [35,37] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u93 Z1612 93),(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.1.1.2.1.1,(zp false [20,33,63] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 30 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u24 Z1152 24),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨bk45.1.1.2.2.1,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z340,(zb 61 0 (by decide)),Z340,Z340⟩,⟨Z1313,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨Z2094,(zp false [3,39,54] [] 0 0 (by decide)),Z2094,Z2094⟩,(R u24 (zu 55 0 [53,39,23] (by decide)) 24)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,25] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1432,(zp true [19,22,55] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.1.2.2.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z957,(zp true [59,62] [32] 0 1 (by decide)),Z957,Z957⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨bk49.1.2.2.2.2.2,(zp false [24,57,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(R u48 (zu 63 0 [62,55,47] (by decide)) 48)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z991,(zp true [7,19,22] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1775,(zp true [55,59,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.1.1.2.1,(zp false [29,33,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z184,(zb 41 0 (by decide)),Z184,Z184⟩,⟨Z1194,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1194,Z1194⟩,⟨(R u70 Z1985 70),(zp false [53,63] [40] 1 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(zp true [7,59] [32] 0 1 (by decide)),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1343,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1343,Z1343⟩,⟨Z2201,(zp false [9,17,29] [] 0 0 (by decide)),Z2201,Z2201⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u16 Z683 16),(zp true [22,55] [32] 0 1 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1516 93),(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u48 bk45.2.2.1.1.2.2 48),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),(R u48 bk45.2.2.1.1.2.2 48),(R u48 bk45.2.2.1.1.2.2 48)⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 9 4 (by decide)),Z35,Z35⟩,⟨(R u24 Z1007 24),(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1837,(zp false [17,20] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨Z2660,(zp false [30,39,53] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 10 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u24 (R u22 Z1212 22) 24),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z2046,(zp false [3,18,29] [] 0 0 (by decide)),Z2046,Z2046⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z478,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z478,Z478⟩,⟨Z1385,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,39,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R u16 Z788 16),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1581,(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),Z1581,Z1581⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,54,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 23 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u24 (R u22 Z1096 22) 24),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨Z1876,(zp false [20,29] [40] 1 0 (by decide)),Z1876,Z1876⟩,(zl 51 1 [50,49,59,35,19] (by decide))⟩,⟨⟨Z323,(m.conC 9 (by decide)),Z323,Z323⟩,⟨(R u93 Z1286 93),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u48 Z2067 48),(zp false [3,29,33] [] 0 0 (by decide)),(R u48 Z2067 48),(R u48 Z2067 48)⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1420,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1420,Z1420⟩,⟨(R u48 bk43.2.1.2.2.1.2 48),(zp false [17,24,63] [] 0 0 (by decide)),(R u48 bk43.2.1.2.2.1.2 48),(R u48 bk43.2.1.2.2.1.2 48)⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [37,38] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1617,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1617,Z1617⟩,⟨bk113.1.2.1.1.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨Z162,(zb 33 0 (by decide)),Z162,Z162⟩,⟨(R u24 Z1156 24),(zp true [11,19,25] [] 0 0 (by decide)),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨bk109.1.1.2.1.2,(zp false [29,39] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z344,(zb 61 4 (by decide)),Z344,Z344⟩,⟨Z1318,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1318,Z1318⟩,⟨(R Z2100 u112 112),(zp false [6,9,29] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zl 55 0 [54,53,51,63,39] (by decide))⟩,⟨⟨Z579,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z579,Z579⟩,⟨Z1437,(R (zp true [19,25,31] [] 0 0 (by decide)) u96 96),Z1437,Z1437⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,30,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨Z967,(zp true [7,11,19] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R u24 (R u16 Z1645 16) 24),(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zu 63 0 [61,59,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 3 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u24 Z995 24),(zp true [7,19,38] [] 0 0 (by decide)),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1780,(zp false [3,20] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨Z2626,(zp false [29,39,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z188,(zb 41 4 (by decide)),Z188,Z188⟩,⟨(R Z1198 u88 88),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1990,(zp false [3,6,39] [] 0 0 (by decide)),Z1990,Z1990⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨(R u70 Z392 70),(zp true [11,19] [32] 0 1 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1353,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨Z2205,(zp false [9,18,63] [] 0 0 (by decide)),Z2205,Z2205⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u16 Z732 16),(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u22 Z1530 22),(R (zp true [22,25,31] [] 0 0 (by decide)) u96 96),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1019,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z1019,Z1019⟩,⟨Z1849,(zp false [17,39] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨Z2665,(zp false [39,51,53] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨(R (R (R u70 Z294 70) u78 78) u86 86),(zb 51 0 (by decide)),(R (R (R u70 Z294 70) u78 78) u86 86),(R (R (R u70 Z294 70) u78 78) u86 86)⟩,⟨(R u24 (R u22 Z1216 22) 24),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨Z2050,(zp false [3,20,29] [] 0 0 (by decide)),Z2050,Z2050⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z488,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z488,Z488⟩,⟨(R Z1407 u92 92),(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R u48 (R u16 Z793 16) 48),(R (zp true [31,55] [32] 0 0 (by decide)) u96 96),(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨Z1591,(R (zp true [25,31,62] [] 0 0 (by decide)) u96 96),Z1591,Z1591⟩,⟨bk113.1.1.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 24 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u22 Z1104 22),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1883,(zp false [20,39] [40] 1 0 (by decide)),Z1883,Z1883⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z329,(m.conC 2 (by decide)),Z329,Z329⟩,⟨(R u93 Z1293 93),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2078,(zp false [3,29,54] [] 0 0 (by decide)),Z2078,Z2078⟩,(R u24 (zu 55 0 [54,53,23] (by decide)) 24)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1424,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1424,Z1424⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z924,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z924,Z924⟩,⟨(R u24 Z1627 24),(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨Z2522,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 33 5 (by decide)),Z167,Z167⟩,⟨Z1161,(zp true [11,19,59] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1955,(zp false [29,53] [40] 1 0 (by decide)),Z1955,Z1955⟩,(R u22 (zu 53 0 [55,37,21] (by decide)) 22)⟩,⟨⟨Z348,(zb 62 2 (by decide)),Z348,Z348⟩,⟨Z1322,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1322,Z1322⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,18,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1497 93),(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.2.1.1.2.1,(zp false [17,33,63] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨Z971,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.1,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(R u48 (zu 63 0 [59,55,47] (by decide)) 48)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 3 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z999,(zp true [7,22,26] [] 0 0 (by decide)),Z999,Z999⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2647,(zp false [29,51,54] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z192,(zb 44 0 (by decide)),Z192,Z192⟩,⟨(R u24 (R u22 Z1204 22) 24),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1204 22) 24),(R u24 (R u22 Z1204 22) 24)⟩,⟨(R Z2018 u47 47),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1360,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨bk43.2.1.1.1.1,(zp false [9,24,29] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R Z774 u80 80),(zp true [26,41] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u22 Z1537 22),(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk109.2.1.2.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,bk109.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1856,(zp false [17,63] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2669,(zp false [39,53,57] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u86 86),(zb 51 4 (by decide)),(R (R (R u70 Z298 70) u78 78) u86 86),(R (R (R u70 Z298 70) u78 78) u86 86)⟩,⟨(R u24 Z1226 24),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u48 Z2054 48),(zp false [3,20,53] [] 0 0 (by decide)),(R u48 Z2054 48),(R u48 Z2054 48)⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z500,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),Z500,Z500⟩,⟨(R Z1411 u92 92),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R u16 Z798 16),(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R Z1596 u29 29),(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),(R Z1596 u29 29),(R Z1596 u29 29)⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u47 47)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 26 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1148,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z1887,(zp false [20,57] [40] 1 0 (by decide)),Z1887,Z1887⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z333,(m.conC 8 (by decide)),Z333,Z333⟩,⟨Z1309,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u126 126),Z1309,Z1309⟩,⟨Z2085,(zp false [3,33,39] [] 0 0 (by decide)),Z2085,Z2085⟩,(R u24 (zu 55 0 [54,39,23] (by decide)) 24)⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1428,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1428,Z1428⟩,⟨bk107.2.2.1.1.1,(zp false [17,29,33] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z933,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z933,Z933⟩,⟨(R u24 (R u16 Z1633 16) 24),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨bk49.1.2.1.2.1,(zp false [24,29,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zu 63 0 [62,61,31] (by decide))⟩⟩,⟨⟨⟨Z175,(zb 37 1 (by decide)),Z175,Z175⟩,⟨Z1186,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z1186,Z1186⟩,⟨(R Z1969 u6 6),(zp false [29,63] [40] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(zu 53 1 [52,55,37] (by decide))⟩,⟨⟨Z352,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z352,Z352⟩,⟨Z1326,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2175,(zp false [6,29,39] [] 0 0 (by decide)),Z2175,Z2175⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [19,35] [16] 1 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1504 93),(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk109.1.2.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨Z981,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z981,Z981⟩,⟨Z1754,(zp true [35,37,55] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.2.1,(zp false [29,30,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(R (R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z988,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1771,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1771,Z1771⟩,⟨bk113.2.1.2.2.1,(zp false [29,33,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z180,(zb 38 2 (by decide)),Z180,Z180⟩,⟨Z1191,(zp true [11,26,59] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1981,(zp false [30,63] [46] 0 1 (by decide)),Z1981,Z1981⟩,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u86 86) u126 126)⟩,⟨⟨(R u24 Z363 24),(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1340,(R (R (zp true [13,31,55] [] 0 0 (by decide)) u78 78) u96 96),Z1340,Z1340⟩,⟨Z2198,(zp false [6,53,54] [] 0 0 (by decide)),Z2198,Z2198⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1513 93),(zp true [19,37,55] [] 0 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2328 109),(zp false [17,57,63] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 59 1 [57,63,43] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 6 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1004,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z1004,Z1004⟩,⟨bk107.1.1.2.2.2.1,(zp false [9,29] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2653,(zp false [29,53,63] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 47 2 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u24 Z1209 24),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2041,(zp false [3,17,51] [] 0 0 (by decide)),Z2041,Z2041⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨Z471,(zp true [11,62] [32] 0 1 (by decide)),Z471,Z471⟩,⟨Z1367,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1367,Z1367⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1577,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z1577,Z1577⟩,⟨(R u48 (R u16 Z2453 16) 48),(zp false [18,30,63] [] 0 0 (by decide)),(R u48 (R u16 Z2453 16) 48),(R u48 (R u16 Z2453 16) 48)⟩,(zu 61 0 [63,57,29] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 18 5 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u93 Z1082 93),(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1870,(zp false [20,24] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨Z2675,(zp false [51,57,63] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨Z310,(m.conC 3 (by decide)),Z310,Z310⟩,⟨(R u93 Z1281 93),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u48 Z2063 48),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u48 Z2063 48),(R u48 Z2063 48)⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1417,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1417,Z1417⟩,⟨bk43.2.1.2.2.1.1,(zp false [17,24,29] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [35,38] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u93 Z1613 93),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk113.1.2.1.1.1,(zp false [20,39,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 30 1 (by decide)),Z139,Z139⟩,⟨(R u24 Z1153 24),(zp true [11,14,35] [] 0 0 (by decide)),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z341,(zb 61 1 (by decide)),Z341,Z341⟩,⟨Z1314,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨(R Z2096 u112 112),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u24 (zu 55 0 [51,63,23] (by decide)) 24)⟩,⟨⟨Z565,(R (zp true [14,31] [16] 0 0 (by decide)) u96 96),Z565,Z565⟩,⟨Z1433,(zp true [19,22,59] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z958,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z958,Z958⟩,⟨(R u16 Z1641 16),(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(R u48 (zu 63 0 [62,47,31] (by decide)) 48)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 0 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z992,(zp true [7,19,26] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1776,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z1776,Z1776⟩,⟨bk113.2.1.1.1.2.2,(zp false [29,33,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z185,(zb 41 1 (by decide)),Z185,Z185⟩,⟨(R Z1195 u88 88),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u70 Z1987 70),(zp false [53,63] [46] 0 1 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,(zu 54 0 [55,52,62] (by decide))⟩,⟨⟨(R u70 Z380 70),(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1350,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1350,Z1350⟩,⟨Z2202,(zp false [9,17,57] [] 0 0 (by decide)),Z2202,Z2202⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z724,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z724,Z724⟩,⟨(R u93 Z1517 93),(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u48 bk45.2.1.2.2.2.2 48),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R u48 bk45.2.1.2.2.2.2 48),(R u48 bk45.2.1.2.2.2.2 48)⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 9 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u24 Z1008 24),(zp true [7,26,59] [] 0 0 (by decide)),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1838,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1838,Z1838⟩,⟨Z2661,(zp false [33,39,53] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 48 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u24 (R u22 Z1213 22) 24),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z2047,(zp false [3,18,39] [] 0 0 (by decide)),Z2047,Z2047⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨Z480,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z480,Z480⟩,⟨Z1397,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨(R u16 Z789 16),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1582,(zp true [25,26,59] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 23 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u24 (R u22 Z1097 22) 24),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨Z1879,(zp false [20,29] [46] 0 1 (by decide)),Z1879,Z1879⟩,(zl 51 1 [50,55,59,35,19] (by decide))⟩,⟨⟨Z324,(zb 57 0 (by decide)),Z324,Z324⟩,⟨(R u93 Z1287 93),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u48 Z2069 48),(zp false [3,29,39] [] 0 0 (by decide)),(R u48 Z2069 48),(R u48 Z2069 48)⟩,(m.sepC 55 (by decide))⟩,⟨⟨Z512,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z512,Z512⟩,⟨Z1421,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1421,Z1421⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z883,(zp true [37,55] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1618,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1618,Z1618⟩,⟨bk113.1.2.1.1.2.1,(zp false [20,53,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z164,(zb 33 1 (by decide)),Z164,Z164⟩,⟨(R u24 Z1157 24),(zp true [11,19,26] [] 0 0 (by decide)),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨bk109.1.1.2.2.2.2,(zp false [29,39] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(zu 53 0 [52,61,37] (by decide))⟩,⟨⟨Z345,(zb 62 0 (by decide)),Z345,Z345⟩,⟨Z1319,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1319,Z1319⟩,⟨(R Z2101 u112 112),(zp false [6,17,29] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R u16 Z582 16),(zp true [14,37] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1439,(zp true [19,25,59] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk109.1.2.2.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨Z968,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z968,Z968⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(R u48 (zu 63 0 [61,55,47] (by decide)) 48)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 3 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u24 Z996 24),(zp true [7,19,55] [] 0 0 (by decide)),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1781,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1781,Z1781⟩,⟨Z2628,(zp false [29,39,54] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z189,(zb 42 0 (by decide)),Z189,Z189⟩,⟨(R Z1199 u88 88),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,(zp false [3,9,29] [] 0 0 (by decide)),Z1996,Z1996⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [11,22] [32] 0 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1354 u92 92),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2206,(zp false [9,20,29] [] 0 0 (by decide)),Z2206,Z2206⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z764,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z764,Z764⟩,⟨Z1532,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1532,Z1532⟩,⟨bk45.2.1.2.1.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 17 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1025,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),Z1025,Z1025⟩,⟨Z1850,(zp false [17,51] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨Z2666,(zp false [39,51,54] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(zb 51 1 (by decide)),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R u24 (R u22 Z1217 22) 24),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨(R u48 Z2051 48),(zp false [3,20,33] [] 0 0 (by decide)),(R u48 Z2051 48),(R u48 Z2051 48)⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z489,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z489,Z489⟩,⟨(R Z1408 u92 92),(R (R (zp true [13,55,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,18,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1592,(zp true [25,41,59] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 24 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u24 (R u22 Z1106 22) 24),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z1884,(zp false [20,51] [40] 1 0 (by decide)),Z1884,Z1884⟩,bk49.2.2.1.2.1⟩,⟨⟨Z330,(zb 59 0 (by decide)),Z330,Z330⟩,⟨Z1304,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨Z2079,(zp false [3,29,57] [] 0 0 (by decide)),Z2079,Z2079⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1425,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z1425,Z1425⟩,⟨bk107.2.1.2.1.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R Z930 u86 86),(zp true [41,62] [16] 1 0 (by decide)),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u16 Z1628 16),(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zu 63 0 [62,61,59] (by decide))⟩⟩,⟨⟨⟨Z172,(zb 35 2 (by decide)),Z172,Z172⟩,⟨Z1164,(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),Z1164,Z1164⟩,⟨Z1964,(zp false [29,53] [46] 0 1 (by decide)),Z1964,Z1964⟩,(zu 53 0 [49,61,37] (by decide))⟩,⟨⟨Z349,(zb 62 3 (by decide)),Z349,Z349⟩,⟨Z1323,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1323,Z1323⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,20,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [19,26] [16] 1 0 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1500 93),(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨Z972,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z972,Z972⟩,⟨Z1731,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(R u48 (zu 63 0 [59,47,31] (by decide)) 48)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 3 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u24 Z1000 24),(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2648,(zp false [29,51,57] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z193,(zb 44 4 (by decide)),Z193,Z193⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨(R Z2020 u47 47),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,35] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1361,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1361,Z1361⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,24,63] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨(R Z775 u80 80),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1538,(R (zp true [22,31,55] [] 0 0 (by decide)) u96 96),Z1538,Z1538⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(zp false [18,29,53] [] 0 0 (by decide)),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1038 u88 88),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1857,(zp false [17,63] [46] 0 1 (by decide)),Z1857,Z1857⟩,⟨Z2671,(zp false [39,53,63] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨(R (R (R u70 Z299 70) u78 78) u86 86),(zb 51 5 (by decide)),(R (R (R u70 Z299 70) u78 78) u86 86),(R (R (R u70 Z299 70) u78 78) u86 86)⟩,⟨(R Z1275 u29 29),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2055,(zp false [3,20,63] [] 0 0 (by decide)),Z2055,Z2055⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z501,(R (R (zp true [13,31] [32] 0 0 (by decide)) u78 78) u96 96),Z501,Z501⟩,⟨Z1412,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u78 78) u126 126),Z1412,Z1412⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,20,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u93 Z1609 93),(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,29,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u47 47)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 27 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u24 Z1149 24),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1888,(zp false [20,63] [40] 1 0 (by decide)),Z1888,Z1888⟩,bk113.2.2.1.1.1⟩,⟨⟨Z334,(zb 59 4 (by decide)),Z334,Z334⟩,⟨Z1310,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1310,Z1310⟩,⟨Z2087,(zp false [3,33,53] [] 0 0 (by decide)),Z2087,Z2087⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1429,(zp true [14,37,62] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨(R Z2294 u112 112),(zp false [17,29,39] [] 0 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,bk107.2.2.2.1.1⟩,⟨⟨(R Z934 u86 86),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u24 Z1634 24),(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨bk49.1.2.2.2.1,(zp false [24,29,54] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zu 63 0 [62,59,55] (by decide))⟩⟩,⟨⟨⟨Z176,(zb 37 2 (by decide)),Z176,Z176⟩,⟨Z1187,(zp true [11,25,35] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R u70 Z1973 70),(zp false [29,63] [40] 1 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨Z353,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z353,Z353⟩,⟨Z1327,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1327,Z1327⟩,⟨Z2176,(zp false [6,29,51] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u93 Z1506 93),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,51,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 59 1 [58,57,63] (by decide))⟩,⟨⟨Z983,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨Z1755,(zp true [35,38,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.2.1.2.1,(zp false [29,30,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(R (R (R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(m.conC 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z989,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z989,Z989⟩,⟨Z1772,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1772,Z1772⟩,⟨bk113.2.1.2.1.2.1,(zp false [29,33,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z181,(zb 38 3 (by decide)),Z181,Z181⟩,⟨Z1192,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1192,Z1192⟩,⟨(R u70 Z1982 70),(zp false [51,63] [46] 0 1 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R (R (zl 53 1 [52,49,61,37,21] (by decide)) u86 86) u126 126)⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1341,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1341,Z1341⟩,⟨Z2199,(zp false [9,17,24] [] 0 0 (by decide)),Z2199,Z2199⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [22,35] [32] 0 1 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1514 93),(zp true [19,38,55] [] 0 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u48 bk45.2.2.1.1.2.1 48),(zp false [18,20,29] [] 0 0 (by decide)),(R u48 bk45.2.2.1.1.2.1 48),(R u48 bk45.2.2.1.1.2.1 48)⟩,(zu 59 1 [57,51,43] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 9 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1005,(zp true [7,22,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk107.1.2.1.1.1,(zp false [17,18] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2654,(zp false [29,54,63] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 47 3 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u24 Z1210 24),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2043,(zp false [3,17,53] [] 0 0 (by decide)),Z2043,Z2043⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨Z472,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z472,Z472⟩,⟨Z1371,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u78 78) u126 126),Z1371,Z1371⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,29,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1579,(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),Z1579,Z1579⟩,⟨(R u48 (R u16 Z2455 16) 48),(zp false [18,39,51] [] 0 0 (by decide)),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,(zu 61 0 [63,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 20 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u93 Z1083 93),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1873,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1873,Z1873⟩,⟨Z2676,(zp false [53,57,63] [] 0 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨Z320,(zb 54 5 (by decide)),Z320,Z320⟩,⟨Z1283,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1283,Z1283⟩,⟨(R u48 Z2064 48),(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),(R u48 Z2064 48),(R u48 Z2064 48)⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨Z509,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z509,Z509⟩,⟨Z1418,(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),Z1418,Z1418⟩,⟨(R u48 bk43.2.1.2.2.2.1 48),(zp false [17,24,54] [] 0 0 (by decide)),(R u48 bk43.2.1.2.2.2.1 48),(R u48 bk43.2.1.2.2.2.1 48)⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u93 Z1614 93),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,39,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 30 3 (by decide)),Z141,Z141⟩,⟨(R u24 Z1154 24),(zp true [11,14,37] [] 0 0 (by decide)),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨bk109.1.1.2.1.1,(zp false [29,33] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z342,(m.conC 7 (by decide)),Z342,Z342⟩,⟨Z1315,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨(R Z2097 u112 112),(zp false [3,39,63] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u24 (zu 55 0 [51,39,23] (by decide)) 24)⟩,⟨⟨(R u16 Z576 16),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1434,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1434,Z1434⟩,⟨(R (R u45 Z2312 45) u47 47),(zp false [17,29,63] [] 0 0 (by decide)),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z959,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨(R u24 (R u16 Z1642 16) 24),(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zu 63 0 [61,59,55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z993,Z993⟩,⟨Z1777,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z1777,Z1777⟩,⟨bk113.2.1.1.2.2.2,(zp false [29,33,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z186,(zb 41 2 (by decide)),Z186,Z186⟩,⟨(R Z1196 u88 88),(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u70 Z1988 70),(zp false [57,63] [46] 0 1 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(zu 54 0 [55,50,62] (by decide))⟩,⟨⟨(R u70 Z383 70),(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1351,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1351,Z1351⟩,⟨Z2203,(zp false [9,17,63] [] 0 0 (by decide)),Z2203,Z2203⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u16 Z726 16),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u93 Z1518 93),(zp true [19,59,62] [] 0 0 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk45.2.1.2.2.1,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 15 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1009,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z1009,Z1009⟩,⟨Z1841,(zp false [17,29] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨Z2662,(zp false [33,53,63] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R u70 Z277 70),(zb 48 4 (by decide)),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u24 (R u22 Z1214 22) 24),(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z2048,(zp false [3,18,51] [] 0 0 (by decide)),Z2048,Z2048⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨Z483,(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),Z483,Z483⟩,⟨Z1403,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u78 78) u126 126),Z1403,Z1403⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u48 (R u16 Z790 16) 48),(R (zp true [31,55] [16] 0 0 (by decide)) u96 96),(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1589,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1589,Z1589⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 23 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u24 (R u22 Z1099 22) 24),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z1880,(zp false [20,30] [40] 1 0 (by decide)),Z1880,Z1880⟩,(zl 51 1 [49,55,59,35,19] (by decide))⟩,⟨⟨Z325,(zb 57 1 (by decide)),Z325,Z325⟩,⟨Z1290,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1290,Z1290⟩,⟨Z2072,(zp false [3,29,51] [] 0 0 (by decide)),Z2072,Z2072⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1422,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1422,Z1422⟩,⟨bk43.2.2.1.1.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z907,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z907,Z907⟩,⟨(R Z1623 u96 96),(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk113.1.1.1.1.1,(zp false [20,53,63] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z165,(zb 33 3 (by decide)),Z165,Z165⟩,⟨(R u24 Z1158 24),(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨bk109.1.1.2.2.2.1,(zp false [29,51] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zu 53 0 [55,61,37] (by decide))⟩,⟨⟨Z346,(m.conC 6 (by decide)),Z346,Z346⟩,⟨Z1320,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1320,Z1320⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,17,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨Z593,(zp true [14,59] [32] 0 1 (by decide)),Z593,Z593⟩,⟨(R u93 Z1493 93),(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk109.2.1.1.1.1,(zp false [17,33,51] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z969,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z969,Z969⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zu 63 0 [61,55,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 3 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z997,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z997,Z997⟩,⟨Z1782,(zp false [3,29] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨Z2645,(zp false [29,39,63] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z190,(zb 42 1 (by decide)),Z190,Z190⟩,⟨(R u24 (R u22 Z1202 22) 24),(zp true [11,41,59] [] 0 0 (by decide)),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z2006,(zp false [3,9,39] [] 0 0 (by decide)),Z2006,Z2006⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,26] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1355 u92 92),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk43.1.2.2.2.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk113.2.2.2.2.2.1⟩,⟨⟨(R Z772 u80 80),(zp true [26,35] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u22 Z1534 22),(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨bk45.2.1.2.1.1,(zp false [18,29,33] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,bk45.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 17 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1031,(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),Z1031,Z1031⟩,⟨Z1852,(zp false [17,53] [40] 1 0 (by decide)),Z1852,Z1852⟩,⟨Z2667,(zp false [39,51,57] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(zb 51 2 (by decide)),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R u24 Z1219 24),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2052,(zp false [3,20,39] [] 0 0 (by decide)),Z2052,Z2052⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z495,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z495,Z495⟩,⟨(R Z1409 u92 92),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨(R Z1593 u29 29),(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zu 62 0 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 25 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u24 (R u22 Z1108 22) 24),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z1885,(zp false [20,53] [40] 1 0 (by decide)),Z1885,Z1885⟩,bk113.2.2.1.2.1⟩,⟨⟨Z331,(zb 59 1 (by decide)),Z331,Z331⟩,⟨Z1307,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2081,(zp false [3,29,63] [] 0 0 (by decide)),Z2081,Z2081⟩,(R u24 (zu 55 0 [54,51,23] (by decide)) 24)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1426,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1426,Z1426⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R Z931 u86 86),(zp true [41,62] [32] 0 1 (by decide)),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u24 Z1630 24),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨bk49.1.2.2.1.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zu 63 0 [62,61,55] (by decide))⟩⟩,⟨⟨⟨Z173,(zb 35 3 (by decide)),Z173,Z173⟩,⟨Z1167,(zp true [11,22,55] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R Z1965 u6 6),(zp false [29,57] [40] 1 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u22 (zu 53 0 [61,37,21] (by decide)) 22)⟩,⟨⟨Z350,(zb 62 4 (by decide)),Z350,Z350⟩,⟨Z1324,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [6,27,63] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨(R Z615 u92 92),(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1501 93),(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk109.2.1.1.1.2,(zp false [17,39,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨Z979,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨Z1742,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z1742,Z1742⟩,⟨bk113.2.1.1.1.1,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(R u48 (zu 63 0 [55,47,31] (by decide)) 48)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 6 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u24 Z1001 24),(zp true [7,22,38] [] 0 0 (by decide)),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨bk107.1.1.2.2.1.2,(zp false [6,20] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2650,(zp false [29,51,63] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u24 Z1206 24),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2021 u47 47),(zp false [3,17,29] [] 0 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [11,37] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1362,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1362,Z1362⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 57 0 [56,61,41] (by decide))⟩,⟨⟨Z776,(zp true [26,62] [32] 0 1 (by decide)),Z776,Z776⟩,⟨(R u22 Z1539 22),(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [18,29,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [7,55,59] [] 0 0 (by decide)),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1858,(zp false [18,20] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2672,(zp false [39,54,63] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨Z300,(zb 53 1 (by decide)),Z300,Z300⟩,⟨(R Z1276 u29 29),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u48 Z2057 48),(zp false [3,24,39] [] 0 0 (by decide)),(R u48 Z2057 48),(R u48 Z2057 48)⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z505,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),Z505,Z505⟩,⟨Z1414,(zp true [14,19,26] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨(R u107 Z2241 107),(zp false [17,20,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u93 Z1610 93),(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.1.2.2.1,(zp false [20,33,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u47 47)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 27 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u24 Z1150 24),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1889,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z1889,Z1889⟩,bk113.2.2.2.1.1⟩,⟨⟨Z335,(m.conC 0 (by decide)),Z335,Z335⟩,⟨Z1311,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨Z2088,(zp false [3,39,51] [] 0 0 (by decide)),Z2088,Z2088⟩,(R u24 (zu 55 0 [53,51,23] (by decide)) 24)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1430,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1430,Z1430⟩,⟨bk45.1.2.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z936,(zp true [55,62] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u24 Z1636 24),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨bk49.1.2.2.1.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(R u48 (zu 63 0 [62,59,47] (by decide)) 48)⟩⟩,⟨⟨⟨Z177,(zb 37 3 (by decide)),Z177,Z177⟩,⟨Z1188,(zp true [11,25,41] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1975,(zp false [29,63] [46] 0 1 (by decide)),Z1975,Z1975⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u126 126)⟩,⟨⟨(R u16 Z358 16),(zp true [7,14] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1333,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Z1333,Z1333⟩,⟨Z2177,(zp false [6,29,53] [] 0 0 (by decide)),Z2177,Z2177⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [19,62] [32] 0 1 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u93 Z1507 93),(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.1.2.1.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨Z984,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z984,Z984⟩,⟨Z1756,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z1756,Z1756⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,30,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(zb 0 3 (by decide)),bk1.1.1.1.1.1,bk1.1.1.1.1.1⟩,⟨(R u24 Z990 24),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1774,(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk113.2.1.2.1.1,(zp false [29,33,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z182,(zb 39 4 (by decide)),Z182,Z182⟩,⟨Z1193,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1193,Z1193⟩,⟨(R u70 Z1984 70),(zp false [53,57] [46] 0 1 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u86 86) u126 126)⟩,⟨⟨(R u24 Z372 24),(zp true [7,37] [32] 0 1 (by decide)),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1342,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u96 96) u126 126),Z1342,Z1342⟩,⟨Z2200,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2200,Z2200⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [22,37] [32] 0 1 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1515 93),(zp true [19,55,59] [] 0 0 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u48 bk45.2.2.1.1.1 48),(zp false [18,24,29] [] 0 0 (by decide)),(R u48 bk45.2.2.1.1.1 48),(R u48 bk45.2.2.1.1.1 48)⟩,(zu 59 1 [63,51,43] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 9 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1006 24),(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1833,(zp false [17,20] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨Z2659,(zp false [29,57,63] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 47 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u24 Z1211 24),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2044,(zp false [3,17,63] [] 0 0 (by decide)),Z2044,Z2044⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨Z475,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z475,Z475⟩,⟨Z1378,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1378,Z1378⟩,⟨bk107.2.1.1.1.1,(zp false [9,29,63] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1580,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1580,Z1580⟩,⟨(R u48 (R Z2456 u47 47) 48),(zp false [18,53,54] [] 0 0 (by decide)),(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,(zu 61 0 [57,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 23 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1091 u86 86),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1875,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z1875,Z1875⟩,⟨Z2677,(zp false [54,57,63] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨Z321,(zb 55 3 (by decide)),Z321,Z321⟩,⟨Z1284,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨(R u48 Z2066 48),(zp false [3,29,30] [] 0 0 (by decide)),(R u48 Z2066 48),(R u48 Z2066 48)⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1419,(zp true [14,25,55] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u48 bk43.2.1.2.2.2.2 48),(zp false [17,24,57] [] 0 0 (by decide)),(R u48 bk43.2.1.2.2.2.2 48),(R u48 bk43.2.1.2.2.2.2 48)⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [35,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1616,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1616,Z1616⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,39,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨Z160,(m.conC 5 (by decide)),Z160,Z160⟩,⟨(R u24 Z1155 24),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨bk109.1.1.2.2.1,(zp false [29,33] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z343,(zb 61 2 (by decide)),Z343,Z343⟩,⟨Z1316,(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨(R Z2099 u112 112),(zp false [3,53,63] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R u24 (zu 55 0 [63,39,23] (by decide)) 24)⟩,⟨⟨(R u16 Z577 16),(R (zp true [14,31] [32] 0 0 (by decide)) u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1435,(zp true [19,22,62] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨bk109.1.2.2.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z960,(zp true [7,11,14] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u24 Z1643 24),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨bk113.1.2.2.1.1,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(R u48 (zu 63 0 [61,59,47] (by decide)) 48)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u24 Z994 24),(zp true [7,19,35] [] 0 0 (by decide)),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1779,(zp false [3,17] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.1.1.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z187,(zb 41 3 (by decide)),Z187,Z187⟩,⟨(R Z1197 u88 88),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u70 Z1989 70),(zp false [3,6,29] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z386,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z386,Z386⟩,⟨Z1352,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1352,Z1352⟩,⟨Z2204,(zp false [9,18,29] [] 0 0 (by decide)),Z2204,Z2204⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u16 Z730 16),(zp true [22,62] [32] 0 1 (by decide)),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1519,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1519,Z1519⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 17 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1018,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z1018,Z1018⟩,⟨Z1847,(zp false [17,29] [46] 0 1 (by decide)),Z1847,Z1847⟩,⟨Z2663,(zp false [33,57,63] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨(R u70 Z286 70),(zb 48 5 (by decide)),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u24 (R u22 Z1215 22) 24),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨Z2049,(zp false [3,18,63] [] 0 0 (by decide)),Z2049,Z2049⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨Z485,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z485,Z485⟩,⟨Z1404,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨bk107.1.2.2.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zl 57 0 [59,61,49,41,25] (by decide))⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1590,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1590,Z1590⟩,⟨(R u49 Z2505 49),(zp false [20,29,33] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 24 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1100 22),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1882,(zp false [20,33] [40] 1 0 (by decide)),Z1882,Z1882⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z328,(zb 57 3 (by decide)),Z328,Z328⟩,⟨(R u93 Z1292 93),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2076,(zp false [3,29,53] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1423,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1423,Z1423⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z923,(zp true [37,62] [32] 0 1 (by decide)),Z923,Z923⟩,⟨Z1626,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1626,Z1626⟩,⟨(R u113 Z2521 113),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z166,(zb 33 4 (by decide)),Z166,Z166⟩,⟨Z1160,(zp true [11,19,35] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1943,(zp false [29,53] [40] 0 0 (by decide)),Z1943,Z1943⟩,(R u22 (zu 53 0 [55,61,21] (by decide)) 22)⟩,⟨⟨Z347,(zb 62 1 (by decide)),Z347,Z347⟩,⟨Z1321,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,18,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1494 93),(zp true [19,26,59] [] 0 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.1.2.2.1.2,(zp false [17,33,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨Z970,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(R u48 (zu 63 0 [61,47,31] (by decide)) 48)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 3 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z998,(zp true [7,19,62] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1784,(zp false [3,29] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨Z2646,(zp false [29,51,53] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z191,(zb 42 2 (by decide)),Z191,Z191⟩,⟨(R u24 (R u22 Z1203 22) 24),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨(R Z2017 u47 47),(zp false [3,17,18] [] 0 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1359 u92 92),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z773 u80 80),(zp true [26,37] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u22 Z1536 22),(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk45.2.2.1.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,bk109.2.2.2.2.2.2⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 17 5 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1853,(zp false [17,53] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨Z2668,(zp false [39,53,54] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨(R (R (R u70 Z297 70) u78 78) u86 86),(zb 51 3 (by decide)),(R (R (R u70 Z297 70) u78 78) u86 86),(R (R (R u70 Z297 70) u78 78) u86 86)⟩,⟨(R u24 Z1221 24),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2053,(zp false [3,20,51] [] 0 0 (by decide)),Z2053,Z2053⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z499,(R (R (zp true [13,31] [16] 0 0 (by decide)) u78 78) u96 96),Z499,Z499⟩,⟨(R Z1410 u92 92),(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R Z1594 u29 29),(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,29,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u47 47)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 26 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u24 (R u22 Z1110 22) 24),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z1886,(zp false [20,54] [40] 1 0 (by decide)),Z1886,Z1886⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z332,(zb 59 2 (by decide)),Z332,Z332⟩,⟨Z1308,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1308,Z1308⟩,⟨Z2082,(zp false [3,30,39] [] 0 0 (by decide)),Z2082,Z2082⟩,(R u24 (zu 55 0 [54,63,23] (by decide)) 24)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [13,61] [16] 1 0 (by decide)) u78 78) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1427,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1427,Z1427⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,29,30] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R Z932 u86 86),(zp true [55,59] [32] 0 1 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u16 Z1631 16),(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.2.1.2.2.1,(zp false [24,29,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(R u48 (zu 63 0 [62,61,47] (by decide)) 48)⟩⟩,⟨⟨⟨Z174,(zb 37 0 (by decide)),Z174,Z174⟩,⟨Z1185,(zp true [11,25,26] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R Z1967 u6 6),(zp false [29,57] [46] 0 1 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(zl 53 0 [52,55,49,61,37] (by decide))⟩,⟨⟨Z351,(zp true [7,11] [32] 0 1 (by decide)),Z351,Z351⟩,⟨Z1325,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨Z2155,(zp false [6,29,33] [] 0 0 (by decide)),Z2155,Z2155⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1503 93),(R (zp true [19,31,55] [] 0 0 (by decide)) u96 96),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨Z980,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z980,Z980⟩,⟨Z1744,(zp true [35,37,38] [] 0 0 (by decide)),Z1744,Z1744⟩,⟨bk113.1.2.2.2.2.2,(zp false [29,30,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zu 63 1 [62,59,55] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 6 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u24 Z1002 24),(zp true [7,22,55] [] 0 0 (by decide)),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨bk107.1.1.2.2.1.1,(zp false [6,29] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2651,(zp false [29,53,54] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 47 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u24 Z1207 24),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2025,(zp false [3,17,33] [] 0 0 (by decide)),Z2025,Z2025⟩,(zl 54 0 [55,52,62,38,22] (by decide))⟩,⟨⟨Z455,(zp true [11,55] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1365,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨(R (R u43 Z2225 43) u47 47),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(zu 57 0 [56,61,25] (by decide))⟩,⟨⟨(R u16 Z778 16),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [18,29,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 18 3 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1862,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1862,Z1862⟩,⟨Z2673,(zp false [51,53,54] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z302,(zb 54 0 (by decide)),Z302,Z302⟩,⟨Z1278,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨(R u48 Z2058 48),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u48 Z2058 48),(R u48 Z2058 48)⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1415,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1415,Z1415⟩,⟨(R u48 bk43.2.1.2.1.2.2 48),(zp false [17,20,63] [] 0 0 (by decide)),(R u48 bk43.2.1.2.1.2.2 48),(R u48 bk43.2.1.2.1.2.2 48)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u93 Z1611 93),(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,33,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 27 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u24 Z1151 24),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1890,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z1890,Z1890⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z336,(m.conC 1 (by decide)),Z336,Z336⟩,⟨Z1312,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),Z1312,Z1312⟩,⟨Z2091,(zp false [3,39,53] [] 0 0 (by decide)),Z2091,Z2091⟩,(R u24 (zu 55 0 [53,63,23] (by decide)) 24)⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,22] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1431,(zp true [19,22,38] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.2.1.1.1.1,(zp false [17,29,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z941,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),Z941,Z941⟩,⟨(R u16 Z1637 16),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.2.1.2.1,(zp false [24,29,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zu 63 0 [62,59,31] (by decide))⟩⟩,⟨⟨⟨Z178,(zb 38 0 (by decide)),Z178,Z178⟩,⟨Z1189,(zp true [11,25,59] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R u70 Z1976 70),(zp false [30,33] [40] 1 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u86 86) u126 126)⟩,⟨⟨(R u24 Z359 24),(zp true [7,19] [16] 1 0 (by decide)),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1338,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1338,Z1338⟩,⟨Z2178,(zp false [6,29,54] [] 0 0 (by decide)),Z2178,Z2178⟩,(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [22,26] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1509 93),(zp true [19,35,55] [] 0 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk109.1.2.1.1.2,(zp false [17,53,63] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨Z985,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨Z1768,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1768,Z1768⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,30,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u96 96) u112 112) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
