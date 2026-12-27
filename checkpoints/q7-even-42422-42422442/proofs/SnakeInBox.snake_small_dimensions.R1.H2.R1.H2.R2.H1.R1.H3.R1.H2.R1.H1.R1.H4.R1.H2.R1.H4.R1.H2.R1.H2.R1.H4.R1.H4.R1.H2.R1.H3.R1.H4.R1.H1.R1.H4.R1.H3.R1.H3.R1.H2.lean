import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s22910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952334995508) (lf 57349) (lf 57349)) (node (lf 7315365925) (lf 9371954895824997842998) (lf 7315365925) (lf 7315365925)) (node (lf 1080987069898653896) (lf 7674692289463813898254) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8255348851) (lf 9002893910262034235440) (lf 8255348851) (lf 8255348851))) (node (node (lf 900812294652502148) (lf 1080947480969199640) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339772698647) (lf 950356289404665892) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 9445795896623801139220) (lf 1810587) (lf 1810587)) (node (lf 141304358985967) (lf 9445669817824467091516) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12282159239) (lf 8265042151815214858270) (lf 12282159239) (lf 12282159239)) (node (lf 11732412989545260630046) (lf 950367286131720252) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7315693605) (lf 8560172045895129923620) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 1368103) (lf 1008916274136809518) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 7674647250169005228040) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131957302051020) (lf 846770192461004842) (lf 131957302051020) (lf 131957302051020)) (lf 878294296514854936))) (node (node (node (lf 1335443) (lf 1008908582051905594) (lf 1335443) (lf 1335443)) (node (lf 34637770711055) (lf 8265060189303468556360) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117540287063797563540) (lf 738671706507608084) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800691) (lf 1071954575231483954) (lf 8523800691) (lf 8523800691))) (node (node (lf 5301854223) (lf 837753101896597528) (lf 5301854223) (lf 5301854223)) (node (lf 31339638497305) (lf 1153037514090479652) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369941) (lf 7010528450110397169700) (lf 8389369941) (lf 8389369941)) (node (lf 17249067249) (lf 9445795929609149972560) (lf 17249067249) (lf 17249067249))) (node (node (lf 1302683) (lf 9372026940224896368670) (lf 1302683) (lf 1302683)) (node (lf 12752224432) (lf 1062972121565462608) (lf 12752224432) (lf 12752224432)) (node (lf 7449927719) (lf 6936741474914936373286) (lf 7449927719) (lf 7449927719)) (lf 3391829)) (node (node (lf 22542605918217) (lf 131949717749806) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906480325) (lf 8707718961494147710984) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735759) (lf 7231979454286396899370) (lf 140203907735759) (lf 140203907735759)) (lf 1144021517937393688))) (node (node (node (lf 11074183301) (lf 1080987066810892384) (lf 11074183301) (lf 11074183301)) (node (lf 92487031319406406334308386) (lf 1008918475039309900) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1827015) (lf 9002776801278559600660) (lf 1827015) (lf 1827015)) (node (lf 1153056760913527000) (lf 882808885621522488) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 5436219407) (lf 1143997876692549656) (lf 5436219407) (lf 5436219407)) (node (lf 105016045559987) (lf 1004417077522071594) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843297) (lf 9002803831672416895012) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 120958896783508) (lf 837761897989619752) (lf 120958896783508) (lf 120958896783508)) (node (lf 117111478853765) (lf 7674512142180183867400) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175145191) (lf 846767993437749286) (lf 16175145191) (lf 16175145191)) (lf 3211625)) (node (node (lf 57728185999369) (lf 1008916274136809524) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297862) (lf 6125057700878335901710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084202577) (lf 9003056036550084984874) (lf 70926084202577) (lf 70926084202577)) (lf 92369915854888))) (node (node (node (lf 13356032135) (lf 756688303369289752) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412501) (lf 1044957718224109576) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368537) (lf 9445534687845413175316) (lf 14564368537) (lf 14564368537)) (node (lf 70926889558077) (lf 1153051255569743928) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10182981059645284720644) (lf 900806791724957726) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4094124085) (lf 1062965522348212272) (lf 4094124085) (lf 4094124085)) (node (lf 1990887) (lf 1071946878650089508) (lf 1990887) (lf 1990887)) (lf 3457321)) (node (node (lf 303139) (lf 123151745187886) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 9445480638052814864392) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 8781695105466144456742) (lf 15906726059) (lf 15906726059)) (lf 3219847)) (node (node (lf 1400875) (lf 131949717749812) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 7010528438015769264142) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074417) (lf 936845484885475376) (lf 132507192074417) (lf 132507192074417)) (lf 123158389325870)))) (node (node (node (node (lf 1106053) (lf 139648916504628) (lf 1106053) (lf 1106053)) (node (lf 26941189349391) (lf 7822338323837052616762) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728707) (lf 9445579720543152078862) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 8707908134668730171440) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400971) (lf 837753097467363352) (lf 1400971) (lf 1400971)) (node (lf 93696104730989123407855654) (lf 122606552809508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728715) (lf 747687701855387684) (lf 1728715) (lf 1728715)) (node (lf 140204578824383) (lf 8781713131959281877052) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3825410069) (lf 8855355976573503766558) (lf 3825410069) (lf 3825410069)) (node (lf 17114325179) (lf 1044957721713770556) (lf 17114325179) (lf 17114325179)) (node (lf 15906709733) (lf 9002947946860493013028) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 954876376337989678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772278987) (lf 1062924286098341896) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574799) (lf 1044928579018096682) (lf 69826572574799) (lf 69826572574799)) (lf 819744752580083736))) (node (node (node (lf 2483101701) (lf 107214866972730) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122137102) (lf 8265069196502723313736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 974937) (lf 7674584206371291693076) (lf 974937) (lf 974937)) (node (lf 2023655) (lf 7674692309255023198258) (lf 2023655) (lf 2023655))) (node (node (lf 113810124955783) (lf 8855337958876459368472) (lf 113810124955783) (lf 113810124955783)) (node (lf 1405154423445192728) (lf 122606687027238) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1843421) (lf 8781415881189735350308) (lf 1843421) (lf 1843421)) (lf 17249067233)) (node (node (lf 10671579283) (lf 900812289283047464) (lf 10671579283) (lf 10671579283)) (node (lf 17181425840) (lf 1153051261945249900) (lf 17181425840) (lf 17181425840)) (node (lf 15638257831) (lf 8707628905994274553894) (lf 15638257831) (lf 15638257831)) (lf 3424599)) (node (node (lf 31338833174537) (lf 900819985864507444) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028331806735) (lf 8781532959386884407304) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796814) (lf 8781505956480817807402) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 819744752982736926))) (node (node (node (lf 1543577607) (lf 1144037463741677664) (lf 1543577607) (lf 1543577607)) (node (lf 1089971177395601554) (lf 8855446078252865290324) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1630359) (lf 7231916391796985692180) (lf 1630359) (lf 1630359)) (node (lf 140753999036632) (lf 1071960072789655608) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 663601) (lf 9371702681051725103134) (lf 663601) (lf 663601)) (node (lf 105015911276715) (lf 1071972721200316458) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214564942040) (lf 7010564478907416199204) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293461)) (node (node (lf 86441664369572064459407374) (lf 8265042157312772997160) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412634141899923931268) (lf 738665109437841416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 1062940778772758566) (lf 15638241481) (lf 15638241481)) (lf 3162479)) (node (node (lf 97318121824393) (lf 1008918473160097844) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092016033906830) (lf 7010501416418004992014) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 9445795908718429044778) (lf 62129722695729) (lf 62129722695729)) (lf 1008898686447255592))) (node (node (node (lf 4899282953) (lf 7600815246673852039192) (lf 4899282953) (lf 4899282953)) (node (lf 31339638464533) (lf 1004406080526581774) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564270233) (lf 1062930883168108564) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672121417788) (lf 8560145037491505184828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14295408773) (lf 1080950779504132126) (lf 14295408773) (lf 14295408773)) (node (lf 1548475) (lf 1153044111965552688) (lf 1548475) (lf 1548475)) (node (lf 1925315) (lf 7231970443788607258660) (lf 1925315) (lf 1925315)) (lf 3457327)) (node (node (lf 1351843) (lf 954863182198259758) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 7231889363602151653384) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846250155) (lf 7010555475006696325162) (lf 16846250155) (lf 16846250155)) (lf 3441021)) (node (node (lf 128654337392778) (lf 8855274924974350483510) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510223433) (lf 8781415869095107444750) (lf 6510223433) (lf 6510223433)) (node (lf 141303419347177) (lf 1153018270220484656) (lf 141303419347177) (lf 141303419347177)) (lf 139648916504622)))) (node (node (node (node (lf 1597573) (lf 1008906383028650038) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 954865383906115642) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135043605) (lf 8560226076996030562318) (lf 64327135043605) (lf 64327135043605)) (node (lf 64329148440629) (lf 9003074054247129382960) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 11476885643) (lf 1008889885857579032) (lf 11476885643) (lf 11476885643)) (node (lf 855784546461073558) (lf 950373881590972452) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 8560036937906308562980) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 8707746012778725933118) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 84122707067016) (lf 927828392979054622) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015911309471) (lf 1071979319478042684) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443613413) (lf 8781713118765142343716) (lf 16443613413) (lf 16443613413)) (lf 3260741)) (node (node (lf 819747502366670982) (lf 1144027563506122798) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12249124497688531386436) (lf 7231970428395444469768) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826438094895) (lf 1153014971685601322) (lf 69826438094895) (lf 69826438094895)) (lf 927848735823216664))) (node (node (node (lf 4630814725) (lf 1080976073842098252) (lf 4630814725) (lf 4630814725)) (node (lf 7583703087) (lf 1080973870054113352) (lf 7583703087) (lf 7583703087)) (node (lf 1777875) (lf 6494019607249497178132) (lf 1777875) (lf 1777875)) (node (lf 17114783975) (lf 9445579740334361378866) (lf 17114783975) (lf 17114783975))) (node (node (lf 113260302033034) (lf 8855364980474223640600) (lf 113260302033034) (lf 113260302033034)) (node (lf 34638710399019) (lf 1004399485335765034) (lf 34638710399019) (lf 34638710399019)) (node (lf 794719) (lf 792723698129174564) (lf 794719) (lf 794719)) (lf 17248952545)) (node (node (lf 12550627467) (lf 92367298609192) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 639585917635510280) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 6936768496512700645414) (lf 15503777959) (lf 15503777959)) (lf 3408225)) (node (node (lf 26940786647049) (lf 1080963973643681844) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929432590) (lf 9002947931467330224136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 9002893906963499352106) (lf 1974385) (lf 1974385)) (lf 954870333990141982))) (node (node (node (lf 9597689991) (lf 711652307095502872) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579237) (lf 1004392885984198664) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288981) (lf 9002803822876323872788) (lf 6510288981) (lf 6510288981)) (node (lf 8523833459) (lf 1071961172301299768) (lf 8523833459) (lf 8523833459))) (node (node (lf 12013707411) (lf 918821190502826014) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 1153037514493132842) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 9002812838871671652388) (lf 942183) (lf 942183)) (lf 3195173)) (node (node (lf 999903581552459926) (lf 9371873823335123632168) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13893181639) (lf 9445471630853560107016) (lf 13893181639) (lf 13893181639)) (node (lf 15638012073) (lf 7674692302657953431590) (lf 15638012073) (lf 15638012073)) (lf 3482023)) (node (node (lf 128104984289445) (lf 1008919572671742004) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843434569) (lf 6272640660667535507470) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 7010564485504485965872) (lf 62129454063665) (lf 62129454063665)) (lf 1144006675268616232))) (node (node (node (lf 110511187370119) (lf 9371702677753190219800) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325524299813) (lf 950352989795991572) (lf 64325524299813) (lf 64325524299813)) (node (lf 761883) (lf 7231970434992514236436) (lf 761883) (lf 761883)) (node (lf 70927023726655) (lf 9445588753031174275132) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 10268893331) (lf 8264961087021922041886) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705591) (lf 1098994319501459506) (lf 69823216705591) (lf 69823216705591)) (node (lf 1597603) (lf 8781496945983028166692) (lf 1597603) (lf 1597603)) (lf 3424567)) (node (node (lf 1351717) (lf 1144014369366392878) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 8781415865796572561416) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 8781442906086034505770) (lf 68727060930637) (lf 68727060930637)) (lf 3383707)) (node (node (lf 4094042155) (lf 7822338321638029361206) (lf 4094042155) (lf 4094042155)) (node (lf 132505178595533) (lf 8707655914397899292686) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057660081) (lf 8707709976285125509168) (lf 132507057660081) (lf 132507057660081)) (lf 109962102112308)))) (node (node (node (node (lf 1597575) (lf 100066497888310) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 1080966173472718906) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771141) (lf 9445795893325266255886) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 846774590507515954) (lf 16443662549) (lf 16443662549))) (node (node (lf 13691338884) (lf 6863008534118911098904) (lf 13691338884) (lf 13691338884)) (node (lf 1107989974220062870) (lf 1062972118612672548) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 6494019616045590200356) (lf 6510321749) (lf 6510321749)) (node (lf 70927023841393) (lf 8781713133058793504830) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 118757524684936) (lf 8855446048566051340318) (lf 118757524684936) (lf 118757524684936)) (node (lf 12819341489) (lf 1153044112770859068) (lf 12819341489) (lf 12819341489)) (node (lf 16443547813) (lf 9445831934216913190948) (lf 16443547813) (lf 16443547813)) (lf 3359055)) (node (node (lf 1035927981061849222) (lf 1144030862041055278) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027432133) (lf 8781496930589865377800) (lf 14027432133) (lf 14027432133)) (node (lf 140203907735787) (lf 8560136020396645777450) (lf 140203907735787) (lf 140203907735787)) (lf 1080953530968047640))) (node (node (node (lf 13221568645) (lf 113262784905294) (lf 13221568645) (lf 13221568645)) (node (lf 16174686377) (lf 8265096220299510841420) (lf 16174686377) (lf 16174686377)) (node (lf 1777815) (lf 7231889370199221420052) (lf 1777815) (lf 1777815)) (node (lf 17249001705) (lf 8781587025672157134898) (lf 17249001705) (lf 17249001705))) (node (node (lf 3288457225) (lf 1008889887736987672) (lf 3288457225) (lf 3288457225)) (node (lf 94902964506261946789871642) (lf 1004406082405629994) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 7674638258362913259556) (lf 1843423) (lf 1843423)) (lf 3285391)) (node (node (lf 1548437) (lf 92367298658344) (lf 1548437) (lf 1548437)) (node (lf 97926681079912863791333380) (lf 8707502788712033533960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 9445525690541763067942) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162467)) (node (node (lf 57727112224777) (lf 102262903357492) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 9445777875628221857800) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946225) (lf 8781587021274110623786) (lf 62129856946225) (lf 62129856946225)) (lf 1080971123556745246))) (node (node (node (lf 10134610055) (lf 8264852997332330070040) (lf 10134610055) (lf 10134610055)) (node (lf 33538661834773) (lf 1004406080123928584) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510288921) (lf 7010564470111323176980) (lf 6510288921) (lf 6510288921)) (node (lf 17114816699) (lf 1098992666072973368) (lf 17114816699) (lf 17114816699))) (node (node (lf 1220629) (lf 86869740470302) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 1004406082808283184) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 882795691481956388) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 253977) (lf 100059182432302) (lf 253977) (lf 253977)) (node (lf 1646665) (lf 7010510420318724866056) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 9445579733737291612198) (lf 7449960491) (lf 7449960491)) (lf 3195253)) (node (node (lf 1044931881915957412) (lf 116556554731572) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7583965263) (lf 8781397854696597929998) (lf 7583965263) (lf 7583965263)) (node (lf 141303419363565) (lf 9445534703238575964208) (lf 141303419363565) (lf 141303419363565)) (lf 113262784528430))) (node (node (node (lf 756688309476966532) (lf 900803493190025240) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1499191) (lf 1099000914557960212) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 9445579723841686962196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186634616894) (lf 9445615774628938547260) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671546515) (lf 8264979101420431556638) (lf 10671546515) (lf 10671546515)) (node (lf 34638307647519) (lf 129757338239032) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852597349) (lf 8707718976887310499876) (lf 7852597349) (lf 7852597349)) (lf 3211577)) (node (node (lf 125355601207458) (lf 102262903357486) (lf 125355601207458) (lf 125355601207458)) (node (lf 7969930299079227113608) (lf 7674638242969750470664) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057873101) (lf 6936777505910978658346) (lf 132507057873101) (lf 132507057873101)) (lf 3506559)) (node (node (lf 7315365931) (lf 8855364996966898057270) (lf 7315365931) (lf 7315365931)) (node (lf 132506252353741) (lf 1062927584633225230) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818464107210014928) (lf 8707718983484380266544) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 116559171977268))))) (node (node (node (node (node (lf 90117) (lf 131954482479156) (lf 90117) (lf 90117)) (node (lf 1351139265865973796) (lf 1080963974449463350) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 696403) (lf 8560136005003482988558) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 8707800048277673082928) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885804043) (lf 83571205586968) (lf 2885804043) (lf 2885804043)) (node (lf 65424767508519) (lf 1004399484933111844) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827019) (lf 9445831925420820168724) (lf 1827019) (lf 1827019)) (node (lf 141304358985919) (lf 8707908141265799938108) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 6715326495144419672198) (lf 8855337962174994251806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11732696719070832541742) (lf 1004410481660166204) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 7852564549) (lf 9002893903664964468772) (lf 7852564549) (lf 7852564549)) (lf 3440955)) (node (node (lf 30239724216359) (lf 1080973869248479278) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302231115) (lf 9445534681248343408648) (lf 5302231115) (lf 5302231115)) (node (lf 130307833233612) (lf 855777391849963562) (lf 130307833233612) (lf 130307833233612)) (lf 89620398587928))) (node (node (node (lf 1597587) (lf 1008913531397734458) (lf 1597587) (lf 1597587)) (node (lf 61027123585063) (lf 8855355999663247949896) (lf 61027123585063) (lf 61027123585063)) (node (lf 9003002018649834406036) (lf 6936714443421567451156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800631) (lf 1098976173398360114) (lf 8523800631) (lf 8523800631))) (node (node (lf 5301985295) (lf 9371783742546483036184) (lf 5301985295) (lf 5301985295)) (node (lf 11511025036863824265240) (lf 1153044111160246308) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389369933) (lf 7674611236765148987428) (lf 8389369933) (lf 8389369933)) (node (lf 17249067233) (lf 9003074085033454960744) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269907) (lf 1144001175227432990) (lf 1269907) (lf 1269907)) (node (lf 140750240579760) (lf 1071979320820219984) (lf 140750240579760) (lf 140750240579760)) (node (lf 16040927463) (lf 7010528451209908797478) (lf 16040927463) (lf 16040927463)) (lf 3424597)) (node (node (lf 57727112241189) (lf 1144046255204073518) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906611405) (lf 9445588724443871952904) (lf 15906611405) (lf 15906611405)) (node (lf 140203773452495) (lf 7674701312056231444522) (lf 140203773452495) (lf 140203773452495)) (lf 756694358199435294))) (node (node (node (lf 13221798021) (lf 1080987068958376032) (lf 13221798021) (lf 13221798021)) (node (lf 92487031301390908245950482) (lf 8855446074954330406990) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023647) (lf 9445498659048394145812) (lf 2023647) (lf 2023647)) (node (lf 140753999134952) (lf 936852081955274808) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 401417) (lf 756691601904173086) (lf 401417) (lf 401417)) (node (lf 105016045559963) (lf 1044951123436044330) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838161) (lf 9445525689442251440164) (lf 8657838161) (lf 8657838161)) (lf 3326217)) (node (node (lf 1302559) (lf 9371783751342576058408) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 8707529810309797806088) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257865) (lf 855775192826708006) (lf 15638257865) (lf 15638257865)) (lf 3260777)) (node (node (lf 89462576903014139050622984) (lf 109959484866612) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8191291231262545068174) (lf 6272631653468280750094) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856716849) (lf 9445777894319919530026) (lf 62129856716849) (lf 62129856716849)) (lf 92369915904040))) (node (node (node (lf 1122313) (lf 756688303771942936) (lf 1122313) (lf 1122313)) (node (lf 33538930286629) (lf 1062924286098563080) (lf 33538930286629) (lf 33538930286629)) (node (lf 1843417) (lf 846758097833099284) (lf 1843417) (lf 1843417)) (node (lf 114852675792889672658419804) (lf 1153055653616320568) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268876947) (lf 918821190502875166) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860085) (lf 1062972119417978928) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892547) (lf 1098968476816965668) (lf 1892547) (lf 1892547)) (lf 3195179)) (node (node (lf 319523) (lf 8321925166) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 765686707202113544) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 6567833617236861780010) (lf 16846282987) (lf 16846282987)) (lf 3375485)) (node (node (lf 3959808043) (lf 1144046255204073524) (lf 3959808043) (lf 3959808043)) (node (lf 6510223437) (lf 7674611224670521081870) (lf 6510223437) (lf 6510223437)) (node (lf 141303419363537) (lf 1044931877552980016) (lf 141303419363537) (lf 141303419363537)) (lf 131952334995502)))) (node (node (node (node (lf 1138821) (lf 139651063988276) (lf 1138821) (lf 1138821)) (node (lf 61026184060971) (lf 8265060181606887161914) (lf 61026184060971) (lf 61026184060971)) (node (lf 1990867) (lf 8781505941087655018510) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 9003056039848619868208) (lf 16577880243) (lf 16577880243))) (node (node (lf 1663115) (lf 900803493190074392) (lf 1663115) (lf 1663115)) (node (lf 93696104730989123407855638) (lf 950362886474530852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 6936723459416915230756) (lf 2056403) (lf 2056403)) (node (lf 140204310388927) (lf 9445795918614033694780) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31337759285257) (lf 918821193724297246) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292319) (lf 1062965523153518652) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 9445669804630327558180) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 1008919572671741998) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634004080183119200394) (lf 1071931485487300616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574767) (lf 1062942977796014122) (lf 69826572574767) (lf 69826572574767)) (lf 837759151089598488))) (node (node (node (lf 4630585349) (lf 1008916280780783688) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 8855365006862502707272) (lf 1450033) (lf 1450033)) (node (lf 974919) (lf 8707601874500905631764) (lf 974919) (lf 974919)) (node (lf 2023607) (lf 8707709977384637136946) (lf 2023607) (lf 2023607))) (node (node (lf 86871016292486) (lf 7822338305145354944536) (lf 86871016292486) (lf 86871016292486)) (node (lf 1405154423310975000) (lf 950362886608748582) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14832804045) (lf 9002776810074652622884) (lf 14832804045) (lf 14832804045)) (lf 17248952545)) (node (node (lf 10671579275) (lf 927833887449923624) (lf 10671579275) (lf 10671579275)) (node (lf 17181409456) (lf 6124958618387998687240) (lf 17181409456) (lf 17181409456)) (node (lf 16040911047) (lf 9002776811174164250662) (lf 16040911047) (lf 16040911047)) (lf 3473755)) (node (node (lf 57728185999399) (lf 927841584031383604) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465414) (lf 8560226073697495678984) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788374734) (lf 9445588743135569625130) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 878301993499017246))) (node (node (node (lf 2617319431) (lf 131954482577520) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376418857106) (lf 1080980467123880020) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023575) (lf 7674638249566820237332) (lf 2023575) (lf 2023575)) (node (lf 140753864818904) (lf 1098981670956531768) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1204243) (lf 86864908632094) (lf 1204243) (lf 1204243)) (node (lf 138001528610995) (lf 1071979318270083114) (lf 138001528610995) (lf 138001528610995)) (node (lf 1153045214564942032) (lf 7674647265562168016932) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408159)) (node (node (lf 105014032031887) (lf 900812292772921384) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670170696942895236) (lf 6936714436824497684488) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241449) (lf 1153012772662345766) (lf 15638241449) (lf 15638241449)) (lf 3285391)) (node (node (lf 128104984289447) (lf 112158508154932) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 7674584203072756809742) (lf 1712209) (lf 1712209)) (node (lf 70926084186193) (lf 9445804915917683802154) (lf 70926084186193) (lf 70926084186193)) (lf 1008913530189774888))) (node (node (node (lf 40134926082057) (lf 7822176175558769311768) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325255864357) (lf 1004417075643023374) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777817) (lf 1098959680723943444) (lf 1777817) (lf 1777817)) (node (lf 114852565098911132447113276) (lf 8707718990081450033212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 954846693886673028) (lf 86869740519454) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 116010422566962) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 7674692301558441803812) (lf 1925283) (lf 1925283)) (lf 3162419)) (node (node (lf 1368227) (lf 1008906378532012078) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 7674611221371986198536) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 7674638261661448142890) (lf 15772246187) (lf 15772246187)) (lf 3473789)) (node (node (lf 1053944578863022218) (lf 837769594571014198) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583965257) (lf 6567833601843698991118) (lf 7583965257) (lf 7583965257)) (node (lf 132507057856721) (lf 7010609521500759752752) (lf 132507057856721) (lf 132507057856721)) (lf 139651063988270)))) (node (node (node (node (lf 1138823) (lf 1008913531129298998) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 8855446063959214129210) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632900) (lf 8707800029585975410702) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 9445795912016963928112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624500363) (lf 1080947480969248792) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220161190) (lf 1004417077119418404) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056347) (lf 8707610890496253411364) (lf 2056347) (lf 2056347)) (node (lf 9445881518900173848766) (lf 8707800055974254477374) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 972861642219094152) (lf 9371873817837565493278) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551866551) (lf 1153024867290472508) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906676933) (lf 9003074047650059616292) (lf 15906676933) (lf 15906676933)) (lf 3293509)) (node (node (lf 1035927981128999074) (lf 1008922871206674478) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12249124504285802504260) (lf 7674692286165279014920) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 110621361578709332567834702) (lf 7010609518202224869418) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 954870333587488792))) (node (node (node (lf 1122437) (lf 112163273277516) (lf 1122437) (lf 1122437)) (node (lf 3288719401) (lf 7822347340931912024140) (lf 3288719401) (lf 3288719401)) (node (lf 1827033) (lf 6567806583544469602324) (lf 1827033) (lf 1827033)) (node (lf 17114783927) (lf 8707718984583891894322) (lf 17114783927) (lf 17114783927))) (node (node (lf 113260302033030) (lf 8265096191712208519192) (lf 113260302033030) (lf 113260302033030)) (node (lf 33539064487979) (lf 950357389318963242) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 6936768495413189017636) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 1269909) (lf 1144006672784932904) (lf 1269909) (lf 1269909)) (node (lf 1663171) (lf 6936615357632695353352) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 7674638259462424887334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473761)) (node (node (lf 57727649128485) (lf 100063880069172) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967755) (lf 9445669789237164769288) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 9445615764733333897258) (lf 62129856946281) (lf 62129856946281)) (lf 1008895937332641822))) (node (node (node (lf 10134560903) (lf 711652307498156056) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579221) (lf 950352988990685192) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385289) (lf 9445525680646158417940) (lf 5973385289) (lf 5973385289)) (node (lf 8523833403) (lf 1153025966801928248) (lf 8523833403) (lf 8523833403))) (node (node (lf 12013723795) (lf 927828389891784734) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 950357389721616432) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 9445534696641506197540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260709)) (node (node (lf 999903581552459918) (lf 8855446054063609479208) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13490512007) (lf 6272640657369000624136) (lf 13490512007) (lf 13490512007)) (node (lf 8855486620552901755048) (lf 8560136018197622521894) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506545)) (node (node (lf 128104447385737) (lf 113258019799092) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465225) (lf 6936723447322287325198) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991998988336) (lf 7674647272159237783600) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 10939170862))) (node (node (node (lf 110512261111943) (lf 83566373748760) (lf 110512261111943) (lf 110512261111943)) (node (lf 64325524299797) (lf 1004399483859370004) (lf 64325524299797) (lf 64325524299797)) (node (lf 1007691) (lf 7674692292762348781588) (lf 1007691) (lf 1007691)) (node (lf 69827243663423) (lf 7674728343549600366652) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10671562903) (lf 8855256897381701435422) (lf 10671562903) (lf 10671562903)) (node (lf 34638576082975) (lf 116011093688376) (lf 34638576082975) (lf 34638576082975)) (node (lf 8929278100447367282850) (lf 9002857874867945439268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473719)) (node (node (lf 3557105701) (lf 954865381221548078) (lf 3557105701) (lf 3557105701)) (node (lf 128106595131529) (lf 9002776794681489833992) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389533805) (lf 9002803834970951778346) (lf 8389533805) (lf 8389533805)) (lf 3408255)) (node (node (lf 7315267627) (lf 8265060179407863906358) (lf 7315267627) (lf 7315267627)) (node (lf 132505178595529) (lf 6936777490517815869454) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314353) (lf 8781496952580097933360) (lf 141303419314353) (lf 141303419314353)) (lf 109964249595956)))) (node (node (node (node (lf 1204363) (lf 107214598537270) (lf 1204363) (lf 1204363)) (node (lf 34637770743823) (lf 9372026955618059157562) (lf 34637770743823) (lf 34637770743823)) (node (lf 134705007206549) (lf 6272631656766815633428) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 855781789896474674) (lf 16443547861) (lf 16443547861))) (node (node (lf 1171471) (lf 8855256894083166552088) (lf 1171471) (lf 1171471)) (node (lf 31339772813353) (lf 1071972720797663268) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321741) (lf 6567806592340562624548) (lf 6510321741) (lf 6510321741)) (node (lf 70927023841377) (lf 9445795919713545322558) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 118757524668552) (lf 1008893186271871006) (lf 118757524668552) (lf 118757524668552)) (node (lf 17248542909) (lf 1153037515835310142) (lf 17248542909) (lf 17248542909)) (node (lf 15369543845) (lf 6494019617145101828134) (lf 15369543845) (lf 15369543845)) (lf 3440975)) (node (node (lf 1384489) (lf 1080987063388209198) (lf 1384489) (lf 1384489)) (node (lf 14832771277) (lf 9002857859474782650376) (lf 14832771277) (lf 14832771277)) (node (lf 132507192090831) (lf 8707709972986590625834) (lf 132507192090831) (lf 132507192090831)) (lf 1080971123154092056))) (node (node (node (lf 1220741) (lf 1144027568137027662) (lf 1220741) (lf 1220741)) (node (lf 16107577512) (lf 954875279510765644) (lf 16107577512) (lf 16107577512)) (node (lf 1728711) (lf 7674611227969055965204) (lf 1728711) (lf 1728711)) (node (lf 17248985321) (lf 9003074055346641010738) (lf 17248985321) (lf 17248985321))) (node (node (lf 5435940873) (lf 9371954879332323426328) (lf 5435940873) (lf 5435940873)) (node (lf 94905178124558541550665770) (lf 950363986388828202) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827023) (lf 8560081973902582349860) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 1810581) (lf 6863008542915004121128) (lf 1810581) (lf 1810581)) (node (lf 97926681115941660810297348) (lf 8781289765007005958152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 801731996895559718) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195235)) (node (node (lf 31339370061833) (lf 1144016568389681204) (lf 31339370061833) (lf 31339370061833)) (node (lf 113813078204559) (lf 8781713103371979554824) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084202601) (lf 9002947950159027896362) (lf 70926084202601) (lf 70926084202601)) (lf 89620801880094))) (node (node (node (lf 11208351879) (lf 8855148807692109463576) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299827) (lf 936823494854443016) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101272277) (lf 7674647256766074994708) (lf 15101272277) (lf 15101272277)) (node (lf 16846315707) (lf 1062977062656868408) (lf 16846315707) (lf 16846315707))) (node (node (lf 46732801155093) (lf 1144001175226794014) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 950363986791481392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 936838887815708708) (lf 1876163) (lf 1876163)) (lf 3211559)) (node (node (lf 6509813785) (lf 102258474123310) (lf 6509813785) (lf 6509813785)) (node (lf 57729259987013) (lf 7674593206973476683784) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 9445588740936546369574) (lf 16040960235) (lf 16040960235)) (lf 3277173)) (node (node (lf 1044928033423917192) (lf 1080987063388209204) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750395977) (lf 6494019603950962294798) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107217) (lf 846773490995888176) (lf 132507192107217) (lf 132507192107217)) (lf 116559171977262))) (node (node (node (lf 900803497552822404) (lf 918817891967942680) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638441930803) (lf 1004393987374891044) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810643) (lf 9445615752638705991700) (lf 1810643) (lf 1810643)) (node (lf 115457138711704186097745982) (lf 8560226102284798001212) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12282159251) (lf 8855274911780210950174) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672815) (lf 134154579509304) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047258181) (lf 8781505953182282924068) (lf 7047258181) (lf 7047258181)) (lf 3277113)) (node (node (lf 1026913085091496068) (lf 1144016568389681198) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560226109437932765320) (lf 8707655911099364409352) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057823949) (lf 7010564482205951082538) (lf 132507057823949) (lf 132507057823949)) (lf 3539327)) (node (node (lf 4094042149) (lf 8855392018564662329398) (lf 4094042149) (lf 4094042149)) (node (lf 1008921229322191048) (lf 1071934784022183950) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9445818464107210014896) (lf 8781505959779352690736) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 116561319460916))))) (node (node (node (node (node (lf 155655) (lf 10939760692) (lf 155655) (lf 155655)) (node (lf 26941189349415) (lf 9372026953419035902006) (lf 26941189349415) (lf 26941189349415)) (node (lf 942163) (lf 8707709957593427836942) (lf 942163) (lf 942163)) (node (lf 111830139851395719213236274) (lf 9002947953457562779696) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1171595) (lf 1143997876691910680) (lf 1171595) (lf 1171595)) (node (lf 34638307680295) (lf 950357388916310052) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056415) (lf 6272640672762163413028) (lf 2056415) (lf 2056415)) (node (lf 141304358953199) (lf 8781695117560772362300) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1253401) (lf 7822338308443889827870) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 1004417078730031164) (lf 12819325111) (lf 12819325111)) (node (lf 7852564517) (lf 8707800041680603316260) (lf 7852564517) (lf 7852564517)) (lf 3506491)) (node (node (lf 88858040197222780681601030) (lf 927853678659469358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214411) (lf 846751500763332616) (lf 13893214411) (lf 13893214411)) (node (lf 131957302001868) (lf 882798990016839722) (lf 131957302001868) (lf 131957302001868)) (lf 107212584632344))) (node (node (node (lf 7158066364012550996100) (lf 1080966176089964602) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 918844283468480584) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002017000365523092) (lf 7010501419716539875348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023667) (lf 1153019369732112434) (lf 2023667) (lf 2023667))) (node (node (lf 43433863667727) (lf 7600959361861928157208) (lf 43433863667727) (lf 43433863667727)) (node (lf 1405154423445291048) (lf 950352991003951142) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101305045) (lf 8560054952304818077732) (lf 15101305045) (lf 15101305045)) (node (lf 2105599) (lf 9445831973799331790956) (lf 2105599) (lf 2105599))) (node (node (lf 1269899) (lf 819747494782418984) (lf 1269899) (lf 1269899)) (node (lf 17181425852) (lf 1099008066416705644) (lf 17181425852) (lf 17181425852)) (node (lf 16577798375) (lf 7231889380094826070054) (lf 16577798375) (lf 16577798375)) (lf 3490133)) (node (node (lf 31339370061863) (lf 139646433460270) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898132676) (lf 7674728314962298044424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9372026984762366017742) (lf 8560145027595900534826) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 89620801290270))) (node (node (node (lf 1105927) (lf 123156242071648) (lf 1105927) (lf 1105927)) (node (lf 837769598262853778) (lf 9371954909019137376334) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1826967) (lf 6567833605142233874452) (lf 1826967) (lf 1826967)) (node (lf 140753999134936) (lf 1044938474622779448) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 663561) (lf 756691602306826270) (lf 663561) (lf 663561)) (node (lf 138001528627387) (lf 1062965521945559082) (lf 138001528627387) (lf 138001528627387)) (node (lf 106390194929471084095537232) (lf 801730897383931940) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3195157)) (node (node (lf 4228112407) (lf 7527172394363048755240) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 6272631650169745866760) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257833) (lf 936839987327336486) (lf 15638257833) (lf 15638257833)) (lf 3309929)) (node (node (lf 97318121824421) (lf 1144024264971190324) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297806) (lf 6493992582353198022670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186217) (lf 8781713122063677227050) (lf 70926084186217) (lf 70926084186217)) (lf 819747502097350696))) (node (node (node (lf 2751668233) (lf 7379454317788934766616) (lf 2751668233) (lf 2751668233)) (node (lf 33538930286613) (lf 1062924286098661384) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101272217) (lf 855765297222058004) (lf 15101272217) (lf 15101272217)) (node (lf 114852675792889672658419772) (lf 7231979464182001549372) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268876933) (lf 954849988058710046) (lf 10268876933) (lf 10268876933)) (node (lf 8389107771) (lf 1099000916437008432) (lf 8389107771) (lf 8389107771)) (node (lf 1892515) (lf 1153011673150717988) (lf 1892515) (lf 1892515)) (lf 3391789)) (node (node (lf 352291) (lf 139646432870446) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 6936741458422261956616) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 792726996664057898) (lf 16040943819) (lf 16040943819)) (lf 3391869)) (node (node (lf 90068884532267569981440010) (lf 139646433460276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965261) (lf 8560054940210190172174) (lf 7583965261) (lf 7583965261)) (node (lf 141303419363505) (lf 1062946276330897456) (lf 141303419363505) (lf 141303419363505)) (lf 10939760686)))) (node (node (node (node (lf 1204357) (lf 837769597188259894) (lf 1204357) (lf 1204357)) (node (lf 34637904994343) (lf 8855355991966666555450) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728659) (lf 7674728318260832927758) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 9445777897618454413360) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403045515) (lf 918817891967991832) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407757334) (lf 1004406082002976804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 7010510435711887654948) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 9445804925813288452156) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3825410057) (lf 8265069173412979130398) (lf 3825410057) (lf 3825410057)) (node (lf 17114325175) (lf 1062972120223285308) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 8781695104366632828964) (lf 15638241477) (lf 15638241477)) (lf 3178821)) (node (node (lf 100616656707719) (lf 1080977167783411758) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 1152996279987929096) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 1071950177184972842) (lf 62129856700463) (lf 62129856700463)) (lf 878304192119652376))) (node (node (node (lf 2483200005) (lf 954875282128011340) (lf 2483200005) (lf 2483200005)) (node (lf 3288719401) (lf 8855446071655795523656) (lf 3288719401) (lf 3288719401)) (node (lf 974871) (lf 9002749779680795328532) (lf 974871) (lf 974871)) (node (lf 17114783987) (lf 8781496953679609561138) (lf 17114783987) (lf 17114783987))) (node (node (lf 927828394254614662) (lf 8855355973274968883224) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1531963) (lf 1004406082137194534) (lf 1531963) (lf 1531963)) (node (lf 1810645) (lf 9445498667844487168036) (lf 1810645) (lf 1810645)) (lf 2105585)) (node (node (lf 12550660251) (lf 1008898681950552104) (lf 12550660251) (lf 12550660251)) (node (lf 565315) (lf 6272532570977943535624) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 6567833615037838524454) (lf 16040911015) (lf 16040911015)) (lf 3318163)) (node (node (lf 57727112241161) (lf 954863182198259764) (lf 57727112241161) (lf 57727112241161)) (node (lf 100948774286038799349235726) (lf 8707800026287440527368) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788341966) (lf 7674728333653995716650) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 878304192522305566))) (node (node (node (lf 4764803079) (lf 139651063988348) (lf 4764803079) (lf 4764803079)) (node (lf 8929061901273685835922) (lf 1080987064193646688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002143725928598) (lf 8560081965106489327636) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523849851) (lf 1153024867290284088) (lf 8523849851) (lf 8523849851))) (node (node (lf 3422724115) (lf 819741997224280094) (lf 3422724115) (lf 3422724115)) (node (lf 105015911211163) (lf 1098994318964588586) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214564909264) (lf 8707664933691781955620) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490079)) (node (node (lf 105014031999119) (lf 9371846801737359360040) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 8707601867903835865096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145161) (lf 7010609516003201613862) (lf 16175145161) (lf 16175145161)) (lf 3342703)) (node (node (lf 128104447402121) (lf 1144026463994478644) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465229) (lf 8707601871202370748430) (lf 5436465229) (lf 5436465229)) (node (lf 62129722499121) (lf 9445831937515448074282) (lf 62129722499121) (lf 62129722499121)) (lf 1080956280485314600))) (node (node (node (lf 79791760605869319544422404) (lf 8264898033328603856920) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325255864341) (lf 1071979316391034894) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 1153002877057695764) (lf 761931) (lf 761931)) (node (lf 114852675792886373586534460) (lf 8781505966376422457404) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691192343) (lf 1144001175226843166) (lf 3691192343) (lf 3691192343)) (node (lf 34638576148527) (lf 950362887414054962) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990851) (lf 8560136017098110894116) (lf 1990851) (lf 1990851)) (lf 3506485)) (node (node (lf 1400995) (lf 1080963973643681838) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 8560054936911655288840) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 8560081977201117233194) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506557)) (node (node (lf 1053944578863022218) (lf 9371783759039157452854) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7584096337) (lf 792711603501269006) (lf 7584096337) (lf 7584096337)) (node (lf 132507057856689) (lf 7674692308155511570480) (lf 132507057856689) (lf 132507057856689)) (lf 100066497314868)))) (node (node (node (node (lf 1204359) (lf 1080963977066709046) (lf 1204359) (lf 1204359)) (node (lf 34637770743847) (lf 1008908579434659898) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762089264516544363790356) (lf 8781587005880947834894) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724904574675183108148) (lf 9445804919216218685488) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1679499) (lf 83571205636120) (lf 1679499) (lf 1679499)) (node (lf 1107989974220161174) (lf 1044957720103157796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956932425629850) (lf 8781397866791225835556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 8707908142365311565886) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118757524684948) (lf 8265096195010743402526) (lf 118757524684948) (lf 118757524684948)) (node (lf 140200551866527) (lf 1153037515701092412) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676901) (lf 9445795905419894161444) (lf 15906676901) (lf 15906676901)) (lf 3342661)) (node (node (lf 1035920284480454790) (lf 1080980466318344238) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980293) (lf 8560136001704948105224) (lf 13758980293) (lf 13758980293)) (node (lf 110620845065368920025317422) (lf 7231970447087142141994) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1008895936929988632))) (node (node (node (lf 10000343173) (lf 954876383787122766) (lf 10000343173) (lf 10000343173)) (node (lf 401449) (lf 8265069198701746569292) (lf 401449) (lf 401449)) (node (lf 1777863) (lf 765693304271880212) (lf 1777863) (lf 1777863)) (node (lf 16577781943) (lf 8781505960878864318514) (lf 16577781943) (lf 16577781943))) (node (node (lf 927828394254614662) (lf 8855392002071987912728) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638576115755) (lf 116009885696042) (lf 34638576115755) (lf 34638576115755)) (node (lf 1040479) (lf 7010555471708161441828) (lf 1040479) (lf 1040479)) (lf 3195139)) (node (node (lf 12684845205) (lf 954855485616848936) (lf 12684845205) (lf 12684845205)) (node (lf 1613893) (lf 7010402333927667777544) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 8560081975002093977638) (lf 1908841) (lf 1908841)) (lf 3490145)) (node (node (lf 31338833158153) (lf 927843783054671924) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858300559) (lf 8707908112678497615880) (lf 114912858300559) (lf 114912858300559)) (node (lf 70926084202605) (lf 8560226092389193351210) (lf 70926084202605) (lf 70926084202605)) (lf 1008913529518686238))) (node (node (node (lf 11208302727) (lf 6862900447727854010392) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864371) (lf 1004399483054063624) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385241) (lf 801722101290909716) (lf 5973385241) (lf 5973385241)) (node (lf 17114816755) (lf 1062957271447273528) (lf 17114816755) (lf 17114816755))) (node (node (lf 12013756563) (lf 1008893184392413214) (lf 12013756563) (lf 12013756563)) (node (lf 7010609527555859234970) (lf 122607358115888) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 846766893926121508) (lf 1892581) (lf 1892581)) (lf 3309861)) (node (node (lf 999903581552427150) (lf 1008898683830009896) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15503843527) (lf 747672308692598792) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 8707709970787567370278) (lf 1925227) (lf 1925227)) (lf 3391859)) (node (node (lf 128104984289417) (lf 1144027563506122804) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192783) (lf 7674593210272011567118) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279994892218925104) (lf 8707664940288851722288) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 100066497314862))) (node (node (node (lf 92919001325701) (lf 819738698689396760) (lf 92919001325701) (lf 92919001325701)) (node (lf 64324987297813) (lf 122605479067668) (lf 64324987297813) (lf 64324987297813)) (node (lf 614427) (lf 8707709960891962720276) (lf 614427) (lf 614427)) (node (lf 69826975227967) (lf 8707746011679214305340) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10268893319) (lf 9371765731446508404766) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705583) (lf 122608297689144) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 9445579732637779984420) (lf 1876069) (lf 1876069)) (lf 3522871)) (node (node (lf 88255274414891845003001860) (lf 1008908577555300398) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035209) (lf 792708304966385672) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194637) (lf 9445525692740786323498) (lf 7584194637) (lf 7584194637)) (lf 3441023)) (node (node (lf 4093992997) (lf 8855355989767643299894) (lf 4093992997) (lf 4093992997)) (node (lf 132506252353743) (lf 8781451897892126474254) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 9445579739234849751088) (lf 132506789224625) (lf 132506789224625)) (lf 113260637044788)))) (node (node (node (node (lf 1335435) (lf 1144014371850010678) (lf 1335435) (lf 1335435)) (node (lf 61027123585067) (lf 1144016568390221882) (lf 61027123585067) (lf 61027123585067)) (node (lf 134704470204565) (lf 6493992585651732906004) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416615636) (lf 936846584397103154) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5301723143) (lf 8264979098121896673304) (lf 5301723143) (lf 5301723143)) (node (lf 31339772813337) (lf 1098994318561935396) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389402717) (lf 765702100364902436) (lf 8389402717) (lf 8389402717)) (node (lf 70927023743073) (lf 9003074065242245660740) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1269787) (lf 9371954882630858309662) (lf 1269787) (lf 1269787)) (node (lf 17248542897) (lf 1153044112905076798) (lf 17248542897) (lf 17248542897)) (node (lf 7449944167) (lf 6567806593440074252326) (lf 7449944167) (lf 7449944167)) (lf 3457359)) (node (node (lf 26940786663461) (lf 123153624596526) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906513101) (lf 9445579717244617195528) (lf 15906513101) (lf 15906513101)) (node (lf 140203907735783) (lf 8781496949281563050026) (lf 140203907735783) (lf 140203907735783)) (lf 89620399226904))) (node (node (node (lf 1351813) (lf 1008922877850550356) (lf 1351813) (lf 1351813)) (node (lf 32439284441139) (lf 9371900864724097204300) (lf 32439284441139) (lf 32439284441139)) (node (lf 2023635) (lf 8560054943508725055508) (lf 2023635) (lf 2023635)) (node (lf 17248985305) (lf 9445795913116475555890) (lf 17248985305) (lf 17248985305))) (node (node (lf 401423) (lf 1080947481775046680) (lf 401423) (lf 401423)) (node (lf 94905178124558541550665754) (lf 950367284923760682) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2089183) (lf 8707655926492527198244) (lf 2089183) (lf 2089183)) (lf 3350935)) (node (node (lf 14832607381) (lf 9371765736944066543656) (lf 14832607381) (lf 14832607381)) (node (lf 97926681115943859833552900) (lf 6272559592575707807752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960348811304) (lf 6936777503711955402790) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3342691)) (node (node (lf 57728186064937) (lf 927851479636181044) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405532717199) (lf 9003074032256896827400) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913489) (lf 8707908131370195288106) (lf 62129856913489) (lf 62129856913489)) (lf 107212987924510))) (node (node (node (lf 13355835527) (lf 711652312329994264) (lf 13355835527) (lf 13355835527)) (node (lf 29140480991253) (lf 950373879711924232) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368585) (lf 8707664924895688933396) (lf 14564368585) (lf 14564368585)) (node (lf 16846250171) (lf 1153049056546455608) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840614172431630340) (lf 819741997224329246) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224218816401005428890) (lf 1004410480854859824) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876131) (lf 1044925280483213348) (lf 1876131) (lf 1876131)) (lf 3260711)) (node (node (lf 794655) (lf 112155286732846) (lf 794655) (lf 794655)) (node (lf 57729796874309) (lf 8707610875103090622472) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846266603) (lf 8707745999584586399782) (lf 16846266603) (lf 16846266603)) (lf 3449251)) (node (node (lf 1044931881915957384) (lf 123153624596532) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62127843418185) (lf 765690005736996878) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107185) (lf 855780690384846896) (lf 132507192107185) (lf 132507192107185)) (lf 116561319460910))) (node (node (node (lf 900812293645844612) (lf 954846689523777560) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339772796967) (lf 950352990869733412) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810635) (lf 9002947938064399990804) (lf 1810635) (lf 1810635)) (node (lf 115457138711701987074490430) (lf 8707800054874742849596) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10671546503) (lf 837756400431480862) (lf 10671546503) (lf 10671546503)) (node (lf 69823216672799) (lf 134155384815672) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258149) (lf 9445588739837034741796) (lf 7047258149) (lf 7047258149)) (lf 3309881)) (node (node (lf 1026913085091496068) (lf 918844280247222318) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262138234951729288) (lf 9445525674049088651272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957302051044) (lf 8707664936990316838954) (lf 131957302051044) (lf 131957302051044)) (lf 878288798956634136)) (node (node (lf 7315267621) (lf 8855446061760190873654) (lf 7315267621) (lf 7315267621)) (node (lf 1080987069898670284) (lf 7010609502809062080526) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9445818463007429755056) (lf 9002866888664269963312) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 123156241842228))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087244340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994347) (lf 8265042167208377647162) (lf 34637904994347) (lf 34637904994347)) (node (lf 1745107) (lf 8781496933888400261134) (lf 1745107) (lf 1745107)) (node (lf 16846332147) (lf 9445669811227397324848) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269899) (lf 819738698689445912) (lf 1269899) (lf 1269899)) (node (lf 93694038668630720082395158) (lf 116009483042852) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826971) (lf 6494001601647080685604) (lf 1826971) (lf 1826971)) (node (lf 141304358887615) (lf 9445777904215524180028) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1677893641) (lf 8265060166213724373022) (lf 1677893641) (lf 1677893641)) (node (lf 12819325087) (lf 1044951124644003900) (lf 12819325087) (lf 12819325087)) (node (lf 6778560549) (lf 8781587017975575740452) (lf 6778560549) (lf 6778560549)) (lf 3277119)) (node (node (lf 88859811120685952419553314) (lf 1008918473160097838) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15772262603) (lf 936823494652919816) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 936842186350592042) (lf 1957999) (lf 1957999)) (lf 107212584681496))) (node (node (node (lf 1409359877) (lf 102265521143866) (lf 1409359877) (lf 1409359877)) (node (lf 61027123585039) (lf 9371864833728054919240) (lf 61027123585039) (lf 61027123585039)) (node (lf 729159) (lf 7231862348601457147924) (lf 729159) (lf 729159)) (node (lf 2089207) (lf 7010609522600271380530) (lf 2089207) (lf 2089207))) (node (node (lf 113810124955787) (lf 8265042148516679974936) (lf 113810124955787) (lf 113810124955787)) (node (lf 11511025036863824265240) (lf 1004399485067329574) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305037) (lf 8707628904894762926116) (lf 15101305037) (lf 15101305037)) (lf 17249067249)) (node (node (lf 1532059) (lf 837761893560336424) (lf 1532059) (lf 1532059)) (node (lf 140750240579760) (lf 1153051261139943532) (lf 140750240579760) (lf 140750240579760)) (node (lf 15638257863) (lf 8560054953404329705510) (lf 15638257863) (lf 15638257863)) (lf 3408215)) (node (node (lf 57727649128487) (lf 837769590141796404) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 8707745983091911983112) (lf 1695823) (lf 1695823)) (node (lf 1144046262788374758) (lf 8707718980185845383210) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 107212987334686))) (node (node (node (lf 1006706695) (lf 123158389555296) (lf 1006706695) (lf 1006706695)) (node (lf 1089973376620322978) (lf 1144027563506499662) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2023623) (lf 792714902036152340) (lf 2023623) (lf 2023623)) (node (lf 135256306680024) (lf 1062952873400696888) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 5436219401) (lf 8264898036627138740254) (lf 5436219401) (lf 5436219401)) (node (lf 103916399648939) (lf 1062972119015325738) (lf 103916399648939) (lf 103916399648939)) (node (lf 9445746397716005191888) (lf 6936777502612443775012) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3277077)) (node (node (lf 4228112399) (lf 7600959370658021179432) (lf 4228112399) (lf 4228112399)) (node (lf 7822338331541218279556) (lf 6493992579054663139336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145189) (lf 1044926379994841126) (lf 16175145189) (lf 16175145189)) (lf 3342697)) (node (node (lf 92919941079177) (lf 927853678659469364) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125265038) (lf 6936714440123032567822) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 9003074050948594499626) (lf 62129722695761) (lf 62129722695761)) (lf 837761900606865448))) (node (node (node (lf 4899151881) (lf 7527028270378879615000) (lf 4899151881) (lf 4899151881)) (node (lf 64325524332597) (lf 950352989393338382) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777865) (lf 936830091722686484) (lf 1777865) (lf 1777865)) (node (lf 114852675792889672658288700) (lf 7674701321951836094524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14295441557) (lf 1008893184392462366) (lf 14295441557) (lf 14295441557)) (node (lf 8389107765) (lf 1153037514895786032) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 7010609514903689986084) (lf 1990891) (lf 1990891)) (lf 3457325)) (node (node (lf 417827) (lf 837769590141796398) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 7010528434717234380808) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 6936768498711723900970) (lf 16040943787) (lf 16040943787)) (lf 3416479)) (node (node (lf 102266058326154) (lf 8264979114614571089974) (lf 102266058326154) (lf 102266058326154)) (node (lf 62128917192777) (lf 8707628892800135020558) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 1098975073886732336) (lf 132507191877809) (lf 132507191877809)) (lf 13087244334)))) (node (node (node (node (lf 1335429) (lf 927848737836482614) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 918836586887086138) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 8781532962685419290638) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8781713125362212110384) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 954846689523826712) (lf 11476787339) (lf 11476787339)) (node (lf 105015642841255) (lf 1004410480049553444) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056395) (lf 7674593222366639472676) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 9445831947411052724284) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84122774184073) (lf 8855364983772758523934) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325151) (lf 1071972722408276028) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 9445777891021384646692) (lf 15638241445) (lf 15638241445)) (lf 3195205)) (node (node (lf 127005875298439) (lf 113258019799086) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 7010609499510527197192) (lf 59928820162629) (lf 59928820162629)) (node (lf 61029808201775) (lf 1098971775351849002) (lf 61029808201775) (lf 61029808201775)) (lf 900827138058944536))) (node (node (node (lf 4630683653) (lf 954875284275494988) (lf 4630683653) (lf 4630683653)) (node (lf 401455) (lf 1008916276016054344) (lf 401455) (lf 401455)) (node (lf 103367511432038938879508502) (lf 9445471637450629873684) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880247) (lf 9002857882564526833714) (lf 16577880247) (lf 16577880247))) (node (node (lf 113259295359110) (lf 918817895189413912) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638710399027) (lf 950356289807319082) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810637) (lf 6567833613938326896676) (lf 1810637) (lf 1810637)) (lf 2105569)) (node (node (lf 12550627475) (lf 1080956277062221864) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 6493893499862860808200) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 792724797640802342) (lf 16577781927) (lf 16577781927)) (lf 3375457)) (node (node (lf 31339370061861) (lf 1008906378532012084) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929465358) (lf 8781587002582412951560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983758) (lf 8560172049193664806954) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 927848736225869854))) (node (node (node (lf 2617368583) (lf 6198817661073102192664) (lf 2617368583) (lf 2617368583)) (node (lf 33538930286643) (lf 9372026976508780085344) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777753) (lf 8707655917696434176020) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 1062953972912341048) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 837756396002197534) (lf 10134659219) (lf 10134659219)) (node (lf 138001528610987) (lf 1099000916034355242) (lf 138001528610987) (lf 138001528610987)) (node (lf 843877) (lf 8781451909986754379812) (lf 843877) (lf 843877)) (lf 3178789)) (node (node (lf 999886538786652302) (lf 8265060171711282511912) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5302198343) (lf 8781388844198808289288) (lf 5302198343) (lf 5302198343)) (node (lf 16175145129) (lf 7231970444888118886438) (lf 16175145129) (lf 16175145129)) (lf 3457393)) (node (node (lf 97318121808009) (lf 954876376337989684) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750412361) (lf 8781388847497343172622) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084153425) (lf 801737494453698608) (lf 70926084153425) (lf 70926084153425)) (lf 92369916493864))) (node (node (node (lf 92919001325703) (lf 756688308603781144) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538661720085) (lf 1004392886789505044) (lf 33538661720085) (lf 33538661720085)) (node (lf 1007709) (lf 7010609506107596963860) (lf 1007709) (lf 1007709)) (node (lf 2089087) (lf 9002866895261339729980) (lf 2089087) (lf 2089087))) (node (node (lf 3691241495) (lf 6863008537417445982238) (lf 3691241495) (lf 3691241495)) (node (lf 34638576148511) (lf 1004407182454145074) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990819) (lf 8707709969688055742500) (lf 1990819) (lf 1990819)) (lf 3408183)) (node (node (lf 1466531) (lf 100063880069166) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 8707628889501600137224) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 8707655929791062081578) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 3288686629) (lf 8855337975369133785142) (lf 3288686629) (lf 3288686629)) (node (lf 114912858317001) (lf 6936768483318561112078) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419347121) (lf 8560136023695180660784) (lf 141303419347121) (lf 141303419347121)) (lf 102265520603188)))) (node (node (node (node (lf 1335431) (lf 1080971125167358006) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 9371954898024021098554) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632852) (lf 8781695092272004923406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101521842143284) (lf 9445831940813982957616) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1679493) (lf 1143997876691959832) (lf 1679493) (lf 1679493)) (node (lf 1107986125593821334) (lf 1062965521542905892) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 9445480653445977653284) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 8781695118660283990078) (lf 2105473) (lf 2105473))) (node (node (lf 972861642219094152) (lf 8855392005370522796062) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1144019321196298398) (lf 1153024867290570812) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443547845) (lf 9445804912619148918820) (lf 16443547845) (lf 16443547845)) (lf 3490125)) (node (node (lf 8486322021408760414342) (lf 116556554731566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906480331) (lf 8707709954294892953608) (lf 15906480331) (lf 15906480331)) (node (lf 110621361574202983892762670) (lf 7674692304856976687146) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1008913529116033048))) (node (node (node (lf 11074084997) (lf 1008919579315667022) (lf 11074084997) (lf 11074084997)) (node (lf 925745) (lf 8855365009061525962828) (lf 925745) (lf 925745)) (node (lf 2023641) (lf 6936741465019331723284) (lf 2023641) (lf 2023641)) (node (lf 17249001717) (lf 9445588747533616136242) (lf 17249001717) (lf 17249001717))) (node (node (lf 122889) (lf 8855446045267516456984) (lf 122889) (lf 122889)) (node (lf 32439015923739) (lf 950362886877184042) (lf 32439015923739) (lf 32439015923739)) (node (lf 778271) (lf 7231916400593078714404) (lf 778271) (lf 778271)) (lf 3219847)) (node (node (lf 1548443) (lf 1008898681950601256) (lf 1548443) (lf 1548443)) (node (lf 46734412161093) (lf 7674485120582419595272) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960349040680) (lf 8707655927592038826022) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3514795)) (node (node (lf 57728185999397) (lf 1008908577555300404) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858267791) (lf 8781695088973470040072) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946257) (lf 8707800044979138199594) (lf 62129856946257) (lf 62129856946257)) (lf 1080953531370700830))) (node (node (node (lf 13355786375) (lf 7600770210677578252312) (lf 13355786375) (lf 13355786375)) (node (lf 33538661834789) (lf 950362884595482632) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510288969) (lf 6936777493816350752788) (lf 6510288969) (lf 6510288969)) (node (lf 17114816747) (lf 1062963868517138488) (lf 17114816747) (lf 17114816747))) (node (node (lf 7748434236364146507923) (lf 1080950779504082974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 950362887279837232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 855774093315080228) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 8191210140077751713934) (lf 9372026945722454507560) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 6936723444023752441864) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 8781496947082539794470) (lf 7449976939) (lf 7449976939)) (lf 3178869)) (node (node (lf 792726454291169416) (lf 1008922871206674484) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6510223439) (lf 8707610878401625505806) (lf 6510223439) (lf 6510223439)) (node (lf 132507192107241) (lf 9002812845468741419056) (lf 132507192107241) (lf 132507192107241)) (lf 102265520603182))) (node (node (node (lf 110512261243017) (lf 837753097467314200) (lf 110512261243017) (lf 110512261243017)) (node (lf 93091568025198314593337364) (lf 1062972117538930708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1007643) (lf 9002857866071852417044) (lf 1007643) (lf 1007643)) (node (lf 115457138711704186634747998) (lf 8781532987974186729532) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12282175639) (lf 7600896314765679738910) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705567) (lf 129756532932664) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315726437) (lf 7674701308757696561188) (lf 7315726437) (lf 7315726437)) (lf 3178809)) (node (node (lf 92370051022980) (lf 1080966172666970158) (lf 92370051022980) (lf 92370051022980)) (node (lf 8560262142083443769540) (lf 6936768480020026228744) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 801734195918815274) (lf 8389501005) (lf 8389501005)) (lf 3473791)) (node (node (lf 7315218469) (lf 918834387863830582) (lf 7315218469) (lf 7315218469)) (node (lf 132505178579145) (lf 846754799298215950) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419117745) (lf 8560145030894435418160) (lf 141303419117745) (lf 141303419117745)) (lf 113262784528436)))) (node (node (node (node (lf 1597579) (lf 927848738104918074) (lf 1597579) (lf 1597579)) (node (lf 61026049810447) (lf 7600977402648716738632) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834406084) (lf 6567779561946705330196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 1062947375842525234) (lf 2023543) (lf 2023543))) (node (node (lf 3154370575) (lf 8855274908481676066840) (lf 3154370575) (lf 3154370575)) (node (lf 31339772715033) (lf 1099000915631702052) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820749) (lf 6936741473815424745508) (lf 6241820749) (lf 6241820749)) (node (lf 70926889525345) (lf 9445777915210640457808) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 3959676955) (lf 1080950780309930014) (lf 3959676955) (lf 3959676955)) (node (lf 17248526513) (lf 1062965524495695952) (lf 17248526513) (lf 17248526513)) (node (lf 7047274535) (lf 765703199876530214) (lf 7047274535) (lf 7047274535)) (lf 3375445)) (node (node (lf 31338833174565) (lf 1144037459110920238) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832738501) (lf 7674701293364533772296) (lf 14832738501) (lf 14832738501)) (node (lf 132507192058063) (lf 9445579735936314867754) (lf 132507192058063) (lf 132507192058063)) (lf 107212585271320))) (node (node (node (lf 1613957) (lf 116561319788628) (lf 1613957) (lf 1613957)) (node (lf 92484965266054652776169490) (lf 8855446073854818779212) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728663) (lf 8707628896098669903892) (lf 1728663) (lf 1728663)) (node (lf 17248887001) (lf 855787287454646328) (lf 17248887001) (lf 17248887001))) (node (node (lf 663567) (lf 9372026936926361485336) (lf 663567) (lf 663567)) (node (lf 94905178124558541550600218) (lf 950373881993625642) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826975) (lf 8781442902787499622436) (lf 1826975) (lf 1826975)) (lf 3449251)) (node (node (lf 1810621) (lf 8264979106917989695528) (lf 1810621) (lf 1810621)) (node (lf 117111747322053) (lf 6936642379230459625480) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960214593576) (lf 7010564480006927826982) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3178857)) (node (node (lf 57727649128457) (lf 954873077803057204) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532684431) (lf 6936642382528994508814) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913457) (lf 8781695107665167712298) (lf 62129856913457) (lf 62129856913457)) (lf 1144021518340046878))) (node (node (node (lf 11208417415) (lf 9371657641756916432920) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412517) (lf 936823495659749384) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777877) (lf 9002812830075578630164) (lf 1777877) (lf 1777877)) (node (lf 1144052310303654074) (lf 1099008059235991608) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10182981059645083369476) (lf 837756396002246686) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548349) (lf 1044957720908464176) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 1062939679261130788) (lf 1925351) (lf 1925351)) (lf 3326247)) (node (node (lf 794649) (lf 116553870114862) (lf 794649) (lf 794649)) (node (lf 44535120437257) (lf 8781397851398063046664) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 8707908129171172032550) (lf 15906726091) (lf 15906726091)) (lf 3187075)) (node (node (lf 1044931881915941000) (lf 1144037459110920244) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436448841) (lf 6936741461720796839950) (lf 5436448841) (lf 5436448841)) (node (lf 132507192074449) (lf 882802288551723056) (lf 132507192074449) (lf 132507192074449)) (lf 123156241842222))) (node (node (node (lf 900812294652502150) (lf 1008889885857529880) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 34638441930791) (lf 1004396186398179364) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056413) (lf 9003074038853966594068) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 8781587031169715273788) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12282224791) (lf 9371783745845017919518) (lf 12282224791) (lf 12282224791)) (node (lf 69823216607263) (lf 1004407183125233724) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315693637) (lf 7674728330355460833316) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 125355399856260) (lf 927851479636181038) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443769480) (lf 6936777487219280986120) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080994218402152652) (lf 9002812842170206535722) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 756694357796782104)) (node (node (lf 7315365937) (lf 1008906380411404342) (lf 7315365937) (lf 7315365937)) (node (lf 1080987069898670280) (lf 7231970431693979353102) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1990771) (lf 8560172052492199690288) (lf 1990771) (lf 1990771)) (lf 123158389325876))))))
set_option maxRecDepth 524288 in
private def p22910 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16642ce84f29e230a741454f0f823202140288efe9e1b12fc18580ff02a13bb62358eec8e1711ac08a46f58e161bd2785c4670a9a192277dc4b908c63bea784c72f1e0f1dc43b74f0581ce0502781c4b50c460bf433c4ef98972117c2528ef89e030bb471b4eff81ca038c0124769895213223b2c7670ec91c8e39186670eba1da277ec23d04ed3bee2548ef98d5e132277bc46b1de10c4618880ff1d653bd63b287670ee53bce32c8627097a1a94184868e9de303cc08a4ebf9d7e1d92777c627097a150427986570b321a32776c0f702293bae203861b0aca13ca366c7370d993ba607b863305293b6e32686669daf117c3224ec188ba12b42104ead89560cfc2104eab81123b6a754c5670b4d14c6314853081ab139c27580d504952ece2b38bb182da02240f54b818a522e025d7c5110b052eae2dd85369753024424a4ba58ac207a25cfc46708992e1e273857c9703016c0cc4b7981ee0b5a35cc16f0d712dae29481cb0d752da6068824582de09125adc5230b4d2d063158a5f88ce15443234a5d8112026252dc16f0c1209223adc16f0c1a0922389c72d0e251d6635b86ce8eaf136427385828e870e5c1d184948e7b0e5424a472981122ea238dc35300491bf60b7801504911b6622e844c8a6314c4226464b810a02aa321c643086e192a098c55b0af904be098812f00491ace36c86b30dee0a92375c4e70b4d1b8e2b0857c8d6b058c13e8240800f1ad400346c9811e07a20a6c14d015503360668b7901be14545d681f316d6135c0b48eea869b0cbc1d0834c8a070cb4281841106791b160b48ea88d7f1d7c375417d82d205f235ec32f06991aee02d819483db06440c9801309be07b20bcc16902f116160b485848d73034477146b78ebe1b62330c1690a3200f40be40dd81ba1b6230bc4d30d7a1cf2301c55d0abe125209ec13d0929063e2798025031e13cc01286350c03040414c40dd8d661cfc29b40cd82d22e1c7558b41019a09b406e45978ec21b8a066c0cd070307140bb417b838a05a4153817b09aa135c77442a78012002c0ca84df03d105de0b4803d02ed03765d8851901b90a0e2f7857c82ff05a40bf40cd819a2ec4140c51901bf05a406ec03d02fd03365ad816901ba03345d581d10c0503360668b8104f22e1c13f8b9f05062e4c06f8661063a2eca06fcb870356147c27c8eab1682037c29d8359054e185c3ab86b30db20a02141c1691dad0a065c384f91d562d040d5851f01be14ec1ac82a70c2e1d6c35c87110a6e0a0c140827f0c1e297c52d83810c022e94196802f06c20d6c19e842f0e521afc38d87750b2e15d45d64601865e010c28d83488b2f1d2439c85b10a3e13e40b18a5f0a2a15fc2aa855b0ac2134c5d78b6b16d218042dd80b30cf2165c1c183ac87033aac5a0838d07022e94196802f06790e067558a5d065e010c28d834b0956117c21142a7881e10445d2832f0086146c1a540df89f23aac5a081690e821adc3ac861708220e0206ecb5b1d562d0406e819b03a22eac27c851f01be103c2088ba5065e010c28d834b06b214ec3a186b90df60a9a06fcb5b02d2037c1c0cba500863b0206fc0dd03a22eac28f84f90336058c7558b41005e1aec2d885370e7e1d0435986b70db21b141c0800501bd1aee7558b41005e0cd419680dd03a22eac28f84f90336058c35d86b30db2061c15386f90df61adc35c870f0eb21d0c19d86170d9214da153c2a7170d1b26364857317591b2628a857d0ab615845b446bb865a13e4386873f0eae0cf429b8617071a1aea06eceab16822e1c76f8ba5065a140c01784110c2a2eac28f81ab1dda185c06e86d90d661c3439f833d0a6e0e342d886bb8ae216045d640dd970e06ac0b18381000a2d045c382a51d5a1bf406e86bb0d913bb60d587590d6e1be4152461582d2180e2878178819b058c7558b41170e0334301827d04861bac35987571dda3b7c5d2850308221852776cb8704fa058c3018eab1682033412186eb0d661bdc0cd82a79d5a0a9a755c16900823aac5d6851502fd3aae7558b6b027207e45c94eab82d23aac775c08903d13ba60ca801303d13b9e21c82989dcb12b42114ee38c12092a770c16902ed3b7e0b480430a3605ea76ec56b012607aa76dc56703d13b5e1608585848a091c00684d902fd16062c084d70b0902ce0b2804f042e0622058c0b1002602ca50fced7143e288c1e68a2a943f0f941ec8a1e9db305bc091812704953b5e1f583df07a628da76ac04b0a3e0622769c09309293b460478ba98ac207b25b4cb6904322ebc1ae8ba896d32dac1ae8b689d9f12e423186ab09913b36090814e878f12ec1e3437182c605840b28c8486cf0dc41b3844c8d171a2c2d54ecb8ad207a2764c2dd1d8f197432d84f29d8b04ac01243818a3e062a1bdc381086a0dea761c1691d83146c0bf45658aca158c24a485790a2028c42b412582460494012472188d2046229fc7670e4114f629f84cf0a793afe3b38730878f0d441e34ebd8cb21a4275dc38507493ae618488da9d6f1964306824a8b5b159c0f645ab8b5a137c2d542d788d6046208dc1e703d2049c2b4856b0929044608d843902210b5616b849305a93ad628e85590b293ace09681509d63111c21b807706f93abe09081509d5b2d040848b86810f021c04584949d5713ac26b8ea9808205fa753c0d10491) (ReplayFast.packedGroup 6 0x24627fac1f503f635d27f9c49907da1dba7f8c15f112d3fbe311876f8ede12da7f6c51502fd3fae47c815911393fa6473815911213f9e25f84bd062d3f967ad8eda9fc7020425b4fe18c123a9a7efc2d91d960b52265c3f509951dee01d80ea8deb1bd43bd46ed8e4a1bb21fcc3f909953bf61718efc9d830d441f9837e86830d040748ec09fbb3bd425a4fdb8c563f0a3b7c76f0e5d3f66233854d06ed3f5e005807a9fab118c7954fd38e1e1be27e8c08f0049159e2b381e89f9f194c17a84b49f9b02240f44fcb80aa3d7a7e4c2491f8f006c00680989f8b0ccc24a4fc38d5a3c2a7e0c5a107813efe3098f489f7b148c7914f7785ea3dda7ddcf230d193ece3528f4e9e93193c7a445a38c66168c7d94fb98cb20b627dbc5510c913ed625784949f670c34791868e9f6306c46f44faf8e2a1b5a232c4651f553eb609580a7029d3eae2548f509f5300cc7c24fa786a20f027d2c0f702313e4e03780f51f250d1e01f83469f4711ac7ae8eb988d6153c32443db893211441ed83371d713e862a786429f3f016c0cc4f9d895e04940a04ebb87e23aea7cdc6a10c4e19227ccc6270d193e5e31187669f2b152c2794f9388d6045a28dc51b0d793e460798ecc9f1f112c08c4f8d8e3a1cca7c5c0f302313d8607a8f609f1301540ec4349807e0d227c3c60d1d4d3dc67b88776815302a47664f85810a02627c1c44b02a13e060288ecc9eff128406d8613082d3df601c807a9ef7014403d4f798cb21a3a7bbc58b0cf53dd622386488b37021c04c43898712166c1e04f738cba1b227b8c71d075d3dbe0198099002601ea7b6c0a318293bbe04a80249dd714443234ed58a2215f2761c38709291aae23186ab09991cee080873a9d73105429f8731096d1dc607c80248ecf193425a47618a2e0d223afc60f0ade19aa3aac38507811d462b285a88e9b18cc34746018a1a0d220c6c18d0c011d2e2a8837a8e9318ac32347478202015e02b844c86870d0c39a473b81f6009239cc6191dd5046e0b6811a851b188c14647378d423bba33cc03d1d851316139873683db05b40f644b38aba15f2153c1ad1da9090e0b682a684830c1c75c418582c606120b3c167048508fe0b3824083cb059c11f418982c606220c3c163030d05960b281e486730cb419c433b865a0cea19ec32d06790eb625983ac882f100c20b44b78962131225ac4b50cf1052625b81488cf712d433d4677896a19da33fc4b50cfd0ec625983b0875712cc1d543af89660eba0bac16102e91c9e3b08726800f1d84003470f8ec21c3a368c7610da11b9e3a886e68dc31d4437046058ece1812372c7670dc91bfe3b886fe8e131c243a6472d8e121d1a38ac7090e291b0639686c08e0f1d2c38346fb8e961bea363c74b0d8d134e3af84d28e571d7c3a446058eaa1812269c73909a51c9e39d84d288f31cac23c442f8e4e10ba7b5c51f0317058c0c54f3389623cca7b4c2c91762139c0f38f678036092a20fc45d0956107a7b2c1211ec703cc0a8467d896a19f27a9c46b1ea53b062038ec08a0700bc2814b8182d62e02364c16d0d911aee0b586ba9d5705b47554ecd897e3b32768c16d1da13b8e0b78ee29d9705b47654ebd897a3af275bc16f1d6d16b60b685ac868b0cbc1a2434b865e0d2a06bc40d01ad065e0b58196833305ac0cc41e782da079a265c4b90995131e25c84c6832b05ac0ca419382d6064a0c8c16b0321109620384248843101c210438b86660e2a1a3c32f068d0d261978348878712ec1e144cd897213320f5c16d03d507a60b681e8878b12ec1e243c189760f021e4c4bb07911a5625e86948d1b12f43464691897a1a42125c16f049509360b7824c849305bc124424782de091a753c16f1d4d055625f8154829f12fc0a74151897e0542347c4bd0d1d1a4e25e86928e5305b43944b6b82d62daa76ec16d1db93d860128eff01e2044a264c4b908c613220abc4bf02ad3abe25f8eae82a712fc0a94f5f806601e27aec44b02291cde136827519a91b2e38086ca8e2f1cdc38b4f5b8e4a1db27acc60f0c853d5e0c18d588edf1dc425a876f0cf13d5632984b505e2188c33c4f538c56192220ac40308293d4625c84c88dd31d4437482289e9f189c3224b5f83822d42392c7370e492d3e5db8b4f03462d7a38cc7710e312e960b68ba4851b0bec146441f880e107a756c4071d591d3e3a8874e9e9b10e42258644851b060c1464f4b8ea21ba2149c38509290a46148844b05253d2617186669e8f039c7a2c0f708c20452188c4bf06213d0e1dc80b09e8311a408a428b85160af437787018ece1c02209c403066e104a781c64d1e053cfe01980989e1f12a409084bf01e611947578ecd09920c6c78781409e0b12b47824f3d810a009279dc62d0c6213ca79cc4bd1e4a0c3c225868e9dcb101c772471d8ea21c72759c4bf062a3aca79bc30505d20c8279ac1211e193cce22b83e709893cc620584949e5f14a42a94f2d810e00923b4c4b908c61da2795c62b0c891d7625f83071d651bc63ae86f09e5318a431284f29e4f12f4187868f09260542792c4bd061e3aba791c6570caa13ca790c21f1be53c7e25e8659062a1a52211c4070956108a78ec4070845107e19f841e9e3714242be4735880e107a040c7370e6901fe03f800901013bbe2a38eee9e33142c30e4f178d4a3c5618783249e27)) (q (ReplayFast.packedGroup 6 0x34760af879e99c31874075846b1e9d333e2338fb68d9b13cc36687fe8e0b15f417285731b351b3636684f30d2e0044011801f003205fc38288230496333c18c8e5119c23e54409823d212e34727cac33306620a4431582950d2610e442486490b122dac7ca4e51863200440bf85b10fc2169c31388470d1e124c2598e510ae638cc727825119f1394617982ed0f6a3c344094ce1904633843f082ed05ea204c4248e218c561a4a670ce5119f6094471a4ccf8046092c008817f0b62388484e8813061a1f842d388490b16333c8508ce104ae3922850c251049e33c284ec8230022008c00f8019047a425c1708d7903c61f82710c69706491c167798704999f333c71082631c591b3636684f2a0ef117c09c84208d9b1a5c19586cd06511c164248699108d1b3617582df0fc2211c34c8849061e3bcc18687b51046204c07786cd047a1ffa118c2311add1b36423864f023e0af438286cd013e05227cac3c9106d2ba60ac87b495bf1a847cc447788a212da15dc4a508410ae615d847705712b662a28f948cdb148c2b184f28ccb1994237866c957315cc2e94ab1811e159a53fcab115b22ae40fd8a7e95b307c45744ab195b22a0c0fa8ab093db0024009809891ff2b7c47f81fb04022b8a47fca8303fe2a621a6c03f0a260d32466c15f10b51f9e25e84bf119a41dc84e88ff05e627b23f2c7e50fce13ca84fc0a11315427625e84bf20ee23fc46688f49223028c4884ba581122e92563cac7157207dc5864ac783ea080456342a782c60a9a84dca59151a06845564a5580aa01e2528ca5114a9426626f81e8a04b409429b509782da07ac274802495d307bc5464adf961a2b640fe8a8c955302240f34aa783de2ba254ac5290325074e28781d3006e05f2530c1cd212d29465288a6103622a52528c1b314a129565418a5503722b7a53dca7b15aa2a0c0cf8aa694f7426453d81af155142660d2819d1511425e2948055032d29460df8a50a12b16244c750938a5a064a848c05b0321422e84589a2a11f236c846c58911a5263625d84bf11ae02844c6508b8d361a644cd5077897a12fc46688db20ee25c275ac3a91d69422601a807ca10f01540ca508580aa0642841c055210314a40ca4fd39fa60aaa3acc75920f141fe2968194a0fb012c0c5507b8a3a14e283cc04f044a41ca83bc2ef12f541d6302842ea0e714840c448cd897a12fc4665071811e16b2837c5390e5a1b7a427d06d118e057c427506d82ba0564436506b8a5a1aea216c46b0c910a26132826919e50a1e144842d050d38762b086c88cf719ec62a826f198919ee12c825718410f3e2c8867a875b0d3c1e783ac98b7316c6338cdb04ba3872834c26904a632ba62dd06918b609a4665506984a2094c6144f8d9f1a09a41298ccc9f1b337c12e8e1e8b3f167c1aa83c09eef0dcc286803906951de622b83cf096d10ae24e84b687ab194c7bb43ab87aa16242138677085210ac25b8f8d0755109e3bb87790e3a02041d58427096d419e22b83e70edd40160c182fb1a8535ee07384209a3b204c41190050fc1081e0b6816b02de081c6bd8d1d041a358a652cca51b3233b40f78dee994b419c0f881fb1949419e65d81f51ad941962d083fb0bf9418e068824ca0c3354c64881f51a4d417e0d181a7196541766b48cb503ea37aa7f5cfeb20ba33e40ff8ce6a0bb07ec0fe8e6a9fd732d46fc82011bd50f46421882b07a220da42acfeb02be215282dc2ef05da232a82ccc89205635226eccdd91bd2095412982511c2e314c7fe8cc2a0af373c6ee82b51ac941460f19050995732ac68981f3198141564b081e3136d414e03a806f004941461168c989a7f073c7704d2d9a5a34fc6ea81ef199934fe0f981f7195d34b66be8d6303fa326a103cd3f040e08546964d3f9ba2081469f504f82e60a6c662504da09a413c668826d183d413e135826918bd41367118c5504ea3312825c51502f13e7e2968f9ea093129422d8f509ee70f8c1f688ac85b304b416c82d51ee6054a24dc49b096d411e24d83e1096d411602080430841410e27184e90b5141062568734a07f127424d89caa07b15cc2ba89caa07712b48044f3d82de05b416a87ee81d34054757812101d203f479e8152a073091c306860b0d1d40de23f848105b540d629881989d5b11747565033807600fc210503185ca27727c3c2db1f0e0b52762d01502aa054c07e8ec4a05f3cec349502d895a3abc80a8121087203f40a98421010a00fc012502b807a3fb2333c64f0ccd40a604280aea04f0ba419350258e5a1b5a811c121095e0502810c6530edd407e183812d05b140760968152a03710e4224837ca03307f4650485582ba215280bc2e11c51405609480f902a13ebe7d78338a02703e43ae5011824205021d7c383075d1dc607e87708d531aa47c18f511e4f10dc21c8f269f07120423f830f1f06403e187868e87f3129c1fc500d8c9e15c4334500b82460502804c12705d20502376c2ed03c636aa13bc4170dda09da803c5770cd13bf63768efca00b0bb40f18d7aa00723f4450815b142940060f781fd03f6366a7ffc1f503ee37c27fec04111df14640bf48cd9ffa233417f82f511dd233646682f712cd3ff647f82f105fa233a47fc2f905da0bec47f4ffb9176056448e45278cfa3c2425b45258a4e14942264ff98932105a7fbc8b702b2) (q (ReplayFast.packedGroup 6 0x458e8b18cf304a2392a8b1c24f04ae338a8b0c3052105405e11e9016a2bf0b840f18d78a2630f5c898515d908605743dc4fc5897e04847e2515b85c208f40b98cc6a2b3124c0918f2ca2af04847c2814e8453060c11444cd88c613328aac3c1078a0d5c055515388d619128a8cf950c39453e01b817e99bb32c466e81a719114536610826119c5452e09081529cc715a45d84d198c0e14c430e4c839906398c1348d18a293101c205861c81d30484183901305d2402407490bca28f18cc34a4ecf8c4e3b3c355847f0bce1a328a2c6590d19450e06d833aa283003400582c7227f07ac273824aa27b0d8c19c513b98c631ac1388c20a10711ac07b8b791dda18ac7a98f2b0d7207548418296a273189c3508eb8a26f15ac0f4513588c61a8c7d550b9824e02547ef454981ee18ac85c45438a92150c7915133802e00740554ff9893a1a7c79843438c36117c1a14fcb88a23fe2089c469022504a60948fcaa0cf1a7483343ab8d3a0eaa898c3ed07d228aa773cee70c914486304861c9eeb10d47ba48c1a2422302897c6290c911c8e24e84510e4544b656c81dea257150c324512985820a62893c5110c3919a63268668a24b103420582489e13150427949e39e120f3a4f0c9e113ca1a7c4f149e18d3a1a6c4f05123a24222fc34f88c0a2431a7488fc69b11790a3614f828ca1a70e14869442388be108a88ec019003e0cc405583c2a23711a480d81169f8b10247e25105893a3b6a388c38507891b1e363871091630e1445883c89e63193c2b99104852712ec149459f89760e141f8859f1d7615ec2bc8f30a2330e741cb83c0a22f1c3c3a05115870a0fbc7d34f3189e63b1c79851138c660c343494fc1870a0fc47e04f2d887e03d4796511186aa1132887c0e702213e3e21b8f8e8c5b18b4347510d805214040ba47098e121b7a434c861014a21a2885c16f02da0b5286cc04121b1442626f857ca20f13ac2be510185ce4402882c2e50cd143e625090f8a2070144012434787320d1a4c7c0a1131d44062b98664a1ff016c055433f867e20a2458c43b092922961ec83eb114922a645483d311611d3e3a7876a868b144c1a250fd963e125238dc3310e3543ee01f8378a1f3036c39150f783de33d2769ced30235401e251900688f31c7423c50f59c9609bc671467b8cf6335470c825d18c5429627684e9066642927ecc4e3066213a41998fd8a1e7002404c50f1810a4372877c0f70531437602880aa8a370a64148862f0495010e021851a95d3078c2ba82308a63135c26c865e88db0344125439395d21e5a02fc1910326017c2984391872211b41c94601968643721b6c36d0c0143b6093865905b543ae6be885486a7181c32f407386a601cc1be50e980a201e25a1c109021a2d0a07dc291053203ec12550e7a06e4022872cf8d18d230ac871c25118b943862198494a1bf14442898424a1bb31a40838b88a1b70b9444e50d98a3205f286bd0d705ee0bfc4ba50d7942e0bcc4cf50d59b3e35d40fd8caca1a70d5c1e450d1895a125236ccd3f19e90d4625d83510db1433e1848ebc9e071d8c7838f029f133e240ef50078c9e401a866c4371dcd3e267c4807aa0cb41942fd50cb82be2142803c2e5200d43262c88426819f04847578153010a033a863c03306420a640e490c580aa01f2861c3c507920d442004fff88c23ffa15fc1e3057d4306004800b015542fe2ba8577143142f63bd81409c6732f43028d6e979b30145e681f517cd35f66be8da71c660acc7354d7da17a366c1578d7ca17b0ad41588e2a9ec307ac26b817e9c230cc4204844c9b8f10e47b04cab995638440fe81ef1b8d384670881f71ae5035e07880d6a17710c421f81149ebb10dc7ae50b982de05ac14b50b7887a102c85ac24b052d42ce1bf83790a1a1af2858c051006601f215ec7730e020af23d5c7a90f560092806c7bb0f7a0092089c0f500e2044a7ffc0e71dc9033e07e80cf00493f56251900c9f9703e40a7428984da0a22302c1ef1ffd1016202860488ef126423b4f7f83923f2a69fc0371a7d1cce3578fd48c6311547bf45d581e61d7215dc45b05750f9e79983e70e661d3c2ea462d8c6218b47918f130d211b6620386d88757194c1d54e039b6e380c0f88e7c9097116422a883c90671ab41954831906220cc2ba884aa15f08f482647238c261c8a7adcf5b082d42b67f1876c8e471c8c20b50ab88be4102418c5770ae620c27dcc2e9024e0c247dc50a9905213b426d861c976f11447f74829895a20a2252c45b094a1cd25a7cbb7169e06b40dc8c94894f1abc23184a71ea1429e31386a50859429632f8494a14718747d9c46b1f6542768268c6b04a230b27ecc5a7079135860e7817c9a1b05740ac87968fd716342c487ea976f2edc6b081a11a193946197833108d20df26bdc2390a9e0772166c2cd0929338662a8d8b03fa359262ac1ef03ee3792426c239065520fe3198e50905311846bd481b86660cc47e0479f865e0cc47ec46cd83a21852210c6cd0d3a1a7c2798697065e008c670884d213a3c947c18f391e6a10e40799009100e3adc40d84210f3e20a411e829d107e036c62a509d865e189c84e90a188be12b4210509d8f7a1874322846b02b61e7a7cac45f0841338634e869f0d2e33827a7c46b08120cc43158e5181ee1132670c4f30022008c4268ce101ce) (ReplayFast.packedGroup 6 0xc3c40544c981e63b3405480a709633bfc38544798ca626e2234c6271ef1100e096849487b7154489e43af8d5e13221bac1111eba0dd4216438387d21dba15bc0cf205901c6038889b1df6057c4fe4071a3523c3c4fd89b113ea01c44f7815d11e603cc7928ef7140a036450183da80e33c3c4d8846902ba23cc2ea80f31e4a3bc44b689e9140a194c0798ecd013627d41f184c1096227ec24f8403102a205c5b48071014e023c4fc83fd0b560e0c2c88db9075e38e415b847880e3038c07284691dfe1c6c054807107fa42ca4d8c9b11e1f039c2308ef11e1d26c64fd89b11e1f23cc77d815d13f926c640a881701e63c947878a0513fa26c4501c69b140526c64d88a02a35b359c18e8d9e93633d944b685d513d203cc7928a050ca6205440b8f0f13fa3b3470682e5045e078c4d8872301b2408c18d83191ae946ae078870a9b8f371c08c51a99df627f289ec46706fd305e1dc85aa982324b40ae815f11863d944304c0f82de05ac1484c0d89f644f2292c12d0cb20c5416d444189a2062a1b5c441086a112421d852503aa0dac2a940dd81ba062259dc3d31676179c6068c109677305c60783631675303659b8363181946867468d9f043235628cec4bb095e22c28c5c62b08d63d4c322850b224145868928ea70c1a12528acc0770e4108a61198228815303d40544ba99dba15845d481eaa29f0ff420f83fe9fbb005c00e80ae9ee3102c1254dfb81e6053a6fbcdf71bf616cc6fc483f897a20fa7adc0f500ad3cb626a9108876703c4796438b8aca0ecc1c5490f921e244c2c68920921f16442c5890e973f049c1678ed29303117c1a546658aa618ac5cf46058cca40043028d668ccb32cc67781f3193d182e4ce860b05ce2582305cf5b0632182c3328975130224b418388d5063a056443f896102e645648a74f5b8cca25d41828981125a3d6c4b549818cca25d4182896b0612267c305860f05d608e44cd899d0d323e5c3b9876522022582332c66512d60c2c46a831d22c246a2332c99d1302267c32986230c16183c1758f710472266c17285730d323f743324f719ee2467443f898104f20ab418b892d053e24b443f831905ca01945c2918b20463cfa7b8c2ad1ee2182a8cec98104f20ab418b860b01e61c2c7b8c6b91ee2258287ace4d19ea067c6ac4f719302267c18c831d05c608f470c8e3105361a644968239133526064ce91a10c9e467443f862721ea09e418c87e10fbe40ec4c98981125a3d6e14d89609303128418e842d0c16183c11c8f7103aa266c4c081110ae6114c06c8f5b0cd54676187919ca353056443f50f5861e2354313831d0fc21f7c4ce91a121ea266c0ac887f085a46962f08adea3430b8c4b050f58c160c6418e8e4d0b6226742b98e470a2243d28accffd19a940ee23080e7207620a478284ad022204547f3803922b1467e0da81a9191544ee34c899ca1eb266c4ce857d0d3215742ad8f99133d131689d84c521e909c61388cc484b7096c7114e4b860e0c2c123460b863a190c4b08319233e1b3472591a52342182c8d3d1a704aa09ac66351a799aa097c70c51a18632468463151a5863225847258c771c46182e30591a29c970a242628e4aa33f0b9c4ce460b92c21824305831d22a621fc32184d9233e46940e88178a34b0c7430586091dae264c8a9887f01b60c6489d80d1020a3b5c3bd51a381a23a9c182824aa29f04447768f5d0e1610b48a980f10a16296c8a7867aa3430c748cf887f02223bb47ae896b085a0a6c0ea892ca33f0a744b5830b233b056446a4eb7861a18cc7748eb70d1d466e216850b1f653dc62358fb6858f0b1c12546778b22028c7b88676a33318ac14a40cf8076033a8cbc3070649465626a85292327187432351778d620fe275fc7730e020afa24dcebf0935356e8bb90bc857b08f415e8f5496372c6c02f8d5a857f193c17282bea32346448c983191bd1464e729919186360c7c6ee518f9d8613ca56fc7370caa2b7a8c6c6a308c93c7607a80710e4138be7458cf519e707dc6cf4cd18af613ca62fc5090c8504be88586590c660b6c0c6812e88bb189c3494425a1be109478e83a108ba0d22343c6870b551d66286834a84e70e3c1af833884df1d640ba425984b209bc717827104ae317a12cd18d04b233cc1308cc684b309641398cd0a31b307c611825b185938be1378c5704be31da137c27504de0974717518b8026002c03c4c7b806200b463d4c71a31600b40188c70a317308c0178ce8a313141413a802d02e9461e27e8174a30b067c0ba437988d21c6c012807106f1132e35884caa30701448144e2581ce40ea630cc6104d209747124c6198da09446305181a302460c617825919a5460e137825718c1460667a8c7904ba38c28bfcb9d06c639e28bec01f002202628bdc01d001e02628bcc5170691118e2338463080145de00a801b015d294602f81930a5229428bac1df03b201540cc51738eda020423b517181e63c928b7c96120aa45bc1768d22a2df26bc4b09059830624da74fcd411a3e07e40fa90589c1b023c0f34e079d3e38342de8e069d3f170c2df8e9e8dd31ddc11981830dd10526304824681df047c07782ef029145b627b851f06ca171c29c516b89f60a9c8b4c33922cf1c3c36d51438a0e1b44387914302e9459622e9032a2c715a40f54e23a2c6334471782631c45)))) (q (q (ReplayFast.packedGroup 6 0x3fca1fccb77079f02f459940ed81da1ac41fc84a91f56132c21c8ecd05170214879902882f305e44308067125105e6032806910f103b6076817905160c1c4bc4179879e05e43568ef705160c2c4d4896f0d5a213477b846b01e6046401a8ee11262456c4b143cf8516057c441428b860e0c2c175828b0d360f3c4b38f9702be1dcc43b853f1dee202c06c897312b6184c7e543cf85161a6c3568179060e0c2c17583cf08463e5c0af87730eca19fc882860f10e608f43098e3110fa2da44d6467f85c621ca211c15f10e90f3e34d86ad02f2213418580f308d6046477b8035210a0b941e789251dc243d2145c49d0d5a05e4426830706160c3c4b8897b1266108c4cc845105163bdc04d80d9047a0a6c171861304ed0a2e187828a88470c3c405828b82be22120bcc179060e0c3c4bd82df12b625e4326869b02be21dc77b880b01b21c8c4b941798d5a0c2c145896312de08f40af88831dee26a440b80e502f224c2145c30b061e0a2c09c8ef6879f11ac07981190d363d543b98765220a183c3218fa10a9a3e04844428b82720bac0af849d05be21d4442869b1eaa21cc3b9895d0eca44147df860f084621f2076c30712ea0c2c4b586ad12c208f4076887f01e611ac3858119135200d44b0896b0d5a0f3c49681799dc2413a076c30712ea0c2c4b58961061e267c31186530c160bac4d886f10eea19fc2c3896b12c226c43778765053a03b4082823d0d5a0cac16f828b133a11c43af854f0a8e153454a807f125a05e403288088ebf190c3af85fa8c2f3bec4ce416382c6148430b49c59f1a31a24aec6230ece1dcc3b2900710f61bd44ae49bf937e318c0868b3e937f04240838b84937b3f7c0f484e7049126ee0d78d38936b0bc437ac6230dea3d524d9c19f1bc51bd637a89b181da08f478849ad88be3b924d5d04511dd26a68d18fe112db18948a9495f81ee0a5c18286b884af060c14d9005191234ec18c82571a8124e607b9087023124d607a811891e718a42a086489137226c6f08d45033a336a44dc89b19720694647489b833e06bc699481784723ae47d0854f0c523ff48ba428d81da0a3240acb85063220265ba8b55033a2d2231ac4e10c6a0a561258294900f00ac60648038032008c0818e108c63184c06d8631053a3bf2400cf270c911fee22f86488ff3189c23385430c911fd65c58b63043e2cc23f9cd47036634ba3cfd19f16ad1de6313845d1f7a1a3a3bbc62715be10b239ecd3117de085c6b3472f897a424c02f872189163e6238fc15502a6112c249900e8e3b04848ab803b02811c668bb8582858b14242eb857c85870b0c1628742811b052c04686e9a2aa02c21b6c39906d90376286834880db147c0d5804f042e0372013c10b004e01b2363c51d0a721cfc35b8219054d1b0601f873d0b3519f623087348cef3d74216461f80aa3dfc0cb807d01ee3d0225bc1ad096d14f688a809889931d1429d44b78a3e0d8c01584ff22d60a9c2ba906e896b143c06f40e18822038223cc137092911ce0e58f2e88df1c54361806c88531d043a291430d8201b2213c51f01b9106601b8d60882b445c29e43b18d8a23bc30e915108324112070c6c701c10eb6306824a86f3119c3158fb6869f00cc03d422981362242054c6330531026e7b280f31d9a0bac04d8efb01520cd44e889611e6a175479289af136e277c31186530b2219fc3bb871d1e9608a449b915913820d3c1e983b0866b0cd41d680a901e63b3479289c51e3a40a219ac33507ae0eb477b80e71eca0bac79a85d5084e0de420a89bf1352114424c8fee884f1a6c34b8f650baa3cd433783351dee03940798ecd01360bac4dc89e112c626cc32983cf0b22188c49c86e90cfd10567b285d51e6a0cd477b80e705d603cc766872100ee0de423c841486f311cc329895b134e188c1bc441587ae026c20a84290c4612dc4f18958882b0f5c3b784b508a21ddc4d6895f126a3d2c2c8822886f30f5c2c886770cfa11bc2134335866a02a48b889d51dee039c4e7849908a23d941758f350baa26ac4da86230ca613243b74335815245c44ea8ef70fee1fd407389cf093211441d689bd01b20f2c1f189c706f20cd420a871f1e0e3cd42ea89ab136a3d54264c69b13a50de607180e5012a0de21d6c0a91eca0eb4264830f13a9132605483ad1dee0fa407389cf0932115c1ac8f6505d619bc4e984c90c9a1dbc311830b13550eb61ac8f65075a0c3c264c46b13c21a5c77b80e501e63b3479a811900a20f3c84444b18d3620221e7ceb90a9e08e4314864311de45d21d6cef701ce11e40798ecd01363d9417587790e5e1bfc38c8f07075a11d423985d51e4a12c44f283cf12c512c679a84b113760afc4b244b19f2e0f3c4ac4479893220520e1c183038502a60798efb08f23b3405380a90ffe1ff42584479899203cc76680a7015211e434d8ef7100a201c77f447981e61c2c23584c91eca0bac06c80e70c3e11e43e987f9093211442ea87ef0ca63f3c3b7877307da0fa429f88010fe23f2c356871b8a9a3d6223cc46b0c3e02a40798ecd014e039c2648f6505d63bfc3fd8451093211e43b783cb07da0fa4401879f0fe5187e38d84c901e63b3405380a9097e187c3118e110fda3bfa40ac49d13b111e62ea84c90c9a11e2405c0e708c23bc238dc30b1ec9132638d8f6509920c3c404471b9eca) (q (ReplayFast.packedGroup 6 0x4512159c46706f9065e159801f003205740af81970efa0c1c057901c832f0acc0cb832f1052125c25785d520121efc3d880d90f7a1a6c32682e70e450ace03382b302be1e32159c067056605743d644a589563e5224bc659097a0ccc20481271f690e4e1878f628577057c3da42779b3a35c40fd8ca88467365c6b581fb1945065e04d87a682af367c6fa81f31d15043e15d8ffd0949019e191806707ae043c77d82ad065e0044274801f09c600640ab807b0bbe1e3c0cb878100d207ac05781950f0a028c1198b37165a2cac59783ff043217d459d41978bbe065c08780110032055c03d832300ce0f5c13b8efb055a13a400f84e303d61e1424b80a303320e4a2efc15f00cd125e31384ed00460c3414a4393803e006405784e909c635ec1ff85a917c62f5410c8c14832f043c13b806702ae189c3528197087219240af832307ae13a427183930a9e16a21c9c78f0022006403d84e309b6154c3c085e10bbe01a40ca80cd1135055e13b86a50c4e12f408784671c22055c0cbc0230032444c349830f0205055e13b86271f86410a033c2770c4e043c77d82ad002213a4276802309e2138c26d80190f2e1a941c9830f201e124c0ab824d00ce119c7e188430842065c7db8078832f119c409832f0662138c00c837d0aa21f2c0cb806516c22e8c1428b8280cf3bec13b86270646043c1c9830f0d4a403c249815710261e5c008801f003201ec4158067015e1f8405182ed1669055e00f801901fe02bc0ab43d19e6a01c21d5c19907a109de1918efb021e19fc15684e909da1bbc32f83ab0ffe09dc24b8fc5072509de0878efb0f2e0e4c1718fc51e6a12b4409883d10960a7411e861301b609da1d5c3d70d3634340af87870efa0eac7e284ad0f251bbe77d8847021e347233fc7a102be212229fc67f209a095412f914c87a32fd45fd827d17b1043e156802309da0f4413c824d08d63bec197801109d2136c414810f02fe18747d9865f05661eac29f8733215e1bba29fc2ad004613b413c824d0886191418d86ef047a2bba159c0f30a7d043e77d83d105661f643d782ad004613b413c824d0fd6043c0e9853f0dde08f413847eb9df60f443ec82ad004613b413c824d08d63e2c377823d0fd609c671187dd04e2469a3f5c01109b605fa3eece2304ce469a3ecc32f21511ebe197882909da11ac26d8ef10222074c30e82ad004613b413c824d04b21bbe3ff815d0f4d0ace197882909da11ac26d82b30896464a159c4e9214e138c1e886ef0b4a0cbc41482ad004613b413c824d08d63bec19184db0e1614fc18b865f0c3a191c221873305661eae17782f10f7d0ace27482ad003e07ac8ae87eb1b5238d41598e6c8e670ccc204813d826a04f229fc01f003214fa377c32f105213b426d86ad0c2f187432143d188d63bec156832309d21024198801f09c6006430b87d90e6620fc7a7862b0dde1ebc05681eb0b5e1f741ff87ab07ae0f423eec0770aa239423d5cb2314d62b043f5821f13191cce191801109d2008c00f84e30032204c1eb87dd00e205743d5917101e6038c2d29159015e1fac39947dd8022008c00f80190d5a05743d588171ded1f6677d82ad0fb2204c0088023003e00643ee47af8d5a3ae230bcefb055a185c3d788128c2f0ab430b47dd82ba3d943d547db8d4a11723ecc4ed004603dc31582948c2f0044011801f00321ebc0ae86170f551ebe276802309c6006407b862b032a42d23c8ccc51b9e07bc6bb47758d5a11ac3158eed1272257c795475f80ca2e72399c3ff1ed91bd619783330d6312bc1d2467fa09a4274129825d19c50c8e33f880f09b613b4191861d0e6620dc79a815d0f5d19fe3fb8323106a0044276802309b619fc3c880eb01b60a7441c861d0c2631aa33fc01f00323bec41b815d0f5e185e079853f815e3b32191c32f1052008c276853f04923be441b8323103e19fc3c8815b0f5e0c1c16c453f865e20a422f862b0c2e1ebc77c853e86473be441b87f71072117c191883b02ba1a6c3d786b1101e1bbe31586168d630cbc17886f510521e42191c02309da0ab412587f710720b8c33f845f097a189c7088323101e08f435887af061e389c17687d88d630cbc0118019028620a408143238c4e1a9427484e3061a444c19186490bc216a233fc32f095a41da30bc4bf01fe384229fc83702b61e42265c0a11321108e3018f1a883f146489040e38a7e038c076c09b02be21ca071c4cb0a7e1274076830706160c3c17580e300e225dc4d1869b0dea3e5c440877310161d947df899481c7132c29f830706161a7c071896707da0eac4b4880b08450eae24e91731f7d038e29f84cb0d3e1274183830f05d6185c20f880b01c625ec4b983ed0c9a2eda071c2eb061e0c1c265853f0d3e185c20f80f31d9a202c24e864f05c611ac38580d901ca038c7c5872300a226643ee87db004a0af405384750756262220fc69f093a221443b86531f2e188c17183ed0ee6419c3b7876508a23d247ea887d0c1e107a30bc15f0a7f132c77d80ed060e0c2c18782eb12d625d44cf899b0d3214fc25089931016258437a887e8a7f0bac265830f1df6267c076899b0d320c2c4b586230ece1dcc3b283071e6225d220fc87b083e21e2265c4cb1df626740af880b1105132e07689a1061e2694183830b05d6185c34e897912de265c329862308a2) (ReplayFast.packedGroup 6 0x59c0c0848b087a0d1c0008aa5087612241e48b6b158606dc15581c914a612342458489087e11ec218831d02320eac086885e85571234245843d21220c7478686951191059e0c08167055e0b0452981b506da2544499858f0b1a255c15585f315850db60c08167055e161c245843d068d0b060c08167055e161c0008aa5091610f402a90870a522b0c0db82c1068f0c7434a42c192a224cc2c689570bee2afc1d4902914cd0abe0008aa5087a10c415790870a521922157c005156e161c245843d0d1a10ec23d843114a606d4100895112662b142c689570be217b455f84c706fe0f4c1eb894882cf059c0008aa5033607240e58a53158600a427e851d230e1b5c39682af17562b42157c001154a072452981810b0e12342458489087a10fc23d84310232043418e86950756217a155c4fd02ce294c0149025230d08fe21e84310c9106062c38001154a122421d843d0862060455d831d047e0aac1e4423f83022aec18e8001154a123421e843f086208fc0a782ab96d6192211fc181157610c423d831d1ea22b443378005156e08fc2c8890f121a130c55f85f1103d08fe218847b063a3d44568843d0c16130c34e8abf11ae08362fa86488303161c0028ab7091a122c21f82eb0ce20b6c568815103020bd410688d30b12235c2f7881e841b0004552848908760f240e6c08521fd06062c384890876233c2c8858b11ee23ec2fb83c0825b1b4c37d82aa80c70d641b18365157a0d1c55f4005827229c4084813921760004552806314a604e45388167080e223c09681c910c606dc5618f77157a10440028acc825b059c0008aa500c6294c55781af10c607340c5881703fa2b12031c13914e2059c0008aa5080e10fc2188063036a042c08b8863111e06045668411157a062c0e58aaf007e0db4096418b887a10c4323418182ce10c409c843f00c6045c538810b036a218c0168001154a05c440b8ac5221a1b543898181016e299a0c0cac500c605ac24584890812103421d843100b60214012803f157a09cc55f87f30ada06045b58ac306fa0d8c445418188161024896416784c609a40c58ab6800b142c8a4400183020004002826304a2059c3d08ab705822aca002c00504fa2acc2058279047d04b60638abe800b001436986fb033e101c206812d054629c4082877a831704e45384005880e001427a850522922b32000c4070002141c2808abd069a2b12000c0010db61b4421e843f03020a640b38407000b4614018802d157a29c41a6881f02722ada000c43d087e060414c8167157609fc0cf8407000a1afc36780011ed6062c56184cf230a00c40148abd1eee294a000c19f080e00040259185230e294c2838ac31eee2af20f2c04f044206120b3c251224a2aca002cabb04fe067c246848b091211ec002818720fa08845298a67075643c2002c1e5156e2aec13f843d087e060414c819f091a122c244847b09a20abc55981670d6a00140c2820d05ea0bcc557831f0d1e0eac47a42af887a10fc0c08299224908fe206824883cb2aec13f843d087e060414c819f091a122c205840d05be098c16d824d15660abc0f2823f000a110241ac033081210340429102905709f43f64823903e2a5c0fc8a7c903f08040fa8ac48e1310c487045958a4241e43848594903717dc20043bb878202341dd48178a224522409c4d509ae169a407c3e907da288a404c40721a1114e00c801f0155104e2298412898b0f941f68a20877712ec21d83bb09290a2626288090512308c1358c7684b7096c8d38e2284e3005400d80aa84b7096c1384809898a0a24131826718590b3e1348c36859b0b3c166467f839219fa3ffc09f131d1fee0718f648fef17b42c047f3810a0ee402d80ae8fd700ac8b547e1860e409a38fc30f0e3d02a607b80a88fb30ba48cb427389fe09ca3e5c62723351efe356884c8d471a8c76747a1881a1e8219ec50706790b162ad82c48f2f0ccc3cb47bd9fb2019a049c093226d0d0e25583428f5f206c033418f981e063a2d1c5a322251eae25d88b08f4f229445447a1887e42da3cbd11d00cd1e4e34d91048f1f12847df433d80620cf23c6c15d02be23a404d88928f0f46344b0917102ba232a3c2c529039a421a3c0c6290a5210b2399c4d509c218a42a286ef8ff6187235ec4af095a1af233fc05520fd177e10c82231b05169670f82851c9d06f60de85a519ba06940d58cba837b06f43f981af036e34d20decc89190e06f464845a5833a068c4d94447850a33121d5c4bf092a10fc0a8432389ce135c30e42ff82da002c00f808f1d8904ae70681e70256054a0cbc0ff0a3504b608482a2816b111c89e40ad88d63e2a052c4092149028678f844b1d65019e77d819700ce208c0508ef3109102860cb812d0f6a0c8c274801f09c6006433785df05fe169405280a1015a29b460582fd10263d3c68640a589d2138c0cb82ff0cde16942ef812d0f6a019c4118323003e006418287e1016a02941d542ff8bbe065c033882305d219bc09687b5064613a400f84e300321ab417f83050fc202d42d78813033202945ec8183109a1f2a17fc1970bbe19bc09687b5064613a400f84e3003202b405087e10b5e0bfc60545df832e0c8c2c887e0875713b401184e30032204c12483aa825b3bec0cb806710460c1c096801f003202bc0a94197832e45f224bc6270d42))) (q (ReplayFast.packedGroup 6 0x5a40eb44179fca105a4c0cbef1e42359a282c3330a0920ae5f5882b178925e67918f98850b38646a082851c7d25de82c89ae92e73bd41ea437d80660df24b7c5770aea292a4b4d0c307f91b5e32786d692cf190c312861c92c73c0c76d462da14e469419545918b2218b2482ce631f3123d63568864915718ac8a948659ea6153c23588f310c906960d281bc90cb1dd447a482f8af23342416c1f71c2508fe287823e8ef72e9449e44758792019a106c865120a0834455877b147a3cd44f88efb147228ec24e869b1eca0bac7cb8f910ff603cc4b18a090ca620bc41680ad1dee0cd402882e31dfe0af47d6847514660f5c86449639df628e443289050baa057c455477b8ef62414432cefb02ba28e23bdd1711156083677d815f147105460a8844b041a0ca205ac3f701690c463bd886481ff0c4407f495f92be291c2c689a492bf162c84a40e981d20ba4183910a905709444154403897e092412291250c1a100a4aecb9d19ea06e4743495b98ca335c12e8e1a92af311c6f382611b9d25462a781d89287120416e4233846625440fa894292a3254467541e184a607820ddcd9d04262f7a0d2c1a512ae29840dd8de9033a352a0ddc19f137506966728cc3037606945a88a61192d25664ab8ce5198606ec5a8495792ae2e340d78b7c92af06d47d84951846607c465c49439b2e07bc6f6493da1aa24f487b8df4927b3fd40f88cc28c0b0cc419983c100cd127e302849f127a07c40ff8ca6927b32f40fc8c98893f181480082011c65104e24f8412927724ec66a8d8103de376a49dc93b1aca07ec64e493b83ea07c46584939990a321c0f88c8a924f249c69081ef1a61249e0fd81f51a35212e42590d711aa0bd448e41e190720784441c883183924961078d20921f35d40fe8dc8912732b44548cc29077224c41d47858f0a0a5a3c3c78710e523de01b8fec91eb11ac79580f71dda1ae48cc48698112425a425d0d711f120ee41d8cb087bb212c434439187ba0cdc1c841e783ce041c0848b6283cf2cf40868c348123079c7068091029d235e17882fd11bd234e01b81d311de190a467c037038e3b82464c8c9186a363c1308d769193232462082531afd23261368255186507ae0f5914102fd23064d58734916318ac7a68298915307bc0f98d14914b156c2eb8b5a90d321a465a489b95523382449cce1193a07cc66f4883907207cc615487da1c62712291cc610a4630ba43dc62b053121e603b855103bd21de8b1849490eb06ec66f486b90d621d4623825d1b9d21d61348251188921ae6589069183921a66fc81f71ad120fe12a8a8483c307840f7883e90cf09d462381ef18692186641886104d609b4617486198da09d467241eb89ae13647b381ea909321246ee484b909633e40f78da6909707cc80c443f909610fc62c484b84a2094c61248499bfa09546e84847806e3b8241fc83b04d230c441ec1f7189d20ee62a8d64907330fc61881fd183520de34f88c0906b230c0ae892c903f0c7484147f39e8e40ea3f5c8c502b205744318465126d1d6e824846501d51bae27086ea8e9b0b543ad82da8d77057449b419787da42b20aace3f19ce055413582691cde1ae463741559c7e339c1288e26820304043a640ffa02a03fc0aa81970c6a1aea347c6270d1d1e863d08925124e0bc449947a18f420bd4176893c8f4324ec17d89428ef7219c19b886a8e7312ac22f87348daf0afc2b986ff0ec619aa05acfc30a9a02d236ad05302211b4e0718f628d9f1b3c3698dd704a23302369c26b04aa32ba367cde71962097c6e746bf9ba6378412a8e048d6b10f42b28f288d2b2b6432140af811e02ba346c4bd097616aa0a5c4eb21e220d40a585648a1b452432043678a1a0d9c4c0844c8cb3117c226414d80b2053224dc69f0935163e82d858f11b918ce8c88cfd04a238da14ad0911811040632a86590c6603ec889852d032a005408082948d0f0bb446a45ad851211b412d456d9ce215b471845918caa195c789902e8b1f0bbc17989588adb0ad46cf452399ca094c669449b87c2126c7ea436d86da2d5a282c33100ce114c2d083c881530c34054911289a308f478044cf88163caa263c43908163d3223dc65508ba429c3e5866c8883124c23f845f1dae19242918738887f09a466440a981523adc774832901a219fc088440d801a01f2205c50b0c910db61b68d5287a73e7c6ac437f842e087c6ab436d8372322a1a3c40d1ee10b0637d86dc855f065400985ac8557156c76a418b8772178c34340638a5a0662000c00114fa018c0e9800114fa018c01b88ef0315018e0318ab48217445c29c406394a6000453e843f08620aac538811702160b04561803d055e018c477888b04da2b32160c001096a29f208cc43f08620462157c407087610c41be837f0732010a155c407081a10fc2188041023203aa11fc5190c8d00060008ab4839b13f40d1851f0a71059e36a87130a05018e2038062800b0d8c3f5400180022abc00281fb156d00060008aa502ce2b24296816b0816102421e8431039a156c27985091dd50736002881f156d06062ee855b0b51059e0c0816702860004552831d1576051c0e68a668303059c2c38001154a122421d843f086208fc0e58b6b0f0a299c1e48a53023206d4086886882cf161c0008aa5091210ec21e843102ce0f245b586490b0e) (q (ReplayFast.packedGroup 6 0x18e5ce80631cf1018674581f71b3e022402381e909d2137c26b816d162a2c645b581cb152a302412181950e76018433285f504250e7e1cf811a852b07240289029222a42c2023c295008e23dc3bd4295804e12bc14a4049882a201a023c049008d0da61ce8026808f3a2c0238df502ae3aac74686791cf213fc5ce8027071a12d474381bf00c745fc40391170c59011e5ce802706d237d41ce8046804f018c01383f50066026404283a70b1a3a021d3c3a720560fd467a8df5006629740f78d9e87eb40ac1fa43a9875216521faccf508523a1c27e895d07ea3a045ce8049162a2c6422d837b007e144c35e859b0aba160a22dc3650982013422d84c50bba39e4746851d0a721d0438783e3100d10a63fb804887eb01241d3c5f10b0101268158b9d1bea02e449e8e1d1811009e01380491a7e33d4745803314ba33ca024c027006601221b4ce8b1bea07f467a404d87c6203a013c02706d201321c0c19b1dc10da65ce8e8b0d9a3a1c01e8a5d0132367c0428c090702356410b84b7067719e473c421381763a02026c027007a012652e8156804f2e7403180270425011e0638e80804f33d45ce84cd1d1633d40fb8d9f0112159c7468501173a1304013835900923a0452e803b007e31e473c804d1d0e406c316874108521b44023804b221a30246ac918121fe3da4757404d94ba02242b385f506d20ff40498aa907921f64860404983ee367c1e5804901763022024c0890ace1b242b58fa70515009e74580890ace3a342ab8501005205842608b13162e009c7408a5d08020fec01d803f0b6217d41d38c791cf23a1c196858906c6147439f87410852134c39586d10e1e01240268593221a462419d86210ca209742289074804f02242b380271cf200fc52e402787ea3a3474585b707960e3c139894514461c542fc86c314ba009c01d8c788c5b16cc83d402783963564726804b004d16262d885f50bce3a1c746836320f513360da8e4c8833145420c446586ba0ce222dc51306910fd61b2835f1d0e037473c433784fe3daa14acb151632055c044811a80c71da403140bd839e07443164063817a1f6403140bd80c626ac195823907a60cdc14a80bd1812430413890911ab23b844bb8cf51c9a09ac128867c852b0a541e9c30506490a5646388f113c6060c5ce8d59016e0a5219bc60b06490c9e07b887a80d3235447882fb1239018e19b80690242018c7d584cd0952119421c845b07ea356c7664213818637d2031c069066e084c0314211806643a2031cf350b1237d419380e307a6367c0318ed120e217ec7468b810421018e60480631d99162611c85891c1a42446cf8d591322194c4ba860b12d60bc47384589962a2c646048ecd229610e4071805f0b11084e397806880c703f4109820f1d1a018c6ac421184223562397c1210e3e3e0c0a0803b1f0918b68bf8e86866f1da419b80688b1b02fc60445899ab2085c5548d9e8a0b14142c585888a0b29142c6899e866f0cdc1fe8e810a0a28fc1e68a428a0b0ff474083e5139d0cde19b8e81017e03146048b9d014e3cfa19bcf15066e14141e88a13149e274445b45059e2a048419b8f350c5a1cbc73889bb0a091cbe071858b1d1a0ee4604814f01fa018c6ac82171766367a316c9d31c9914164ba82f112d50d1650b8a0105da267a19bcf351dee02b45b4809b1c9a0cac718825104aa33d474781cf21b101a619b89c5068a3bec4258e71062e3f6c3df88f500d10d1677d884b1ce20c5c7ed88f50656279442c43379df6271419b8505068a189c3df8f0b00d341b403f8b9d02b201a4453434590ca44e4235862d0e5e05a487a87c8866f271428287b313aa18b442c89070c4e1d7c2a78ccf04723e6c832890108be0d1419b89148ebf231c4f1875e93cb08e403f8e4d021a2e724ead1130b42235448680b113a9278e46388f111aa42147ab40bd828e39c405e809f0c1637d24eac0a31811274e45d8a01053a277a4e8c9b513b50f4e102820904160f4a06ac0d50929273e1fe8a3507b23a024e3c4a30cd127163b489ab8b02220c74548af9c9a33d487a81b50cfe2e72441c8af149a15d4520483d89b22e1a41cc883107207bc41e498b80663e22457c5730aee28fa2c4c5891315211e4238ee10082044233ece8f14b638c2230c4610cf226ac33e46358c6a22f42bb88ac8c6b15cc2ba88ae8a37146c31a819492bf257c45e478581ee18ac7d2918b0f0a3d4a265c09f099526ee17a82fb13cd20be18e8dda87a73a341e98c088ca7078c4f38183127d122641783a4857b194c15e438b89120e2a074c5d501d1133e31584ce936716f44d945d9835a45b2155c5d90555131e22584c684e700ac13947cb8d4a1f2a2ccc59d0b32168403384f28c3f00cc30f477789c24652189cb1d163504be189812e885300b421446c7835a1b1a23ec6a10eed0ece22283b2857b0bc415e438b88fa0e2a1d8c519076126ce10f8eb4811b124404649ad88aa43e24d4cd3d17e6089471649a3875208942ca410f8cf2043a320c5ef1bd511d6198833308e9186e22f861b0a8e19024cec5e71d012666203834309563b1c8c749978c523ca47638ec2932b0a4c32e8ec71e5244424a9c0711336060c4a9494f930e27cc0c1894e93270f0c03345a58b4a35224c8ca1703c6267a4c7c6030af90cde19b8e78931b0fa4518498982d6) (ReplayFast.packedGroup 6 0x15ac0ae88c2841727b40ca84d509c20f0447940af9e6a06448a5837f01c502b611c81070bf227b4042838f0c96026479a8121015a003401d90910e5e050405789bf04162d3c21b82b30432068c64f420b841621ba057c0e3206e30440578b4f0ce22594122897b22b625c22b5c2b3086e06ac0d688148aaf301428ecbc703ee2f7a28acb651732087c59944ff84322d5a21bcced172a06846a943c9880e1962121c3c90486355c10a8d9c8793364c73682191a990f0622f861680bf1c8425e8e210d2610dc02f438fa1620fcc8c142b39aa6322c0db8d408487088c10e8d20815f39a46a681ad171d023e013832b020e17e452e800d006600fc7e680931552139c4f6808f0c963dd41e482b307f5023e79a830704920b6202ec0931c1a023c057805900ba0f043ae80b0820f17d42d881071d1239f467782431b36156411c89ed2102355410c838f13da39f474485150c963cd4090872f01c60b6c73584c30ce20d121c7cc051346067c7234243820e33bc2fa8e7d1d1216c40448a5d13da00cc5cb823904863f3455480931aaa155405781a113463012083c5f5020e08e429989ed0a9a037429c838f0a82065428084650c960dfc4be83e9130d119679a84c3129d041e27f85f50b62022452e89ed007600cc01f823904863f3455480930aaa433c057854d020d0c466a88b5701762f4a083c3c5024e11940838311071e155c28e8c0701762e6228ec223044a2ff45e38b33060e0684088884e862333a473b8b9117fe06844d140af815e02ac1e084490eb9041e5828ceb1ce62e4c63988090342041c088831088cb35445ab8d4f08ca0d7c5108a250d36289a27fc54d09fd0dfe1bf8d571a42087c5e944ffa2f613fa1bfc56b06fe086460344ff8bea181427f80dd091e147428a83c50a6614e41c785570ad608640fb8cf08ad736741128bde8aaf26141eb89868a7333a40fb8d948a67365c0fb8cea8a3b17d430284ff0a82153c4f681950a0114564f6848f08fe40a404280ab0782112438e45139cfe08946004501991607dc69044ff8ad22ec432d85471e1108364b7820c89a7147c29b44cda0be109a264c04f084d06ce30c8ed6834f07cc6c0419d836606740d38cec8367322c0d98d5288cb35441c78d4e85fb0bc417e88fa82fb05f476f84d509ae3aec2d7445b8e66190a21ac2811f4110a626c86948833135c06f441589aa037a1fac7711d9908263068246840b08245ef820517a50826104892481832f1c5f9825d177d02e605c80c0879f262c0ef4037806e29521d4d08b13410e9e21a84370a663eea1cfc6431f32189c32a86ee870301f403f846b1eb50da61408642867739247238d4117ee390c2ab89a2859b00f47c242138d362532105c86d0d3621c2061c0c3079d06ee0dd820b0412301a0e6ceff1f39030659980c1172506fe0e68b4b037e33b20e6c1b303622e520bdceff00f1058628380310672445c0e640c78a5e066205ecded01762fba05cc0c701723002023c16d1d8e458a014c0b717dd009e023802902c205ec20c8515173a1b347438027033606b40be8d59001241fa013c04702c205ec0138419173a0e341d086cd209639e474381c5017a13ec4038d590e26147c264417b8052011c45781610052011c0138213173a0b346cf867f1ab233d419d8c09058a3a1c28f817b22ce02ca19dc55b0bba43c4192830f102615f2109c213018a3a02166cba502c1084e1b481618052011c0138e8b04263a1c0b08cf5059a34fc5ce42cd82c233d41c682cd1ab20e0419d8e8087033aac6cf838d073239e4002821706d6302219dc5d90e821c3c403833a86d7179c1dc8f43182e40a407e8f24859b07148358c090176267411d42138052011c74586cd19ea05867558cf280c7072c11d4029808e009c746802900c610645ce81611d0e084c6ac81ad0a3a2e741c6839d07423a0473c917f0b7a13ec085c10b100d084e023802900c607148254161808e1b34031c0291d1a009c67a80631d0e05846ac839d074205ec7408e790e2616f41ae8745039905ee27e838d073a0e847408e79006211920b0ce8d00c63a1c28e8cf509fa00a40238027071a05846cf839d07423a0473c85bd00620d7419c870d0e261cac3a289b30a72302414a895c82c32e94014406399ea00a47468047004e0e342f681611ab2018c8d0839d07423a0473c817b173a075411d417b8a0e00c40d0804b06be45a483941618a1217b458a8b1916d6072c2948c09073a3a0405d8b9d06d629847bf80f70cc9018e02380290bda158478d4029808e009c745802900c6367c0fb86d880c72c5458c808900c312bc08d40299d1a3a2c0238027071a2e7401480611b3e00f43668e8709ee16cc0b0838100c505863668e871dbe0e640e28e811ab20d943634061973a3a2c0238027071a05ec6ac80611d0e13dc0d68063162a2c6416640618d9a011a014cb9d1d1a3a2c013838d162a2c6467a850103ee367c0308d59034200a474382cd00c500a6746852103423a2c0fb8d9f005214042ab802704263024112826f20f21b6c0b08e7907323a042db83a882c31c3c745850102c2155c1c6832d067a1c9c20786110bfe3c647474213804e2c6458a82cd0126084c35842cd81120e7a109c0931c1a0e6c166832480c33a2c67a81f71b3e02242808b9d1d1a009c1c68b1516320184743895d073e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6445d406d8656023c01a823b02163aac083831103b60c9411d86431d560f4c05785950d1a066c04a84af00da155c8c190dd02960e1409087d9061e0d4c409870905660a4a036c51f0a6e1cfc35b804f00da3dac13c827d1af23f843048ed902810c46195810b006a08ec0ea81e99d560626120836b03d1042e195808f006a08ec0cd8027012a12bc085816d1f9a024c5548ecb09ae13a409390cf0e120ea428687d903aa1544192816d060a0b240388189029a02c425d899515562bcc13e8aec831326a43d583ff062209f419d410b8656023c01a823b0336009c08383db06d202bc2ca851f0a6e0f4c0ed873f0d6e042c11d86430336025404b8027086e189c853830f199e437403d837f008a062221bc095012e12bc1d4837f2306014486e911507a2048418390231ef609f405286b901363bfc8af882486d30c94013808f065600d411d83d303aa15ac0838095095e04341b48ef322263e6403884930caa09f40a090631af2331c0fb8e2a86d309040a682d7116e447c45f40c7818e0da2213cb0d0b6a2c421edcac715190da674185b51d09023e047832b06bf1b341b440c78b761714744408f87b600d4200808f06be27b41bc80c7199d0f6e1958035011e0d7c0e581c907b6190c8bc85131f9a297426b84e700760dbe850861c86bf0cac01a823a86b33d1c3c242cfa1223cd487f4243925a1a7c498410b8fb6090c1d4408f806a009c195808f006645ec8be89ed0476297404c812503360754083808501160f4c057810b0b2a147c1af846308020ff41b789690c920d6425d843d0c52189c29d85a70e7e1d042b286b70da204ec0c48c71059e05d421b435f815e16547ba810703360fcc05683c3143e109c667837f0d160efa047c027006a0cac11d81db0aa2100406e8497011e3aac1f9856b086a0d7c2624497a2fa45ec19580350476076c2a285510802152c01385131d56024c02e8979078a0ea450f84968a2710040f444c9986e308c0fb8c7487a7360472381f719a909062b58213816e155a0f4c3f3018a15aa0e0c52b078505f66a88d97043239fa0bcc3eb098905860b0879f1a8105860b081a1233e33520b0cb4b033e2e12085c04b009e15ac7d48556815b02b473e85c51cf502b62e585cf1d05023e0478e7f0b6a39f2047c5c10b963a2201ac035011e02b41fb832b0472042c2fc8fdb212500d6047832b0472025c770808f015a0fdc04a80350ace162201ac08f015a0fdc37a832b0472009c04a83f3021605842d790dd204600d426181a30f91058604780950a2602b41fb85b682171534056c32b0472023c04b8ee1011e0cac11c80ad0216058455483d30481058604a80970472431428981610bce41ac2644161815e08e42fc83f10732119421a855706c6070449480a3128d042e0478095012e0cac11c80ad218a144c0b584af0bea17842948b6b152a1bd426481e901262aa427383a5024e0c143ac8e25133205e45888a69044e2bfa056c32b0472023c04b8ee102c20cac11c808f012a042c2f085e71d56168405783f30aaa02b4289836512920f5c4a34161865608e40478097095e05840be832b02c23aac2f385e10472009c047809507e602bc1098555a16216ba109c0ad0a260d944a48213129505861958239011e025c770810b8656023c11c8095012e16c42aa85f90732042c03e807f21620114414816103d2135c273861682c3041c1bf80af0b2a068c213410b871a144c085861100c22ab45468b0302c22c22308caab15162c04583816186c605822aac239012e12bc2d885f50aaa01fc858861101262aa41d28e250eb118462d783f28aab025404b84af0a2616dc0f4809315523b2c02e8555074a049c3ac8809155a426c5888b05134629a22dbc0c507e5042e1c680ad0216144a1edcf7507b5164e13e8d78859f041c2ab8437042e0b3a2c4c54d0bf114e6057843500930d8c02444ff96ca13fc5cc450d8c920acc2218996856710f4286410b815e041c21a85950a3e0d8c08541a38566068c722819f19d9144e52c8a5700c215aa264c3f30176155a24bc5131aa1119602d9028886b14e473a43bf8b12125a047c08f086a05dc047c0270656023c11c89ed20fe179c75582390bc216c42db83f3077e00cc04c80850b5d0efe08383f313da132414583bf0c9644f423283df07c62522264c107015e16542ab8593099116de75581a3015d16be05f85568b2b13dc27e8cee815f02bc7414593820e155c10b80bb16c9163673d8ceb03722e4a2c4c58917a608545ef45898442086c690456b96962e5c0fb8b648a671404663825318451406128826918ad125e5fe8d4d042e364a21bcc9f1916085c5e341a383460aca1f9c5331cf907061f98ced1696070466a43f387e606d40db8b9487e739140dc8b8487833a146cc821f18050db66c98ce703ee39aa0d1c1ab03463352047c08f065605ee01e82391dc100d6028803502f502b6056836c848306440c980132131082e75e8e630d2106b624b8904820f14046aa40af99da07dc6cc40ad886e068c0d68b4a811f023c013832b020e45f48bd89ed047202b4057820b22261f6c7cc90a703221fe41a7856b109d082e08385f913da08e405680af0aae082c019807900fa3d4c1f98191064a0dfc18b860b071e1a6c0ae8240871f1ffc46c420b820e27b411c80ad015e082c1bf83250c16) (q (ReplayFast.packedGroup 6 0x23a085c5b102150f6e2a2845a879f098c28043c1863620ba1c5c483071500de0e38036836718940d943bb887a265a0a8c6ad02a10ea617286d6874f1214220438988861ad21bfc26b10cd0df6352847a86e3072430f43658c521dda1a7c92712710c4e50e869d1431001e34b8006857f360c0868b6685670a7c1168cb11aca1ca444d426f895e029477742439ca60c4c0cf8cfc825704ac6c1423f8d3e1a6c50d42319a8632340da8b58835b1a845d981ac8383047c0e0421d8ae608c2109c4af05261d42105c577094619aa0cbc69f032d03be177811f013e03bc15f41e98eda0fa47f14197893a065c7fc41cb83c608b48288d65033e346a0e0c2f3057d06ee709819d91523722077c6cb01dd06565d9820a80bf1a6402f41898ae615dc4844181830200641a74181869e084c004801700a20fd2080c7711d5d02e611f80de815f02dc5fc40ad8272044204ecab1203902363a7910080bf15c44e340558942105a024c0c51795009e0038026806b0b04151402980aa399a003c32b0092001c01a802916d607347ba85f10bba119488c83890b05015673f821d1b2d01260038029065600d441e8b6b00b6190c0e68ed509be066431586ee805300a4003832b0392421c2978055210206240564029811a00a40038035013a02bc2f885ed0092017c82590a7061e02e442740498bda17c42d8837d174a412c05c81010a2a01244f68195017b13540ce40b98b1a031405f8b32815f0274014823a813b023423a8029000e05ac01a809d015e017c56f80bd174a06ec0f440af81722e942f581bb017a040204ec08d08ea00a40038035013a02bc7cc81bb056602f40e0409d813a013a046c029000e14b40ca8019212600d42ad816b039617740468180839700d41b28029000e14b40ca8019212600d42ad816b0b5202362d381cd0b4500a60148239000e00d40e6837108ea05ac0e591090119072e1b880070052072c0cd8035009e1604137851507820e74121804886fb300c5ca80bb1cf50dc601a855b0052177412040bda09602f21b4ceb91e160f3a1b2c5db01710c4601980ca85af0e7420042b382d614a428485430aa5067626f858280930e341d080490339090e12185bb1cfd067673b8bff043e365204ecba5037502360e68978800f00d400382d706ca1684046809d0af60a2a04ec2d7000e0d942d0808d006a176c0588fdd0f5e16742ad8f231e76403a046c007006a0d942eb85dd011a067416b8ba50b42176c2d8814b062224b449583d7180239ec6758d51013a0aca188c03506ca001c2ee808d06210d9601a80070ab60902069c0d304890b5e16b8035000e204c098433d80fe43a4233803906ed0cee3e787d10d361f22188c5d703b10b5e01a80070bba0caa159c4fd09990abe1988333132509be2b08241839a15f2109c0131fad081634c89de834700cc1c0417d81123cfa003c007174a00d20a6c42d199e01ea065c54f0a9a01f2046d02b0069001e01a902b0656001c10280351f320734259408389862102027c3a9009e1a7489d404f933e1a7c4d240078346081401a80070b02084c1ce80350b020e8c1cb8085039a15f42ae855103aa0c940a6808d07760b5c05884bf01c6108c0be84ff15e604343d34007840a00d40e68007073a0902003c1a3040a0dfc0cd8035055e0e8438880070752090c1ec83eb0aa225fa003c37f06e235446758d971cfe30047398e430a42156483c804f01060cb401885070db609bc2cb8727000e09440b285ff019638a4156824a855f00d41028580852b154401f837c8487173c2e08e84848315fc2af89688427076c7ba91192305081611c81a283d30c3c41a41a383460caa0e6c51118bd0706121892e834708ec0d181cd006607041bf90b12306021429e41c1806a17c40e041cd834600d42f881cd038318142f686430a2207020e6c17d018a13fa0e0c7c102020e9c7cd41a38656068c11d41bf812a07320d1c32b006a17b40d1419d833a34c482f8dee837706ec4c040bd837e32cc5bb81b91bdd02e605c80bd16ed06267a987810331030e2c98d8080530fe4061802880af014c02b414b840a1cf2083c0930b563aa455881c0820324b4498869b1265031e03d81da81670c3408040af9de607b4889852d055d02b6324846700fd023e33f9113210901b675590cf1551018e0ae885a806b0cac1af8035004e0cac03680ad011e3aac031408f8656023c0368095016619fc05782408167009c195803500da02b4031c063018d02b6036816b011e02542578035065602b47e6809315523b2c11d84d709d2049c38481cb0a1902b6036832b015a19fc0f440afa1fe3cd47cf40ad80da05ac0478095012e12bc19580ad1efe0a5402a8475024a3bfc0a040ad80da023c1c68035065615ac11d819b039614e40578f7507321d541f9913d08ca0d9451585570146260a036c08f012a12bc013806d015a3aac5548ecb084e049c7698b0b0b6a2c3a056c06d0656023c01a823b0336009c04b838d06e2041c0a583d30312075405780ad0c86165428f85c507320dac6778d9b180a10d40598083009e0cb401886db0da21c3c0039185067a032c1348251081e132471580eb23163f820c4c32b0312052e1928027011e0cac01a823b00da031c1e981d50ad602540868213029a0b5c0858f99061e195c32a913308a62b62085c8371172) (ReplayFast.packedGroup 6 0xccc16a840f09d605a426e800708120a1416c832f0ada331c0fb82831af90a16008816d02de0b5427784eb02d20084007801d02d613741988155031e203413d8284881302ac0b6816f06660b54207800702d2102449e440f85ce0b84413440982da05a424f84dd09d6100e356857c866702ac275816d02d213742018409093e15f4356816d02d2127c26e84eb0b060e741198333127a0b9c26188448813100c05584ef02d213740b7831d0666096c17382e10c3a21144138e250fb21e740ad87ba880702ac277816909ba05bc201825b0c3a0c74824440389d605b40b484dd093e1c642be43c990420fb441243b983f23332199c16d02d205bc0038cf51c62367c12881ef082d0cc60b6816f05aa05ac7138d791a7a08543eb432f85b202ac170816d02de0b540b482b502a90b6605582e102da05a40b78d79193e09446c042bd8ae635f2055c0ab0fa50aee24f831d0a8502ae05582bb0fde0c1c79e42bb857a0aea055c01d002e1e94055809f057a0474275816d02d21374402857d0ae62f3215ec80502d200740b780170fa608bc15e87ef1e7a0c1418387ed0f4a02ac04f82d903061f0c11c882b17d90b660b6816902d62f445e981f517810af63e9822f02da05a40b582e503c6348464f8d6704721f0c0cf8d8085771f4c0f1811d100a13ac0b684dd0e09016e00881990026016c1fa42af93c208144ee4193800e46b208ec78d1df6276a081c09b02ba23a2052c01102da3f42033c0071ce1008e672841703ea364200fcf550ee61c0417882e1047a007c15c811d03c61b4a00fc2e10579006618390368023008c00c8efb09d213b4008801f0cbe019c2fa823b088215447e284af0801019e30285e1081d007e008802300323bec204833309d213b427884e309b6189c352801f0afa08ec66782af0e3e0c3c26487db0772064c15d8831009a1084750401f8bea1eba008c2af0022189c352880080230abc09080110046019c25d801f014a12bc04c402380323bcc8be8333095e0ba4011810308c23cd4183840305b10aee3cd815f1085040e00c917d095e040c11d42af9df6102468682bb0ef9040e033832f06623aec2ee91188033004400f8099055e3bec204806709760cbc27484ed095e3aec00c86a50206197c0528fc502663e5422641039e6e0ba40938023003e040c18380a082070ba40938019065e12bc204802302061ce485e410380ce12ec31e86371005006600c8ef30fc2155200cc2af095e019c25d80110046007c26d8019212e040c052813702fe127a081c4af065e0ccc15783a50772006401180671d763bec20484bb0662189c194830d02060f24226cd0d08990ee603384bb0242029438f830f07721f6a157c067097613a4198801f09b600642c1857d095e3f0435682af015604843f080a488c308e4220444d8022008c00f80190f621ed43dc900d0f5a11440cb41578aa6055c6ba81f91c250fc609c853e855f019c3de83f1055d102623086a522fa1184198846b00ce12ec204855501e6113431b809b09da019c25d8f4f0046092400884db1dee05fc09c825a88c345f403384bb002213a42048331003e138c26d84610aaa155c28085a72232018477b817f0272127a280d17d00ce0fc437a806722fa0fc4302846b065e136c16288290a01155e03384bb22fa11842aa8557081e0e6c7b28121060e02922abc06707e218142ee86f48aab019c22083f10f2d118619784ed09b620a4851441b870e180c1d2437b8d4a02a20f6c0f70c562de40f68077218d0d4603b81df0cf2118480d8eb122360dec1a8841b229d154e0ab81f103fe3722269c1ab09a5150e71785431a2a07e4656454383ea08046e4453d81ce404229dc53b190a087c5e0453b844a08645e1453983f22f0a297c22d196a326410a8c8683cf079c30081f9137d14ae554849e8a4f19e44604453834a42144ac41bd88a606f21e7c67b079e09941278c1e86cb027c84f4193865e019c1dc83a482f31e040c9404d809a05e21acc46b06b10b6e09382da82f305e451683df147d0b8e4ed8a4905c6284a14cc6ad004d07b6315846b01ee3d1c5bc829906ca421a089cff702be018a03fc1131e09010e2a8915910f201dc021901a80d7066c14f806b030601fc5aa81ed212642443fa45259a962d840da8c968a430574475451982ba237228ac5c71bdd144e12d8b69051114362a2912e8a03259c32444ff80de24d21c1c62308ae0e0a27ec62908ce44aa1a2c34505e20bd44b54483890623e4241897505f2279a270c19f16a112c66878e5d036a2ee2085c10b116d081610289da868312c434c8a168227039c1a08112899b057c45044c98d4a3e0a262c15f113112c611f8a1288eb22440ae885288b7116c0af847488b7116c45c42e38c9e0b8a089c1130249128e0ae88de892f2da48058244890b057447e443787c610da171c2e31359120e24188f105e625aa241c2ef0d0d11ee0af88a28323064c0c884e10df911d60ac891a88cb3a9c804445b82ba2172229d08514a1110622987bc881b092412d41178d723b8c08b8015081910de1f68908884f109c491869d123d10d6475869b1de623b2213c69f0d36248220bc3c11c99103e27184e90b4e18121fcc58b0a4d0c56258880480133e842a7823922ea14640bf88d3001206646bd40a1937a1d3204ec31501420274292408f8392))) (q (ReplayFast.packedGroup 6 0x2582069c2e9155101f62c080ab023a40f40e5806d00fa0c6c77d82df05d204e409b813f01a640f412c80891dba05f48b18b43075611d212cc011001e20e40848891111a2254444815d0936214c228902d111d034e09f813905d20c6c03680ab023a40f42c0809b022200cc52e8f8507ba08dc5718d6f17e2081c0a38dd5056a237a03ecd15164e2ca470981ef00fa3722036c1cb0156047481e858104b2097418f83191d360ba409c8c81021201b47b28eaf1e6a221c069833080db01b410d8dc884bb0c7c2c080ab023a40f412c8b29164e072c03e8dc9063e0c6474d82e902723204084821b1eca3cd4443889705e2222210dc9ed0c9630640a3821b11950966008831f0632072c055811d207a16040078efb03b204e412e868f06fa1fe412c889084bb0044055813903b20c7c18c81cb023a40f42c0800f0d3e1a3c1be88950ff209667b78b4284630bb44d741e19de607620e5c0110156160408e903d03960c7c73081d90632003c77d806d03c2130c3478e570ff210020f0cd8b1de641520eccefb055d072e81e8af915ee01f441d40ab85d202aa0ddc0710aea15cc4fb410ba246042a055c0ab03763f1c12241bb837602ac0e58fc7063e0c641258ee309b218bc4588ccf08e6190a0e5c23b037704e40dd81d90b0220e41348ce0837707642c081cb1076072c09f81390156160477d831f1512337c6108ce51106130c66d8401040e00cc8b281110375072e09f8139015616040e5823103c230ac1368d131f8e3b8a118c1110066081a106c26d1955081e1a380990b36006c1d641e19df6078444141cb8866111454c8a6f022a072a0ecc0ab1762139c163800d14b9072e0848634837718d406d820c815702ac2c081bb0b0202ac0e58319027207641038c1b183e309461582b5045b42fc5068573141d081e34b85811df63e3444184c318b610041ba81e182be18d20ecc1d904ba09a47c681f71aed076643e81f7186a094461941cb83760c7c16c41bb9a5a20ec1298258834b109c0ad9122833b2a44549849482d71254384843d08164522055c3f11dba04dc09f8bb109ae139c2b4861d0e1240cc52e4083923e15d4485407d85d2012676e8089026e04fc43b4021809200841e683d7147d01261ec83e507da28d2010ca4307c628da00ec1f5016e012200bc3cf0a65003e275801709ba100c00884eb004202ac00b800f003a1374277831b031e0c7c0b6816902de20ec69683dd04f604e40f087ec802f00440558efb09de13ac0b48021001e00740b584dd002e020c3fe8805033a0c640c787ed034a0c5434f811d1de6189c11c87ef1f861f0c3e9807d03060bb411841a58022020c275802101560674007801d09ba13bc18c818f0fda05b417487ef0dda1f4a0cec083033a1f0c77d87fd02da05a40b581cb034a0c5477981ba839705b40b4816b181e0c140ddc7d303961fba0cecefb01061ff4402849d09d605b40b4816b09ba076429a854f0aa204742be87f10d3e15cc0ce83e68107081c0dd808301560ba40b4816b03b23bec277816d001e13740b7813f027214fc8a8854f0aa21d841cc83a118b634b411e83c8840f06ec04180ab1df613ac0b6816902d613740b7822d040e05cc29787df05d21f5c11e8d2d19a6160c1ce84c31995081e11681bb010602ac3e08207047a0ba43e3422d8376020c055822d0f8208bc77d87c9010613bc0b484dd02de3764367886b0676187420e830f0f46056c414877e845b13ac0b6816902d613740b78173053629ec41d879119622a1c2c1823d045a0b0c3eb41bb810613bc275816d02d2139426e828303760a1440c87cf060a05cc3f29051104d0a160dd828301063bec0b6816902d60a1440887c502e6069434d881d06121f54828880c850b06ec055828301063bec0b6816901660c142a4832f06760a140b98cb105421e0c828878a865f05a40b782d98272148a142c33b045a1f7c34d87e88377020c0dd816b02d207644c4800f002e15442a4807a837705a4041816b03b23bec27584dd0a9e15f40dd4283810605a40b58283181e25440b6816902d61f140b9852f0fa90a0e0418efb09d613742be8c0f0375096609c8838837705b40b48819050a01c42b981ba810702ac041801109d6008418c800f003a1374277818f1df6204412c8f6502be1e22041c4dd09de0a0c30e80ab06323bec0b4816f05b2020c291832f04721f240af80e70efd0cbe055831902d208ac0b780830c661374141914909de1874275857d06620ccc2b987e3065e13447dc8824866705bc04181690a46137414184ef0c3a3bec422815f01ce1e72198ce3d04f63982041c0ab06320b6426e84ef0506187422f91491df60cc4324808306761f3c3e4845d0d3e17843e6408389ba13bc141861d08be02ac8a48319066219242758efb047207542be910f01060a743cc87950d3e1e72041cefb02d2003c00e816b02de169404c8139094a0e6462d85cb01050cbe00884eb0042003c00e84dd09de063c199832f05d21f9c57a433382d205bc19782e902721f9c21f43318886189c197c4ef09d60ba409c84ad214204dc32f86c085b305a40b5816f02e60a6c66b844719110a0e14180aa850b2044038869f10310a0e0b4816f07e109663d4815d102102ae27781690042003c26e816f01560a0c14290490eb6187412c42858d5e0a0e055816d02de) (q (ReplayFast.packedGroup 6 0x26ba016c02d05d21ca2017c43d08861d0a016d02b00be0e841ce83a3016a0c6c09e800f005a3b5478d857d09ea04e486f802f0063025404b8100805f017c1c680d5005e31247008cb71bfe377c1348109036e04b48c4402f80623074658802f198100c601880e102ce3814625837f0439059e070816718a2382c134820682cf00c41bf8207043a3132070c0311df6311c6f3837f082223944eb815b01c1035602f838d047e09640f7825d02ce363c6c4837f01a9059e0f781af02ce30f4620837f040d059e0188269040e05d40b38dc084bb00c461d8d871b7609d410e425980be0e340648d09185200bc66d423f847e34046138d0319b233fc2e8826d023908fe0f78d85187236bc6d6826901ab174408e402da056017c1d08397073a0e8c05a831b027a20f42ae823f05d2135c1c68efb026e04e41d59151005a106c06a800115b642ec56982b510a900b65398a8315aa2b745728275005a087211fc55d0ab6135c815805f07420e5c1ce83a3027a0e3441e82e9026e04e48a8823f04b207bc5678ac115960dfc2e1811c84b329bc54f8a8f151200be017826d043908fe02f841b01aa000429f81ef023a06742e18a9a816b20f402f80b50a22449c25583a10272454210dc13910c102d602f821b205602d41c683a1174a04e46c88cad1b9a36cc4308c4318f6087608480e0843740ac09e80b500be0ba409b813910c20ca408e821d04362a9c551421d95ce07bc550421b873a0e8c3a1898f084614c43448e071a2e07bc70a42078a0e00c40db835d1f5e461a09ec05f072e0e8c09e883d224e0c7c0e684b3026e080c0e68207131d0406008810083b33d748a940e181c2140a09ec05f074204e425241358d32246a05ac1390d2e073405a805f0afa0e840e540b58d2e07342be855f0aba02d40ec805f04060ba406a8135205614fa011c023047e0c4a09ac697040607342be855f0aba017c257813d026a081e384843d0c890356257834701a9080e21984430c89064e2928193035213820c9cb8d0342339200ec01d11ea1ab423588f300123f9c09c81111eba42ec0198fc3070105e67f4815d00d7057c429401d80221ab4195801d02f20c5c313806b085a003c8d2406b80d61ab4195801d02f20c5c77d88550c4e1ab410385e1085905e6356832b1df600743df8f1701c6064c0bc821b0bba2ecc2a1821d000e0b9c04d419381c61ab41958efb0456078c03580f30122064c170809a80d71ab41958efb00d6080c0af82e104af0b9444a4179928227ac50a8a1d099a05e477b833516d2095a10dcefb05320b9c172821b1e2e2aa404d821d8d5a0cac77d801d05d601ac24e847b0d3619342a1856f0bda190c30786630ec63c1c7cb84c484371ab4195801d062e1a8c42a82078022003c23e40b580223cb42be84eb0ab625e2035c60b003a08e4101806b016a15342338f9b062d080e18e8319004d02d611c860b003a0c7403580b5063a3c2c22584670a9a08e44f68ecd1ebe3b0481440b5816a01ae03590db117102d62a680b51e163dd422583f7067a3b32035c20305ca279c49f806b140d080e4ff895500d628ba00ec319060a0c2c40f801d1df6001c0d2c85505ca116a011c3411429007600e8305103e0c2c18e831904562aa42a18023034a32b411d85f10bda1aac6e181b7109d069618e8319060a2aa42a1801d103e0c2c11d85f10d5621540f182070c1500761828aa9003a129c18e83790472207c185830d063221540d280950a8607342be82d7072e156c37483c50406081c01381e305ca372c0af895e840f05748654203863a182c7fd8ff703c6162c6e541a58216001c0d2815905ca246a00ec31d06f20c1440f830b061a0c6455482390b02150c0d289ed1ede3bec325804d0802001c4418db7003a2eb202fc06d00be086c0c4c011001e037c0bb84d70851017e09c8203043a0c6c174822d1df6220c103821b00be01b412c85851e6a020c0ad86350222233c19340838312020a12cc8c903e6212482b82b5188a09b46eb421d80da10641748bb0840f086c18f820700d9086e140806c840f1b34321420380da0a0410141cb89ce0dba03ec07d0396387c1308e5e840701b409c82e900be16041018af91cbe31a401e813f04c2081c70f420382720ba402f806d0b02072c10d826d14ee080a10dc2e900da16045928203807a04fc10341cb80fa09b41298e3a80fb31fc62e825518d1017e08e903d00da160406f8177007a0a0426b84d900fa017c18c831f1d363f347c28dc9026e054c10d405f802201b40bb828101be135c26c800f0d2a017c81f806d02ee0a0406f84d709b201f4287811d207a05c416f86a50396272c10e87310dca080a10ec11d07c23bec799904708ee270c22c89d906a222520e5d03f00da05dc14080df09ae136403e811d207a05c416f81cb139a19a43b586e7040708dc10141cb823a0f8403681770502037c01e903d0b023bec1748137027e14c40e581e1813210040458b2121f9072e52f843d0157110c2cd405f80da05dc14080df09ae136403e811d207a19e477d82df1392277405586a513be017c174813921421d8c3b689b713ae3c1c38b83911eaa27045a089ae81570044007869480fb004400786970d2901b62c08efb015604740e5806d00fa07640f08139155220e4084821d0d3e1e1c4dc8ae9139508764ee9055043a) (ReplayFast.packedGroup 6 0x65e7f8815f0d3622520cac3db001105fe035817f08be202c256852702be3cd4444889510e6221c1768197023a0adc44b830f0d4a065437641979e6a1ab4479800910c6090c18c845282ff01ac16f82e9013605fc0af888f11123cd424c8895110e065c08e86ad035a225c7aa862305e21dcc810876507d23b6c38d888a835b1ab41878787035a1bb20bfc45108b2223a035cefb02f223ac0358efb11ce0ba446f8f4711ca11440cb88f5023901ae0358efb02f101ae77d88e7001e01ac34b88eb086a1a7c34d811d11da44e485387cb1f66198400e82c680d73bec47382df11d6127417488df02fe23b403581af1ffe0cfc30788e10cce115c0f441af82fe23b44758efb11ce0ba446f88e508a2065c08e86a7001e429c89c8615056a114c462417f9df6239c17488df11d6237416f862311ae1d9c3b987650f263fe4307811d02721ab40ec406b85d2237c475864f00be238c16f862700d6183c105876d0e4a05fc47284131f8623820bfc6270d4e003c30d86190b3209641cf406b9df6239c7d9806a82ab05540bf8df903e2369a0bfc1ff06b905567358d9303e637aa081c5ed0bde190a038c6790749018e0038b1480ab018c42d8055117e1e6403880f5861e0276018805e80e30274031885b00aa22fc3cc86a9061e00c4038409d80c6216c02a88bf05be22f4172809d113d01c62c086350d4a0cea031c15d003d015645e801f0f3201540388063014b0c1c0184071823a007c34d889f05ca02940388f550ee61c04178823d0572078c44040a5803e3cd40314055803e01541e8806280ab22b400f869b00aa06bc44f4055803e018c00f8f730d36127432686230f320c1c44082fb0ede1144067827b1169007e77d800b8016007c1e88ff6803f002c0388f47003e1a5c2358784803f0474526800b00e23d1c524801f14263cd448c878f0ec61bfc0e0899a803f0ba40058071060a010c192400b823a266c02a8a4d05ce001c00580a5123245c4405801f1491029602a8a4d05ce001c07782f91426389452484a10c2602941848963149d02960218e70801722dc7fb805504f2048407a83070eba407480980fd01421d3400580a481eb015452682e7000e210450982e3136a03d4008405584f2293442082df05d2017c08e8a13047a266c11782ed03c603bc15c89190e061bc402a88b70c620a744d88a4923220a1c31183430d2e254c5278f3907b6094202aca4d05d2284c4cd80ef1232078c117811d047a09e47b2880b01e60c6452480910c26015207ac30f149d039e7f0900881b7001c6cf40c383e607bc735902b19cd030618e802680ab358c0a48d72803f246452783d100aa22dc2ea801f1425015622a80db149a184c173805480871a9403f869700861c2c7ae811101ea003c06082e91c4a049c80480d908fe00cc2c08a5d05ba0b6c15d81d3083e0382060c00f0e1603d40788445022200cc09280c104de11fc02f81408183044438580f5006603c443484451dda3d74235812502ce0094137813f010a160408e8245017201bc06082bb028e0552043c13b010d01be17082e71431010e35286af0086047400780e701ca11ac09c8133027607b41908071047613fc12e80891f0e125c0378d190a6205fc289406f89fe03642c0816722b210040269017045a0782021c11d001e1a94357846b00fe050c34b831b063a010c18b8aa90c562de405c852b14fe0df42c0874701b1010e09d8133001e039c072846b1e6e010c04a80d9058601bc42380c3174a20f449d8ea7224e1f72061c2bb11fe3f345cf8f6909ae4524080404388d616044f6809914ba0aec0458177017223bc021844b087a110c200804d206a458470186bf03fe030a03fc37f00fe3bec48c40d9812e06fa03fc6a5123e1a5c08182e7093a2484326807f095e036448b8e251e8e0cfc47d807112060bc41c140d98c9a0b9c30987230f2603643b18eed20123c1c03882fd1f2d01fe48f84c10f6e017c48484370106160473e89c708021db403f808108ee245a1bfc46b1de23e44042800f04ba01447c5437d80020df40f881ef15150df656b81f515010dd67f5872920b90dbe01d81330e86166a1aec1f91ad10d061ae83411c110d760f881ff1b790d4674a8da503f239a21a0c1f91ad903fe80a80ff04890cf6044806113d90cee0038e8a84af095c44442b7856e0bd41ea84711d7d0ade4b98f308023004415b407f802201fa0dfc011037d011e0088046866b00441fa433380221222198c01107750cbe0088f28862b004434a431380221b5217bc01107110b66008837c85af00442c842c980220e9a163c0110ef10b0e0088dc6856b00448d242af80221fca097c011025d03a600880e8853300442cf40cf8022033a142c0110cd90a0e0088ad884f70044816426180223b1212fc0111f3909760088efe84b3004439b425180223c8a0c7c011031d04960088124847f0044763421d80223b22103c01109e500960088024835f3d5477a9006818707cc0d780c3037506f626e910683432d1464281a91939067e10081a11712067c5ae41a1836a06846a441b9896206f40db81b9171906f65af8ce4835f07fc0f98d2082eb0b24190416780220eca096c19b037904060808a8715f6097c5754101820220fc54e410184a209ac57840e188d6191a06ac6a5016b0ba477d89b713be0bdc17888e71e6a)))) (q (q (ReplayFast.packedGroup 6 0x40dc8048ffd0e9a43343a440e1863e00f40bb8099003613040e781d103420c7414080df09b2092c07081a98c6a43aa070cf8f01c1068620c8fcc833f0f2c01083c70099065e260801e83231aec462416184ae29720acc25106d903965e6851d0402039207cc1ad02c2067c07c81a1035207e4649415787e6055c0fc82011945055e6db81f51a0905568a5811281f32d140fc8b4c81cb14e45e640cb9b8a3a240fa8d1081832aa40938228817b04345cb40bb8106056431a40678996244c05188da803b2f1405b8b4680233bec05d819700ca08f400e801100ca065c03380bb024e05e47128157001e40ac1a680c101ca04ec076822f019602f44f68f8503320d3c07c81f5042e2f1207cc22f17b602fc11282330bb635c2065c299073a02c411980bf03862f6a060d009095e07bc3ab8fc8817700740cb806501760b54060860d05b5030e23588f28183019400e819701760b540ab8ea721cd02ee11c80110176211c0bc40bb81760c7400e81970022055c032800f02f23e3c093846b085a454c47985470202087205dc1570472421418e80ed00ce065c00880650fd6030406180bb1d3d030e00e8011024e05e40ab831d032e01940078257019615042a3801513da087452d84af03fa454a05dc0bb20c217740db8c9303f23212060c0ed047200440ab89770306146205dd061036e3254878853a80cf00740cb801102ae0194033823901da030416a8191077e09c4093874c80cf065c03280070d5a030a00ec1970022055c03280670176001c00e80c30d4e0c5a061c0f91279007603280bb003a17bc01340bb8022055c0338317032e1a9c06d801101760b9425140bb832e1a9c06d80110a41019e00e902b003a065c03281550176364c03380c30c810556008815703ed02ee00e819700ca055482e82390bde02ea0aac0c303f6328205dc01d032e055c03280ed045e0dd42f885dd02aa07d46d58da30176348c2618976817742148488b6701762f820aacca119f6087c10c8bc92122323200ec1970022055c032801d03ee055411c81770d5a019c128c25103f207d467c4251994208046d3423d893e0a043568fa102ed0076008815700ca0c5c353832b002208e40bb801d02f107de076858f11be0be44d34197847a024c0cb8065001e2e947e684d709ce094418e825714ba12bc0fb80d90c3a3c741a583a50bea190a128c19702ae01941288257806600ec08842519f9a139c5548a5d217212bc23242458d8a136475342438e5214aa11ec0651065065e008817882ff14441d0809c8023019400c8aa900ca0064076822f013600440ab86ad01b605fc0af81971112095c37681e32359036e0329055136e277417280da846340c44db41579e6a3bec356835902f103e681581568033404c79a812101d20c1c00c82ff01410046090800f0d4e3c941878f8301f2004485e422d813623aa076cefb01d907861be902b03c103b607689608453050401d8a5c81db057407688ca818707c406141cb89ae072a109c2ad068906ae0d58336841712b429e42058d1a084a0fec443066107de00782ae83df11fc4a141ed8c06160a0f4c00f019d078600081e103e207e457041e195ae07cc58541d98d66061a0e0c1c1071d075659981f91659070e0fa8bc483831ffc48841bf9a92396c0028e54835f2e240fc8b62835b0f4c0d68c9d0402362a0d6c1f503f2337a0d1c1a315022a5c0ff8a8a8347068c0fd820115c1068e58581fd15ad06564118001161607dc54541718126159c8aa415b82e206540ad8b46832b07f40ff8b4a82e32dec5a681fb172d056e1008b76829b17f41c585fa825718ac0704115887e256a080ca5b1fc246aa07ec60d0cbd03d635082d681df0d1c08040a981ca09747ad82c280db019462d814900d90276304915080db01b46148d0904da336a036c06d18fa09ac633406d84d209d472c400b8472017c036809d063e003c04b809500160c4c0888f5d002a053204ec239001e0c6404e406d83aa044400586cd001e153c18c803100d9002e77d80a90472116c2b988cd001502a677d823900aa15cc22d40558016056c02a406ba2520a5a032c06b1df605e4054805f00ca035618d80b5801e00c2054c6ad00cb019402f8efb015201ac007803102f1019603280fd1df60ba44db80b5015203f477d832904722584059823080cb0ba4054806501fa3bec82a80d31b5502a618c82eb01fa3bec035889100ca02a48c881090272314a054c06b1df605e411780e280d7019477d80fd13ba01ac08e8573046e0354054802d1c260c6474d40a981aa03f477d809b11ce0ba44db82ef016a02a44d740d59df603f4035811d046e27742b9831b063e00b406a8df880d71ab408a406581fa3bec077806b04523bec07e81a313be02d4077806b1e6a26bc07a82e90d2e258482a8195045e24dc14f828d00ca1bcc370812b03860c640b882b2834703bc0358f3505d203d434b830f08ba034c0ca9093034503d6077806b1df603f44ee800f01ea08120d1c0fd1df626bc8b789b681df0ba477d80fd01de277410281430d2e05e408ac46b02723e8c08a8f5d022242ec2228f0b034503be07e8efb028603bc1bd8fe881df03f477d89b713ba26bc077896081fb0ba407e417f82be221a07ec15d00d605fc04d8697032e0c3c792871f01fa057c34b845d112a1a7c08e85a12051) (q (ReplayFast.packedGroup 6 0x114782861c806b003c2fb823b00821abc001831f0d4a00d2022c11308b60af442a4035892611fc0a0853101fa0d4c197825b14be206c0bc80950069010600c802109761abc001831d063e442c81b82d505b6049c87690090c1a122c247865d0076033c0688045009617dc02090c321a6015e04a8024808317dc11d83cb01a2033c01d822b0d2e161c40985a705ee04c4296815901ca01040a38057012a206c041807714be044c22d860f0ba602340bc4057804a00d40c780570226116c2278ab90ea60204215806880970f0c1e283550bca169a022c08521e243fc02085e50bee4552020c23b0506076a00cc31f155200640448ecb004212ec0498aa9024e202475586af02e217dc02082710c9643c486089ed067a12bc08c80eb201101068ce90c280431a940104029851205e2010c6ad00521abc001831d063e08ec045804508d613fc02083fd004205840ab4045809601148a58097012a16ac11d845b0ae602841cc83ff0aa2119c03980af02da2aa4012825f01a242e2057c15901ca02f406540a1812a12bc2d5823b015e028406583ed0a09028604b8095095e05b45548fcd2172402409384d701a207f4012818d014102be0ab8b21163e046a025c28b07fa00848a58157017603040be8c131d2604ec300804a81171abc18e804301160a2c0aa408b808a0552014c6af00060c7418f85ef174a16041ce80450052010c0aa4029a29616ac0148505011602bc051c36511aa028c48640298b5602dc01483ed1cfd00a62d583ed1802399c01480cc816f16ac05b83ed018a07d45e58cf7043e03360a3908e818b2f8c6d180bd828e089c8468066816f02dc0fa83ed1b7102de1f68d06815f2f3c0fa8be88117301c05f8e7e8097051c42b404581623f740184041801e036201ac25d08d613fa015c31d064e07245bc400589220ed40a9400382f60c7c0d08177039e40ac0028003035e2e12001c31f034205dc0e7831d008240ac0458005038a00ac0018b6f16ce2d9401a811d01da171c2d98221019a2dc41b581d4806b099c1408b728007022c0e781c50056147c0e8819b00062e5c5c784f704fe08540c3803d0dba1b7c37d872d054a037c14084d9173609b412a8537167e2dfc2d9846d01a209245cc812f1025000e015851f03f22e8413f82150562061c36e87070602050c0a38b39016212bc1c2867904fe0ac410a851f030e1b743838301028e2ce40a283030cde1b7c37d86db0e1e165c5318a65071a2e9c1d2832d09f6305c5dd855902c619cc33a816500060ce41b0835b05520a9421780e1049e1012015cb5d16ae07e45a94005863e0c740d0817700820e34815808b038a073c0e8819b02d200d405e81f9020a001408686791aba00ac05b8045018a2f5a002c1f9071a012c33c8125042a02bc002826705023a72092c12500563a42082c1f9071a352472782150cf206fa05ec035063e0c740d08177008240ac04581c5017a391c71f8d41042a12dc1538e410dbe0e6439685d91c8502f6815831f03420c740bb8041071a022c0e2819b02d2043405e86791a9e00ac05b804517a60316018864a817b04341c6804b005619e4732827f035206aa01ac31f063a06840bb8041071a40ac04581c5006a36046908d93009606ac36d86790e1e201c6ca4035a056068418f831d02ee010404581c5033605a401a8d8b1a3e02f408280c51b0e171c0cb810f8062044a062cd830732361425b85df044236341b58bdc817b012c1c680c51b0e0e640158d84806b40ac0d0831f063a05dc020838d0116066c08680bd009600d40628da307323684015c363100e00ac23740bda0560684086831f063a05dc020838d011607140cd867905023494695880704ce3f4a01ac51f009609fc83e80350db60994133870f0cf2201c61c8ffd1b61022e0e281cf03a2066c1a880bd021e36f46cc8d271b12043413f818501160a8c11082230df22f946df870f06d636d413986791b5d061613382811b81043e0878e451aa6043413f804b042a06140d4c6dd0df60aa2087c1f91cb6357c10a808b04ce0a0475140bd976a2e540fc8b6c815f0854045c04b021a09fc15182c1030900d613f8035035501068158177038a073c0e8819b03420c7418f808b03ce3ff402080af017a07e415f810f035e3e1405b8bdc821f04345b98b5304ce3e1413f82a5165a1bdc35b81e4817b02f471f810d171d02f60208ffd02d202f46a08e45170a360410a84b70cf2390205ec10d172a2e6c5ab8b6509f209fc28f8215030e1b7c0678f850e5a2ccc26981470aea2342057c125015e02f472340af815e043c0868bbc824b393c0868ba0821f02bc08680e116de08545ae40af97123e1405740e1821a099c5da8b5d04fe147c0ec408b82ee073c0d08169063a0c7c045811101c2439c2c2803d13da3e140928261028212a40d440e19f8e05dc0e2831d0522022c0d0831f21ce092c26c80de811705dc0e281cf063a3ff4020808b052243340688fa50cf24104075408b83420c7418f808b048a0b52045c6a5063a01040b4808b1f0a0982045c0e101161abc241408b82ee01040e78f850132006c04581b70972037c087853101d6046404341b783420c7418f81b71026037a0dbc19f12d2368c74981f91ccd038618e803d01c23e148a540e1863e00f40bb81c503a206840b4831d13da0264092801b01c2) (ReplayFast.packedGroup 6 0x62c1de84af0051010e001804903f23592020c0410d5e116c35681130006001400c857302f20b9c11b8df080831ab435780190006001424f8077008611ac33c8177096a02e427f8eb101b2100402680411c0501260028e47034e0f02020c041068207fc0fc85c71ad5010602085cd0a29010673d85c91bd900665d28001073a0e5c1d183a10006001404b8019097e048400781e101d200a4018841b0e860c3c1a98041009100665d2902b0031012600083a3024202943a18531131d0086010800300921ae479b8fe080930014010860900923b640a084ad00420c8c7e64049804205bc0018005093e006400080a50d72408a010c16f000600140108001009229fc00c837d02421d0c018860d1c950126010804900fa00042578055000a42f40108049000212bc00280d1028101f60108001095e101c03f8019009201f439a84330e520b4c3a1407f800212bc25f81211e6a0e5c8b0842480fb0e840004055804200042578021174a00041ce83a100aa000c0028a7f00320df420d85d5072603f43a140558092048400c40498926121c246848105a22ea2010c003000a127c0ba80030a56001603f8143000a0ba401040058d5a00b402f807f02860c6c001804900ca3bec140813905d200f406f8177026e025426a84d71ec201f41a38585011a001402a407d810201f203fc1391df61ab404c808500fe044a042c6ad05d2026402f831b0006019477d80850ae600841408095012e037c0bb845b1ec2136404682470101021635682e901320214010caa90041021635682e900be0264016831b000601240328efb050201f409b80df02ee0d1c2c284d509ae0234002c0050d4a03f2002c205228e0014042409981aa017a046c1111eba071c87740859bee02142e485b91d2d02160428e94810302040f988c8810b16fc74c40498c7612d409c80490a7e0192024c0650c760ba41a3808503d604e40468048810b0214001863b096a021a046c08d15fa2a7c1348a78811b0234135827514e90236537826d1511004e0098015227d021e0328139010e20ea045c0ef00c902060408956810f083441c40858bd200b2041c01102390206040826d04a6375a040cc5104aa3112005c139001501de0b4816d093d01ce479820680e312f428880f5131d01a602b840d0021005e00b867a80c707f46674059864a000c19040099f4208e414083db0a9e0024315836880af012c068825b002100d6173845a8057130c50583df140d00062c08ba5006a000c000802b064240ac53f837d008100d68158757000200ac025803506490006288802b0b02160c2b0855f0aba015c01d813302760ebc38486ad0002166c19584430fee1922000c431087a018c000864903e207d42f6854f20962a0202bc5110b0615742c087570c3a45240e584ad08be40cc1a480ab1f8500ae02f8137027204fc0158817175e14440e586030692110c7e1402b85d240ac09f8139026e017c032853f068e1ab410181cd03d900a67f6807080331ab400c80210052000c02b8581073a08cc15586af0c763294015811280af000c2c0839d04660aac021863b194a00ae2e885bd00ad00a6014800f0032000c01086ad00560df453f825700d20164249813300e501a6001802100521abc49d80190d5a0df453f850904ae003c015806906de01ce0b3870a80d3135400183210d0614c4235812b059604b48ba87dd032100a63578003004224ec00c86ad00560df453f832100520dbc249868300b214c416587dd02f1015e13b80571be50166015898e80af07d465f404b85120042020c0110512096c09d836f0c1a468a01fc485142900d600891a304b500ae1d1858080430064356802c80331a94001849f05d2000c24f883b06360f740328efb027220e41368253195634b40a48eed000b015c425400380060c7418f86af00420064002802b0d4e00d48a58eaf0872112401f815700823e14026803321f501067578449024212bc1c287550d020eaa01fc581037a00c201ac4bb006a01a42c081bd095e0e1404b871107861a0421d835706de097a01ac23b0976021432590f1218243fc02c89ed06ae076c25783850eaa0b14342819506ce0e92015c0050082006401084bb0d5e000c18e831f006a00fc11c804b010a192c87890c121fe0164015835703b612bc1c28755114a05640ca83a510960d9c7c78056809701a42c083850e22156c025406982ae02fc072403f8d5a08ea01ac04100320084001831d063e452c7b28f35014e00d411d8211059e17bc0ac80f90f4100d618e8eaf0892452c0028021047200ac018875509ca13ac2d3402b8472001400c86af00060c7c7c28581006600fc3a5804d02ad001601086af063a17dc11d802b006a452c09080051d5e0eac1db8439095e206c14a8f84806b1a9401585f70476010400c802109761abc001831d063e00d42578095073a05640ca884b052604cc091800f0626015e42a815d02be011642f82f510a100d62fb881b13da192c11d858102b20654072884b028e020c01a8855034a366c0f190ca806b095c03b8099010e0442015c31d063e11fc249814103d2124c18f847f028200ec2fb823b008200643578003063a00d426b84eb09ce157403485ad0056418c068862b1682063402b881a80570c7c18e80030032056411d80410d5e011401581f680d3124c23f81410d72))) (q (ReplayFast.packedGroup 6 0x9e0028058804b00147404023800a009400280030046009c11882e705c22852011c019000a008c01482e5004d00a6002802302ba00ac01488de8057008c00d82e70136057c444402985ce009a011c02b007e00140af802b114226e479a87fb1f2203cc4f5809100462504848818305363a7a011c0050056057c450820b142212642288f3513d604841c98a1d0c463d9417580f30ff600648ac884d0052286401183f88057057c00c815d005a00ac116402d912a00ae170801a80530fb44c6402580320caa010c00505b5007612782630772326a00dc005004d005600c800c8027181c1b783a30b050036002832a80171ba41c280b08013190c002854f001e18540258057001218e431f85f311fe127c0d1800b000a0224099813b015242f2005c0050a82151c04480470a9e1854025803b001e015c012854d0022096c00982d1101242ac1ca80dc801300142a7861500123b5c0d9862b00d10026002854f0c2a012c01d8009000a015c025806912da03aa004c005009600ec02b88ab01d500160028281006d0016174800901a600140328139026e002c04580870a7e0ca40068001097a0c341048742801b00040168579000a03f410187428017002c09b8139027e0ba400480d3000a0194194805f000220ec41c82531a5a0524771830d003600347ed87610396027407e850b099e0534384400b827204fc004806500160e740bf8c5b019221aa005c009000a0ba419480970272034c0328efb107620e41298269021234b40a48ee31e6a0c3414780150c96002c0108fdb005201ec42782350039002e0058efb0042042a014c54f06f2031a004c3190016002401980391e6a0c6417480291d5e112c21c8121007a002c0078efb027200c411d81511f8601b401584c3042500f60328139022900e61748029063200e2019c2e900520c6407f80330073008400580d300ca3bec427885508b605cc01c803d1942078c442869b10fd00f6425815d008900e603281731df60a8466b815f109500ce18c8005016640e2014c3190052002c11c800905d2008402f800b01a63bec027810b0046078c0af801f016a212c22d85731b4d00a600281cd001e00041d18397027a17b40818579102e0cbc01c8649224e10cc30384788017002c01b8049001700cc09c8137027e0ba4014800500ca02b429181491dc63c3400a803d00a20104005804280a300140328c811a2a09a473040438052001477d884f037242040c9403d82fe0002019c60f000a0a040bb902b0066002c752402980520014469403381a600146e68ea503e6385a014c03300a20104014805f13da08e4021402980a2010418c800500ca04e409f82e910c2148c7718149002a00f4014809d1e8a3ab47be403d8272001426a850b06e200f2028c00500ca00041d183a10092144409c809d0a450126002821b00c901060698005112601044874043804201e2020c0d3000a224c454882c807b18ac7734039801e00140d9845f00e500de002818880530014032852322422182010c037000a00f48c580f71ea618ac014802108d62de441483730072045c862806a807b00a401b82e9029100de09c8005006e0444385867700a60c4201bc0ad00be003c09c81370066025438580d700a60092014c0050c860194010861507e200148a986251e9a22ac753870a804304e4088800500ea04e47c9800f00423ae438580f1004a025402f402182723d72004c021001e1a5c347865508fe11742b18009076200f2004c69708ba1a3c32a80290b3a003c23482d704b2190c28b8037098e3c943138f0b00ca168489a8139001227b47e383fb0a36092c03681150986120a01bc48f08fe0ccc2f383288053003c01486970d1e44d416c8021021e017a014c0290d3e1a5c34791350042017c00782d90062116a014c0290d2e00dc010403d862a05da01bc68f0caa11fc22e91350c4e11a4032805f001e0b6401b860f076204e40188329059208ec00590e5048e03ec047860110b2227445988b910fe047c25082f3075100de347865508ba158c007831504760ca2014c69708ba0b143478493091611fc00780710c85008634b868f08ba158c2348bb10d2e1a3c249847f004207a40a04021a26a001c34b84690d1e008420782e705c20b648014021a26a001c89a869708d2004401080db0d3e1482010c06f010500660028003003200840148089006e068c0be88ff00c1008601080050032000c01b81a311fe00a412181df0642075c1828529067a0662010c003000a00f40148037004202241218ecb203d00f601480050032000c01b808900ee1abc356803d08d6095c161403d82b6116c020803d109d01062b98112807b00f40d88874807b37940da8cbc806f0684014c029000a000c19080410616006424f803702ee12d40ee4037893e00f403b841500b500a602081210032000c002849f00ee00a46fd82cd00a20362014c0410006001400c849f006e060400c8003000a127c0e9832100820c1c071830b061e048401e8077005204a419a814f0296025421c8449009207fc0fc804317b6346c1128d7100aa178c33c837680ab000c375824d1ac609f40dd404980060014190804101c6052c00c804903e22f9c1078d28805300f41669183095e0e141f7802880930104001800500320c84071849f007a35bc69b821704322fc470782cd2306) (q (ReplayFast.packedGroup 4 0x5400984af0046049c0018009000a024c0b6800704723f3426b856903fa1c24667864507fe12ec0b54005800e004c00482390006008c7798019000a0e6c3ec8127012a003c89990ff21e202c40ed82930a96151411f400780320024009800700463bcc0018239001a00143ec8127095e0254007913321fe43c4058800b03b60a4c3758813050900360118ef30472000c0b68107024e12bc02e8fcd0e22135c031800c800f000c00880070049004600c80311f9a15a475580890126004c00180231de61f6409384af00ba05c40ce8011040200dc7504013801208e400180190026137c28684fd08c601347e680308027002411c800300463bcc00c89ed0fb2192c00780931d52067c86189690036004401b8d0b04023a82008cbcb0402304a007c019005a00ac027809f084e247409a801e801b44c400f83d907d628a2004c00904760052004c6ad001a1ab400c8009003a00040e685790bda003c0089149065e1924219845f2242449c0098016803b1ab401180090032004401a8e250186009c3ba810106463f340168033003a001a01ac01b0022008c3ec8034806f0704051869b00cd006600a801906bd002632185ed001100160028194806700140d64031800a055a016c0050a85001e0028006802f001400b402b800a0392014c0050439) (ReplayFast.packedGroup 1 0x1df600540018009000a000411c8241070e3cb401181bd039a08fc37183a3024e0084014802f0e120c140738644800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22910 : (runProg 6 (evenMask 217) (s22910,get4 s22910 0) p22910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 53] [40] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h78 h87 h90 h92 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4454 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1113 22),Z5701,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R Z2101 u72 72),Z7139,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u49 Z2898 49),Z7671,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4975 u87 87),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1368,Z6302,Z1368,Z1368⟩,⟨(R u109 Z2317 109),Z7289,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3239,Z7786,Z3239,Z3239⟩⟩,⟨⟨(R u107 Z558 107),Z5280,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1593 u32 32),Z6574,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u49 Z2529 49),Z7469,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩,⟨⟨Z936,(R Z5554 u87 87),Z936,Z936⟩,⟨Z1889,Z6833,Z1889,Z1889⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7588 u92 92),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4534,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1165,Z5791,Z1165,Z1165⟩,⟨Z2203,(R Z7192 u92 92),Z2203,Z2203⟩,⟨(R u43 Z3011 43),(R Z7694 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u8 Z309 8),(R Z5010 u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1427,Z6346,Z1427,Z1427⟩,⟨(R u45 Z2335 45),Z7415,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3295 124),Z7839,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5309,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u96 (R (R Z1672 u80 80) u92 92) 96),Z6660,(R u96 (R (R Z1672 u80 80) u92 92) 96),(R u96 (R (R Z1672 u80 80) u92 92) 96)⟩,⟨(R u49 Z2588 49),Z7492,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3708⟩,⟨⟨Z992,(R (R Z5582 u87 87) u126 126),Z992,Z992⟩,⟨(R u70 Z1988 70),Z6859,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2821,Z7605,Z2821,Z2821⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4694,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1276,(R Z5830 u126 126),Z1276,Z1276⟩,⟨(R u107 Z2235 107),Z7225,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3099 124),(R Z7734 u92 92),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u8 Z363 8),(R Z5056 u126 126),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1493,Z6428,Z1493,Z1493⟩,⟨Z2435,Z7432,Z2435,Z2435⟩,Z3357⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5371 u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1772,Z6758,Z1772,Z1772⟩,⟨(R u124 Z2659 124),(R Z7522 u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3794⟩,⟨⟨Z1009,(R Z5620 u90 90),Z1009,Z1009⟩,⟨Z2043,Z7068,Z2043,Z2043⟩,⟨Z2848,Z7625,Z2848,Z2848⟩,(R Z4258 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4938 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1317,Z6012,Z1317,Z1317⟩,⟨(R u107 Z2272 107),Z7247,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3171,(R Z7765 u92 92),Z3171,Z3171⟩⟩,⟨⟨(R Z485 u14 14),(R Z5238 u90 90),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u22 Z1524 22),Z6478,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u113 Z2512 113),(R Z7450 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3512⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5516 u87 87) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1851,Z6805,Z1851,Z1851⟩,⟨(R u113 Z2714 113),Z7558,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3868⟩,⟨⟨Z1042,(R (R Z5648 u90 90) u126 126),Z1042,Z1042⟩,⟨Z2063,Z7099,Z2063,Z2063⟩,⟨Z2873,(R Z7646 u92 92),Z2873,Z2873⟩,(R Z4404 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4466 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1151,Z5726,Z1151,Z1151⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7144,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2928 113),Z7678,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4980 u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1382,(R Z6312 u92 92),Z1382,Z1382⟩,⟨(R u109 Z2322 109),(R Z7401 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3252,Z7791,Z3252,Z3252⟩⟩,⟨⟨(R u16 Z577 16),Z5288,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u96 Z1602 96),Z6584,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2549 113),Z7477,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩,⟨⟨Z959,(R Z5566 u87 87),Z959,Z959⟩,⟨(R u109 Z1930 109),(R Z6844 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2795,(R Z7592 u92 92),Z2795,Z2795⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4548 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1173,Z5797,Z1173,Z1173⟩,⟨(R u43 Z2213 43),Z7196,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7699,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z344,Z5025,Z344,Z344⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z6364 u92 92),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7420,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u96 Z3300 96)⟩,⟨⟨(R u109 Z657 109),(R Z5331 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u96 (R (R Z1676 u80 80) u92 92) 96),Z6700,(R u96 (R (R Z1676 u80 80) u92 92) 96),(R u96 (R (R Z1676 u80 80) u92 92) 96)⟩,⟨(R u113 Z2605 113),Z7497,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3719⟩,⟨⟨Z997,(R Z5589 u90 90),Z997,Z997⟩,⟨Z2006,Z6866,Z2006,Z2006⟩,⟨(R Z2836 u87 87),Z7609,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4708,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1304 u90 90),Z5853,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2239 107),Z7231,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7738 u92 92),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z5207,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1503,Z6438,Z1503,Z1503⟩,⟨(R Z2484 u80 80),Z7436,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3418⟩,⟨⟨Z750,Z5385,Z750,Z750⟩,⟨Z1780,(R Z6783 u92 92),Z1780,Z1780⟩,⟨(R u124 Z2668 124),(R Z7527 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3818⟩,⟨⟨Z1021,(R Z5627 u90 90),Z1021,Z1021⟩,⟨Z2048,Z7074,Z2048,Z2048⟩,⟨Z2853,Z7629,Z2853,Z2853⟩,Z4294⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4945,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1321,Z6136,Z1321,Z1321⟩,⟨(R u107 Z2277 107),(R Z7253 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3182,Z7771,Z3182,Z3182⟩⟩,⟨⟨(R u78 Z503 78),(R Z5243 u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u96 (R u78 Z1548 78) 96),Z6492,(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u113 Z2516 113),Z7454,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5526 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1869,Z6811,Z1869,Z1869⟩,⟨(R u113 Z2725 113),Z7570,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3876⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z5659,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u8 Z2067 8),Z7104,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2877,(R Z7651 u92 92),Z2877,Z2877⟩,(R Z4418 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4494,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,(R Z5741 u126 126),Z1155,Z1155⟩,⟨Z2175,Z7158,Z2175,Z2175⟩,⟨Z2956,Z7683,Z2956,Z2956⟩⟩,⟨⟨(R u65 Z237 65),(R Z4986 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1407 u92 92),Z6326,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),Z7406,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,Z7799,Z3261,Z3261⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5296 u126 126),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1610,Z6592,Z1610,Z1610⟩,⟨(R u113 Z2553 113),Z7483,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3637⟩,⟨⟨(R Z983 u87 87),(R Z5571 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1966 u6 6),Z6849,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2807,(R Z7596 u92 92),Z2807,Z2807⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4636,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1205 22),(R Z5812 u126 126),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u107 Z2226 107),Z7215,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3042 107),Z7704,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5038,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1468,Z6404,Z1468,Z1468⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7424 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u96 Z3310 96)⟩,⟨⟨(R u109 Z664 109),(R (R Z5338 u87 87) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6738 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),Z7503,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3759⟩,⟨⟨Z1001,(R Z5594 u90 90),Z1001,Z1001⟩,⟨Z2021,Z6872,Z2021,Z2021⟩,⟨Z2840,Z7616,Z2840,Z2840⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4923 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1309,Z5972,Z1309,Z1309⟩,⟨(R u43 Z2243 43),Z7236,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3117 45),(R Z7745 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5227 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1509,Z6446,Z1509,Z1509⟩,⟨(R u49 Z2496 49),Z7442,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3489⟩,⟨⟨(R Z773 u80 80),Z5402,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u107 Z1815 107),Z6792,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2674 124),Z7533,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3830⟩,⟨⟨Z1028,(R Z5633 u90 90),Z1028,Z1028⟩,⟨Z2055,Z7082,Z2055,Z2055⟩,⟨Z2859,Z7635,Z2859,Z2859⟩,Z4310⟩⟩,⟨⟨⟨Z176,Z4951,Z176,Z176⟩,⟨Z1325,Z6182,Z1325,Z1325⟩,⟨(R u45 Z2301 45),Z7258,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3220,Z7775,Z3220,Z3220⟩⟩,⟨⟨(R u107 Z542 107),Z5253,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1585,Z6526,Z1585,Z1585⟩,⟨(R u113 Z2520 113),Z7458,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3575⟩,⟨⟨Z883,(R Z5531 u87 87),Z883,Z883⟩,⟨Z1877,Z6815,Z1877,Z1877⟩,⟨Z2748,Z7575,Z2748,Z2748⟩,Z3881⟩,⟨⟨(R u22 Z1097 22),Z5681,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2078,Z7114,Z2078,Z2078⟩,⟨Z2882,Z7656,Z2882,Z2882⟩,(R Z4434 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4506 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R Z5748 u126 126),Z1161,Z1161⟩,⟨Z2195,Z7169,Z2195,Z2195⟩,⟨(R u124 Z2975 124),(R Z7688 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z4991,(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨(R Z1411 u92 92),Z6336,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2330 45),Z7411,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3266,Z7812,Z3266,Z3266⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5303,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u96 Z1653 96),Z6600,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2557 113),Z7488,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3680⟩,⟨⟨(R Z988 u87 87),(R Z5576 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u70 Z1982 70),Z6853,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2815,Z7600,Z2815,Z2815⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4668 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1245 96),Z5823,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u107 Z2230 107),Z7220,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3083 124),Z7720,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u8 Z359 8),(R Z5049 u126 126),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1487,Z6416,Z1487,Z1487⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7428,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3324⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z5350 u90 90) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1754,Z6744,Z1754,Z1754⟩,⟨Z2651,Z7511,Z2651,Z2651⟩,Z3765⟩,⟨⟨Z1005,(R (R Z5606 u90 90) u126 126),Z1005,Z1005⟩,⟨Z2032,Z6877,Z2032,Z2032⟩,⟨Z2844,Z7620,Z2844,Z2844⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4932,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1313,Z5996,Z1313,Z1313⟩,⟨(R u43 Z2249 43),Z7240,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3147 109),(R Z7757 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z459,(R (R Z5233 u87 87) u126 126),Z459,Z459⟩,⟨Z1515,Z6460,Z1515,Z1515⟩,⟨(R u113 Z2508 113),(R Z7446 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3498⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z5509 u87 87) u90 90),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1837,Z6798,Z1837,Z1837⟩,⟨(R u49 Z2694 49),Z7538,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3843⟩,⟨⟨(R Z1037 u92 92),(R (R Z5641 u90 90) u126 126),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u8 Z2059 8),Z7092,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2868,Z7642,Z2868,Z2868⟩,(R Z4396 u87 87)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4970 u87 87),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1360,Z6228,Z1360,Z1360⟩,⟨(R u45 Z2312 45),Z7264,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3234,Z7781,Z3234,Z3234⟩⟩,⟨⟨(R u107 Z551 107),Z5263,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1589,(R Z6556 u92 92),Z1589,Z1589⟩,⟨(R u49 Z2524 49),Z7464,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3582⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z5540 u87 87) u126 126),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1885,Z6823,Z1885,Z1885⟩,⟨Z2763,Z7579,Z2763,Z2763⟩,Z3885⟩,⟨⟨(R u22 Z1104 22),Z5689,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2089,(R Z7133 u92 92),Z2089,Z2089⟩,⟨Z2887,Z7663,Z2887,Z2887⟩,(R Z4446 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4456 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 (R Z1121 u6 6) 22),(R Z5703 u126 126),(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7140,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),Z7674,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4977 u87 87) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1369,Z6304,Z1369,Z1369⟩,⟨(R u109 Z2319 109),Z7292,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3241,Z7787,Z3241,Z3241⟩⟩,⟨⟨Z559,Z5281,Z559,Z559⟩,⟨(R Z1594 u32 32),Z6576,(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u49 Z2530 49),Z7472,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3593⟩,⟨⟨Z941,(R Z5555 u87 87),Z941,Z941⟩,⟨(R u45 Z1892 45),Z6838,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7589 u92 92),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,(R Z4066 u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1166,Z5792,Z1166,Z1166⟩,⟨Z2204,Z7193,Z2204,Z2204⟩,⟨(R u43 Z3018 43),(R Z7695 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u8 Z310 8),Z5011,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1434 u32 32),Z6348,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2337 45),Z7417,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3296 124),Z7844,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5312 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u96 (R Z1673 u92 92) 96),Z6664,(R u96 (R Z1673 u92 92) 96),(R u96 (R Z1673 u92 92) 96)⟩,⟨(R u113 Z2602 113),Z7493,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3710⟩,⟨⟨Z993,(R Z5583 u87 87),Z993,Z993⟩,⟨(R u70 Z1989 70),Z6862,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2830,Z7606,Z2830,Z2830⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1278,Z5843,Z1278,Z1278⟩,⟨(R u107 Z2236 107),Z7226,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7735 u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z5194 u87 87),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1495,Z6430,Z1495,Z1495⟩,⟨(R u16 Z2455 16),Z7433,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3359⟩,⟨⟨Z724,Z5372,Z724,Z724⟩,⟨Z1774,Z6760,Z1774,Z1774⟩,⟨(R u124 Z2662 124),(R Z7523 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3797⟩,⟨⟨Z1010,(R (R Z5623 u90 90) u126 126),Z1010,Z1010⟩,⟨Z2044,Z7069,Z2044,Z2044⟩,⟨Z2850,Z7626,Z2850,Z2850⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4939 u90 90),Z141,Z141⟩,⟨Z1318,Z6013,Z1318,Z1318⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7248 u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3179,(R Z7768 u92 92),Z3179,Z3179⟩⟩,⟨⟨(R u78 Z486 78),(R Z5239 u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1526,Z6480,Z1526,Z1526⟩,⟨(R u113 Z2513 113),(R Z7451 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5519 u87 87) u90 90) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,(R Z6808 u92 92),Z1853,Z1853⟩,⟨(R u113 Z2718 113),Z7567,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3873⟩,⟨⟨(R u22 Z1044 22),(R Z5649 u90 90),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u8 Z2064 8),Z7101,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2874,(R Z7647 u92 92),Z2874,Z2874⟩,(R Z4406 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4468 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1152,Z5727,Z1152,Z1152⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7149,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2934 113),Z7680,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4982 u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1383,Z6314,Z1383,Z1383⟩,⟨(R u109 Z2323 109),Z7402,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3255,Z7793,Z3255,Z3255⟩⟩,⟨⟨Z579,(R Z5290 u126 126),Z579,Z579⟩,⟨(R u96 Z1604 96),Z6586,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2550 113),Z7478,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨Z960,(R Z5567 u87 87),Z960,Z960⟩,⟨Z1939,(R Z6845 u92 92),Z1939,Z1939⟩,⟨Z2796,(R Z7593 u92 92),Z2796,Z2796⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4604,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,Z5798,Z1201,Z1201⟩,⟨(R u43 Z2222 43),Z7198,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7701,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5030,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R Z1439 u32 32) u60 60),Z6366,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u109 Z2360 109),Z7421,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u109 Z659 109),(R Z5333 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u96 (R (R Z1677 u80 80) u92 92) 96),Z6734,(R u96 (R (R Z1677 u80 80) u92 92) 96),(R u96 (R (R Z1677 u80 80) u92 92) 96)⟩,⟨(R u113 Z2613 113),Z7499,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3738⟩,⟨⟨Z998,(R Z5591 u90 90),Z998,Z998⟩,⟨Z2017,Z6869,Z2017,Z2017⟩,⟨(R Z2837 u87 87),Z7611,(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4716 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1305 u90 90),(R Z5858 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2240 107),Z7232,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7739 u92 92),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z406,(R (R Z5222 u87 87) u90 90),Z406,Z406⟩,⟨Z1505,Z6440,Z1505,Z1505⟩,⟨(R Z2485 u80 80),Z7438,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3462⟩,⟨⟨Z764,(R Z5388 u126 126),Z764,Z764⟩,⟨Z1781,Z6784,Z1781,Z1781⟩,⟨(R u124 Z2669 124),(R Z7530 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3823⟩,⟨⟨Z1022,(R (R Z5630 u90 90) u126 126),Z1022,Z1022⟩,⟨Z2049,Z7076,Z2049,Z2049⟩,⟨Z2854,Z7631,Z2854,Z2854⟩,Z4296⟩⟩,⟨⟨⟨Z161,Z4946,Z161,Z161⟩,⟨Z1322,Z6148,Z1322,Z1322⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7255 u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3183,Z7772,Z3183,Z3183⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z5245 u90 90) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1572,(R Z6494 u92 92),Z1572,Z1572⟩,⟨(R u113 Z2517 113),Z7455,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5527 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1873,Z6812,Z1873,Z1873⟩,⟨(R u113 Z2726 113),Z7572,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3877⟩,⟨⟨(R Z1093 u86 86),(R Z5661 u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u8 Z2068 8),Z7107,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2878,Z7652,Z2878,Z2878⟩,(R Z4420 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,Z5743,Z1158,Z1158⟩,⟨Z2176,Z7159,Z2176,Z2176⟩,⟨Z2965,Z7684,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R Z4987 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1408 u92 92),Z6328,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2327 109),Z7407,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3262,Z7804,Z3262,Z3262⟩⟩,⟨⟨(R Z613 u80 80),Z5297,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1611,Z6597,Z1611,Z1611⟩,⟨(R u113 Z2554 113),Z7484,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩,⟨⟨(R Z984 u87 87),(R Z5572 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1969 u6 6),Z6850,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2808,Z7597,Z2808,Z2808⟩,Z4100⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4644 u126 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u8 Z1207 8),Z5817,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u107 Z2227 107),Z7216,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3044 107),Z7708,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5042,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1471,Z6406,Z1471,Z1471⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7425,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3318⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5339 u87 87),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6739,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,Z7506,Z2626,Z2626⟩,Z3761⟩,⟨⟨Z1002,(R (R Z5596 u90 90) u126 126),Z1002,Z1002⟩,⟨Z2025,Z6873,Z2025,Z2025⟩,⟨Z2841,Z7617,Z2841,Z2841⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4924 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1310,Z5978,Z1310,Z1310⟩,⟨(R u43 Z2244 43),Z7237,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3121 45),(R Z7747 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5228 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,Z6450,Z1510,Z1510⟩,⟨(R u49 Z2505 49),Z7443,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3493⟩,⟨⟨(R Z774 u80 80),Z5408,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u107 Z1819 107),Z6793,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2677,Z7534,Z2677,Z2677⟩,Z3831⟩,⟨⟨Z1031,(R (R Z5636 u90 90) u126 126),Z1031,Z1031⟩,⟨(R u8 Z2056 8),Z7086,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2864,Z7637,Z2864,Z2864⟩,(R (R Z4370 u87 87) u90 90)⟩⟩,⟨⟨⟨Z177,(R (R Z4966 u87 87) u90 90),Z177,Z177⟩,⟨Z1326,Z6188,Z1326,Z1326⟩,⟨(R u45 Z2309 45),Z7259,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3226,Z7776,Z3226,Z3226⟩⟩,⟨⟨(R u107 Z545 107),Z5254,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1586,(R Z6534 u92 92),Z1586,Z1586⟩,⟨(R u113 Z2521 113),Z7459,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3577⟩,⟨⟨(R u22 Z894 22),(R Z5536 u87 87),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1879,Z6816,Z1879,Z1879⟩,⟨(R u22 Z2749 22),Z7576,(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3882⟩,⟨⟨(R u22 Z1099 22),Z5682,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2081,Z7119,Z2081,Z2081⟩,⟨Z2884,Z7657,Z2884,Z2884⟩,(R Z4436 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4508 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1162,Z5749,Z1162,Z1162⟩,⟨Z2200,Z7189,Z2200,Z2200⟩,⟨(R u124 Z2986 124),(R Z7689 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z300,Z4998,Z300,Z300⟩,⟨Z1415,Z6338,Z1415,Z1415⟩,⟨(R u45 Z2331 45),Z7412,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3267,Z7814,Z3267,Z3267⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5305 u126 126),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u96 Z1655 96),Z6626,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2558 113),Z7489,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3683⟩,⟨⟨Z989,(R Z5577 u87 87),Z989,Z989⟩,⟨(R u70 Z1984 70),Z6854,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2816,Z7601,Z2816,Z2816⟩,Z4108⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4672,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5826 u126 126),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u107 Z2232 107),Z7221,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3089 124),Z7728,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u8 Z360 8),Z5050,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1488,Z6418,Z1488,Z1488⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7429,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3326⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5352,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1755,Z6745,Z1755,Z1755⟩,⟨(R Z2652 u60 60),(R Z7512 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3767⟩,⟨⟨Z1006,(R Z5607 u90 90),Z1006,Z1006⟩,⟨Z2035,Z6878,Z2035,Z2035⟩,⟨Z2845,Z7621,Z2845,Z2845⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4933,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1314,Z6005,Z1314,Z1314⟩,⟨(R u107 Z2269 107),Z7242,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3150 109),(R Z7759 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z475,(R Z5234 u87 87),Z475,Z475⟩,⟨Z1516,Z6462,Z1516,Z1516⟩,⟨(R u113 Z2509 113),(R Z7447 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3500⟩,⟨⟨(R u16 Z784 16),(R (R Z5510 u87 87) u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1840,Z6800,Z1840,Z1840⟩,⟨(R u113 Z2708 113),Z7545,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3847⟩,⟨⟨(R Z1039 u92 92),(R Z5643 u90 90),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2060,Z7095,Z2060,Z2060⟩,⟨Z2869,(R Z7643 u92 92),Z2869,Z2869⟩,(R Z4398 u87 87)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4971 u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1361,Z6296,Z1361,Z1361⟩,⟨(R u109 Z2314 109),Z7277,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3235,Z7782,Z3235,Z3235⟩⟩,⟨⟨(R u107 Z554 107),Z5264,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1590,(R Z6562 u92 92),Z1590,Z1590⟩,⟨(R u49 Z2525 49),Z7465,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3585⟩,⟨⟨(R Z932 u86 86),(R Z5541 u87 87),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1886,Z6825,Z1886,Z1886⟩,⟨Z2772,Z7580,Z2772,Z2772⟩,Z3886⟩,⟨⟨(R u22 Z1106 22),Z5694,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z2097 u72 72),(R Z7134 u92 92),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2888,Z7664,Z2888,Z2888⟩,(R Z4448 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4462 u90 90) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1149,Z5704,Z1149,Z1149⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7141,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2916,Z7676,Z2916,Z2916⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4978 u87 87),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1371,Z6306,Z1371,Z1371⟩,⟨(R u109 Z2320 109),Z7398,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3242,Z7788,Z3242,Z3242⟩⟩,⟨⟨Z565,Z5286,Z565,Z565⟩,⟨(R u96 Z1599 96),Z6580,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2531 49),Z7475,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3595⟩,⟨⟨Z957,(R Z5559 u87 87),Z957,Z957⟩,⟨(R u109 Z1918 109),(R Z6839 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7590 u92 92),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,(R Z4068 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4538,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R Z5794 u126 126),Z1167,Z1167⟩,⟨Z2206,Z7194,Z2206,Z2206⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7696 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z320,Z5022,Z320,Z320⟩,⟨(R (R Z1435 u32 32) u60 60),Z6350,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u109 Z2356 109),Z7418,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u96 Z3297 96) 124),Z7851,(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5328 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),Z6696,(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨(R u113 Z2603 113),Z7494,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3713⟩,⟨⟨Z994,(R (R Z5586 u87 87) u126 126),Z994,Z994⟩,⟨Z1990,Z6863,Z1990,Z1990⟩,⟨Z2834,Z7607,Z2834,Z2834⟩,(R Z4202 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4702 u126 126),Z88,Z88⟩,⟨(R Z1301 u90 90),Z5846,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2237 107),Z7227,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7736 u92 92),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z5195 u90 90),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1496,Z6434,Z1496,Z1496⟩,⟨Z2456,(R Z7434 u92 92),Z2456,Z2456⟩,Z3413⟩,⟨⟨(R u16 Z730 16),Z5382,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1778,Z6780,Z1778,Z1778⟩,⟨(R u124 Z2663 124),(R Z7525 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3799⟩,⟨⟨Z1016,(R Z5624 u90 90),Z1016,Z1016⟩,⟨Z2046,Z7070,Z2046,Z2046⟩,⟨Z2851,Z7627,Z2851,Z2851⟩,Z4266⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4943,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1319,Z6015,Z1319,Z1319⟩,⟨(R u107 Z2275 107),(R Z7249 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3180,Z7769,Z3180,Z3180⟩⟩,⟨⟨(R u78 Z496 78),(R Z5241 u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u22 Z1528 22),Z6488,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u113 Z2514 113),(R Z7452 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5520 u87 87) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,Z6809,Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R Z7568 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3874⟩,⟨⟨Z1068,(R (R Z5652 u90 90) u126 126),Z1068,Z1068⟩,⟨(R u8 Z2065 8),Z7102,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2875,(R Z7648 u92 92),Z2875,Z2875⟩,(R (R Z4414 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1153,Z5728,Z1153,Z1153⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7152,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),Z7681,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4983 u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1385,Z6316,Z1385,Z1385⟩,⟨(R u109 Z2324 109),Z7403,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,Z7795,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z582 16),Z5293,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u96 Z1605 96),Z6588,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2551 113),Z7480,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩,⟨⟨Z970,(R Z5568 u87 87),Z970,Z970⟩,⟨Z1943,(R Z6847 u92 92),Z1943,Z1943⟩,⟨Z2797,(R Z7594 u92 92),Z2797,Z2797⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4626,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1202 22),Z5807,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u43 Z2224 43),Z7200,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3037 107),Z7702,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z348 u72 72),Z5032,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1466,Z6368,Z1466,Z1466⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7422,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u124 (R u96 Z3308 96) 124)⟩,⟨⟨(R u109 Z660 109),(R Z5335 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6735,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),Z7501,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩,⟨⟨Z999,(R Z5592 u90 90),Z999,Z999⟩,⟨Z2018,Z6870,Z2018,Z2018⟩,⟨(R Z2838 u87 87),Z7612,(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4732 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1306,(R Z5864 u126 126),Z1306,Z1306⟩,⟨(R u107 Z2241 107),Z7233,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3108 45),(R Z7740 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5223 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1506,Z6442,Z1506,Z1506⟩,⟨(R Z2486 u80 80),Z7440,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3465⟩,⟨⟨Z767,Z5389,Z767,Z767⟩,⟨Z1782,Z6789,Z1782,Z1782⟩,⟨(R u124 Z2671 124),Z7531,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3825⟩,⟨⟨Z1025,(R Z5631 u90 90),Z1025,Z1025⟩,⟨(R u8 Z2053 8),Z7078,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2856,Z7632,Z2856,Z2856⟩,Z4298⟩⟩,⟨⟨⟨Z165,Z4947,Z165,Z165⟩,⟨Z1323,Z6160,Z1323,Z1323⟩,⟨(R u45 Z2299 45),(R Z7256 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3184,Z7773,Z3184,Z3184⟩⟩,⟨⟨(R u43 Z522 43),(R Z5246 u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1583,Z6498,Z1583,Z1583⟩,⟨(R u113 Z2518 113),Z7456,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5528 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,Z6813,Z1875,Z1875⟩,⟨Z2731,Z7573,Z2731,Z2731⟩,Z3878⟩,⟨⟨(R Z1094 u87 87),Z5662,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u8 Z2069 8),(R Z7108 u92 92),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2879,Z7654,Z2879,Z2879⟩,(R Z4422 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1159,(R Z5745 u126 126),Z1159,Z1159⟩,⟨Z2177,Z7160,Z2177,Z2177⟩,⟨(R Z2970 u60 60),Z7686,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4989 u90 90) u126 126),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1409 u92 92),Z6332,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2328 109),Z7408,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z7808,Z3263,Z3263⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5298,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1614,Z6598,Z1614,Z1614⟩,⟨(R u113 Z2555 113),Z7485,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩,⟨⟨(R Z985 u87 87),(R Z5573 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u70 Z1976 70),Z6851,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2810,Z7598,Z2810,Z2810⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5818,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u107 Z2228 107),(R Z7217 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3045 107),Z7709,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z352 u87 87),Z5043,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1477,(R Z6410 u92 92),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7426,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3319⟩,⟨⟨(R u78 Z703 78),(R Z5346 u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1731,Z6740,Z1731,Z1731⟩,⟨Z2628,Z7507,Z2628,Z2628⟩,Z3762⟩,⟨⟨Z1003,(R Z5601 u90 90),Z1003,Z1003⟩,⟨Z2026,Z6874,Z2026,Z2026⟩,⟨Z2842,Z7618,Z2842,Z2842⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4926,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1311,Z5984,Z1311,Z1311⟩,⟨(R u43 Z2246 43),(R Z7238 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3143 109),(R Z7750 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5230 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1513,(R Z6456 u92 92),Z1513,Z1513⟩,⟨(R u113 Z2506 113),(R Z7444 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3495⟩,⟨⟨(R Z775 u80 80),(R Z5410 u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u107 Z1827 107),(R Z6796 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,Z7535,Z2681,Z2681⟩,Z3835⟩,⟨⟨Z1034,(R Z5637 u90 90),Z1034,Z1034⟩,⟨Z2057,Z7089,Z2057,Z2057⟩,⟨Z2866,Z7639,Z2866,Z2866⟩,(R Z4374 u87 87)⟩⟩,⟨⟨⟨Z181,(R Z4967 u87 87),Z181,Z181⟩,⟨Z1327,(R Z6196 u92 92),Z1327,Z1327⟩,⟨(R u45 Z2310 45),Z7261,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3229,Z7778,Z3229,Z3229⟩⟩,⟨⟨(R u107 Z547 107),Z5257,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1587,(R Z6540 u92 92),Z1587,Z1587⟩,⟨Z2522,Z7460,Z2522,Z2522⟩,Z3579⟩,⟨⟨Z907,(R Z5537 u87 87),Z907,Z907⟩,⟨Z1882,(R Z6819 u92 92),Z1882,Z1882⟩,⟨(R u22 Z2750 22),Z7577,(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3883⟩,⟨⟨(R u22 Z1100 22),Z5683,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2083,Z7125,Z2083,Z2083⟩,⟨Z2885,Z7659,Z2885,Z2885⟩,(R Z4442 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4510,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1163,(R Z5752 u126 126),Z1163,Z1163⟩,⟨Z2201,Z7190,Z2201,Z2201⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7691 u92 92),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u8 Z307 8),Z5007,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1416,Z6342,Z1416,Z1416⟩,⟨(R u45 Z2332 45),(R Z7413 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3272,Z7828,Z3272,Z3272⟩⟩,⟨⟨Z618,Z5306,Z618,Z618⟩,⟨(R u96 Z1660 96),Z6628,(R u96 Z1660 96),(R u96 Z1660 96)⟩,⟨(R u49 Z2576 49),Z7490,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3684⟩,⟨⟨Z990,(R (R Z5579 u87 87) u126 126),Z990,Z990⟩,⟨(R u70 Z1985 70),Z6855,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2818,Z7602,Z2818,Z2818⟩,(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4676,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1255,Z5827,Z1255,Z1255⟩,⟨(R u107 Z2233 107),Z7222,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3090 124),Z7729,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z5052 u126 126),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1489,Z6422,Z1489,Z1489⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7430,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3328⟩,⟨⟨(R u78 Z716 78),Z5362,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1756,Z6751,Z1756,Z1756⟩,⟨(R Z2653 u60 60),Z7513,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3774⟩,⟨⟨Z1007,(R Z5618 u90 90),Z1007,Z1007⟩,⟨Z2038,Z6879,Z2038,Z2038⟩,⟨Z2846,Z7623,Z2846,Z2846⟩,(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4935 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1315,Z6006,Z1315,Z1315⟩,⟨(R u107 Z2270 107),Z7244,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3151 109),(R Z7762 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z483,(R Z5235 u90 90),Z483,Z483⟩,⟨Z1517,Z6468,Z1517,Z1517⟩,⟨(R u113 Z2510 113),(R Z7448 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3503⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z5513 u87 87) u90 90),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1849,Z6802,Z1849,Z1849⟩,⟨(R u113 Z2712 113),Z7548,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3861⟩,⟨⟨(R Z1040 u92 92),(R (R Z5645 u90 90) u126 126),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2061,(R Z7097 u92 92),Z2061,Z2061⟩,⟨Z2870,(R Z7644 u92 92),Z2870,Z2870⟩,(R Z4400 u87 87)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4973 u87 87),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1362,Z6298,Z1362,Z1362⟩,⟨(R u109 Z2315 109),Z7281,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3236,Z7783,Z3236,Z3236⟩⟩,⟨⟨(R u107 Z556 107),(R Z5266 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1591,(R Z6564 u92 92),Z1591,Z1591⟩,⟨(R u49 Z2526 49),Z7467,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3586⟩,⟨⟨(R Z933 u90 90),(R Z5551 u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1887,Z6828,Z1887,Z1887⟩,⟨(R (R Z2782 u86 86) u126 126),Z7584,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z4056⟩,⟨⟨(R u22 Z1108 22),Z5698,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z2099 u72 72),Z7137,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2892,Z7665,Z2892,Z2892⟩,(R Z4450 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4464 u90 90) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1150,Z5720,Z1150,Z1150⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7142,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2924 113),Z7677,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4979 u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1381,(R Z6310 u92 92),Z1381,Z1381⟩,⟨(R u109 Z2321 109),Z7399,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3246,Z7790,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z576 16),Z5287,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u96 Z1601 96),Z6582,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2532 49),Z7476,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3610⟩,⟨⟨Z958,(R Z5561 u87 87),Z958,Z958⟩,⟨(R u109 Z1924 109),(R Z6842 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2787,(R Z7591 u92 92),Z2787,Z2787⟩,(R Z4072 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4546 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1168,Z5795,Z1168,Z1168⟩,⟨(R u43 Z2212 43),Z7195,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7697,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z341,Z5024,Z341,Z341⟩,⟨(R Z1437 u60 60),Z6356,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2357 109),Z7419,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5329 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u96 (R Z1675 u80 80) 96),Z6698,(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨(R u113 Z2604 113),Z7496,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3718⟩,⟨⟨Z996,(R Z5587 u90 90),Z996,Z996⟩,⟨Z1996,Z6865,Z1996,Z1996⟩,⟨(R Z2835 u87 87),Z7608,(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R Z4204 u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4704 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1302 u90 90),(R Z5852 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2238 107),(R Z7228 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7737 u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u8 Z372 8),Z5203,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1497,Z6436,Z1497,Z1497⟩,⟨Z2482,Z7435,Z2482,Z2482⟩,Z3417⟩,⟨⟨(R u16 Z732 16),Z5383,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1779,Z6781,Z1779,Z1779⟩,⟨(R u124 Z2665 124),(R Z7526 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3800⟩,⟨⟨Z1018,(R Z5625 u90 90),Z1018,Z1018⟩,⟨Z2047,Z7073,Z2047,Z2047⟩,⟨Z2852,Z7628,Z2852,Z2852⟩,Z4270⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4944,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1320,Z6118,Z1320,Z1320⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7251 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3181,Z7770,Z3181,Z3181⟩⟩,⟨⟨(R u78 Z498 78),(R Z5242 u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u22 Z1537 22),Z6490,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u113 Z2515 113),Z7453,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5521 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1866,Z6810,Z1866,Z1866⟩,⟨(R u113 Z2720 113),Z7569,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3875⟩,⟨⟨(R (R Z1089 u86 86) u87 87),Z5658,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2066,Z7103,Z2066,Z2066⟩,⟨Z2876,(R Z7650 u92 92),Z2876,Z2876⟩,(R (R Z4416 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R Z5730 u126 126),Z1154,Z1154⟩,⟨Z2155,Z7155,Z2155,Z2155⟩,⟨Z2946,Z7682,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z232 65),(R Z4985 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1397,Z6324,Z1397,Z1397⟩,⟨(R u109 Z2325 109),Z7405,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,Z7796,Z3260,Z3260⟩⟩,⟨⟨Z593,Z5294,Z593,Z593⟩,⟨(R u96 Z1608 96),Z6590,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2552 113),Z7482,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩,⟨⟨Z982,(R (R Z5570 u87 87) u126 126),Z982,Z982⟩,⟨Z1955,Z6848,Z1955,Z1955⟩,⟨Z2806,(R Z7595 u92 92),Z2806,Z2806⟩,Z4088⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4628,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 (R u8 Z1204 8) 22),(R Z5809 u126 126),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨(R u43 Z2225 43),Z7201,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3041 107),Z7703,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5034 u126 126),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1467,Z6402,Z1467,Z1467⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7423,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u124 (R u96 Z3309 96) 124)⟩,⟨⟨(R u109 Z663 109),(R Z5336 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6736,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7502 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3758⟩,⟨⟨Z1000,(R Z5593 u90 90),Z1000,Z1000⟩,⟨Z2020,Z6871,Z2020,Z2020⟩,⟨(R Z2839 u87 87),Z7613,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4921,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1308,Z5865,Z1308,Z1308⟩,⟨Z2242,Z7234,Z2242,Z2242⟩,⟨(R u45 Z3115 45),(R Z7744 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5224 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1507,Z6444,Z1507,Z1507⟩,⟨(R u49 Z2490 49),Z7441,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3488⟩,⟨⟨(R Z772 u80 80),Z5392,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u43 Z1789 43),Z6790,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2672 124),Z7532,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3829⟩,⟨⟨Z1027,(R Z5632 u90 90),Z1027,Z1027⟩,⟨Z2054,Z7079,Z2054,Z2054⟩,⟨Z2857,(R Z7633 u92 92),Z2857,Z2857⟩,(R Z4306 u126 126)⟩⟩,⟨⟨⟨Z175,(R Z4950 u126 126),Z175,Z175⟩,⟨Z1324,Z6176,Z1324,Z1324⟩,⟨(R u45 Z2300 45),Z7257,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3211,Z7774,Z3211,Z3211⟩⟩,⟨⟨(R u43 Z531 43),Z5247,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1584,Z6504,Z1584,Z1584⟩,⟨(R u113 Z2519 113),Z7457,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5530 u87 87) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,Z6814,Z1876,Z1876⟩,⟨Z2734,Z7574,Z2734,Z2734⟩,Z3880⟩,⟨⟨(R u22 Z1096 22),Z5676,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2076,Z7109,Z2076,Z2076⟩,⟨Z2881,Z7655,Z2881,Z2881⟩,(R Z4426 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,Z5746,Z1160,Z1160⟩,⟨Z2178,Z7164,Z2178,Z2178⟩,⟨(R Z2972 u60 60),Z7687,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4990 u90 90),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1410 u92 92),Z6334,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2329,Z7410,Z2329,Z2329⟩,⟨Z3264,Z7809,Z3264,Z3264⟩⟩,⟨⟨(R Z615 u92 92),Z5299,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1624 u87 87),Z6599,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2556 113),Z7487,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3677⟩,⟨⟨Z986,(R (R Z5575 u87 87) u126 126),Z986,Z986⟩,⟨(R u70 Z1979 70),Z6852,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2813,Z7599,Z2813,Z2813⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5819,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u107 Z2229 107),Z7218,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3079 124),Z7711,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5047,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1483,Z6414,Z1483,Z1483⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7427,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3320⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z5347 u90 90),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1742,Z6742,Z1742,Z1742⟩,⟨(R Z2650 u60 60),Z7508,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3763⟩,⟨⟨Z1004,(R Z5603 u90 90),Z1004,Z1004⟩,⟨Z2029,Z6875,Z2029,Z2029⟩,⟨Z2843,Z7619,Z2843,Z2843⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4930,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1312,Z5994,Z1312,Z1312⟩,⟨(R u43 Z2247 43),Z7239,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3145 109),(R Z7755 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z455,(R Z5231 u87 87),Z455,Z455⟩,⟨Z1514,Z6458,Z1514,Z1514⟩,⟨(R u113 Z2507 113),(R Z7445 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3496⟩,⟨⟨Z776,Z5414,Z776,Z776⟩,⟨(R u107 Z1828 107),Z6797,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2682 49),Z7536,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3842⟩,⟨⟨(R Z1036 u92 92),(R Z5638 u90 90),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u8 Z2058 8),Z7091,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2867,Z7641,Z2867,Z2867⟩,(R Z4378 u87 87)⟩⟩,⟨⟨⟨Z187,(R Z4968 u87 87),Z187,Z187⟩,⟨Z1330,Z6220,Z1330,Z1330⟩,⟨(R u45 Z2311 45),Z7263,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3232,Z7779,Z3232,Z3232⟩⟩,⟨⟨(R u107 Z548 107),Z5261,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1588,(R Z6554 u92 92),Z1588,Z1588⟩,⟨(R u49 Z2523 49),Z7462,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3581⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z5538 u87 87),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1884,Z6820,Z1884,Z1884⟩,⟨(R u22 Z2754 22),(R Z7578 u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3884⟩,⟨⟨(R u22 Z1102 22),(R Z5685 u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2087,(R Z7128 u92 92),Z2087,Z2087⟩,⟨Z2886,Z7662,Z2886,Z2886⟩,(R Z4444 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4528,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1164,Z5789,Z1164,Z1164⟩,⟨Z2202,Z7191,Z2202,Z2202⟩,⟨Z2999,(R Z7693 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u8 Z308 8),Z5008,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1421,Z6344,Z1421,Z1421⟩,⟨(R u45 Z2334 45),Z7414,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3278,Z7836,Z3278,Z3278⟩⟩,⟨⟨(R u45 Z634 45),(R Z5308 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u96 Z1666 96),Z6658,(R u96 Z1666 96),(R u96 Z1666 96)⟩,⟨(R u49 Z2579 49),(R Z7491 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3707⟩,⟨⟨Z991,(R Z5580 u87 87),Z991,Z991⟩,⟨(R u70 Z1987 70),Z6857,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2819,Z7604,Z2819,Z2819⟩,(R Z4116 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4688 u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1275,Z5828,Z1275,Z1275⟩,⟨(R u107 Z2234 107),Z7223,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3095 124),(R Z7733 u92 92),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z5053,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1490,Z6426,Z1490,Z1490⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7431,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3333⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z5368,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1768,Z6755,Z1768,Z1768⟩,⟨(R Z2654 u60 60),Z7514,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3793⟩,⟨⟨Z1008,(R Z5619 u90 90),Z1008,Z1008⟩,⟨Z2041,Z7044,Z2041,Z2041⟩,⟨Z2847,Z7624,Z2847,Z2847⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4936,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1316,Z6007,Z1316,Z1316⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7246,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z3153 u126 126),(R Z7764 u92 92),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z484 u14 14),(R Z5236 u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1519,Z6476,Z1519,Z1519⟩,⟨(R u113 Z2511 113),(R Z7449 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z5515 u87 87) u90 90),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1850,Z6803,Z1850,Z1850⟩,⟨(R u113 Z2713 113),Z7557,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3866⟩,⟨⟨(R Z1041 u92 92),(R Z5646 u90 90),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u8 Z2062 8),Z7098,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2872,(R Z7645 u92 92),Z2872,Z2872⟩,(R Z4402 u87 87)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4974 u87 87),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1365,Z6300,Z1365,Z1365⟩,⟨(R u109 Z2316 109),Z7288,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,Z7784,Z3237,Z3237⟩⟩,⟨⟨(R u107 Z557 107),Z5267,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1592,Z6572,Z1592,Z1592⟩,⟨(R u49 Z2528 49),Z7468,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z5552 u87 87),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1888,Z6830,Z1888,Z1888⟩,⟨(R Z2783 u86 86),Z7586,(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z4058⟩,⟨⟨(R u22 Z1110 22),(R Z5700 u126 126),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z2100 u72 72),Z7138,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2893,Z7668,Z2893,Z2893⟩,(R Z4452 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22910 ok22910)
